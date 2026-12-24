# Extracting from lattice folds by height

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, merges proofs by *folding* Pedersen commitments. In a fold, claims about two committed vectors $u$ and $s$ become one claim about $w=u+cs$, for a random challenge $c$. The result can be folded again, to any depth. A lattice commitment $C=As\bmod q$ is linear too, so it folds in the same way, but it binds only short vectors. How deep can we fold if nobody checks a norm until the end?

The usual extractor soon becomes too expensive, because the number of bits that it loses doubles at every level. We give an extractor whose losses only add up. It needs wide challenges and no extra message, and it applies both to trees of merges and to lattice Bulletproofs.

## The idea

The usual extractor runs the prover twice. From answers $w$ and $w'$ to challenges $c$ and $c'$, it wants $s=(w-w')/(c-c')$. That is a fraction, so it keeps the numerator $z$ and the denominator $a$ as a *relaxed opening* $Az=aC$, with *slack* $a$. One level down, the two answers have slacks $a$ and $a'$ of their own, and the new slack is $aa'(c-c')$. So the slack squares at every level, and the modulus has to keep up.

But that is only how we wrote the fraction. In lowest terms its denominator might be far smaller, and a third run shows that it has to be, unless the prover hands us a short vector in the kernel of $A$.

Take one coordinate, over the integers. Suppose that the prover answers the challenge 10 with 5, and the challenge 3 with 2. Then $s=3/7$ and $u=5/7$, which predicts the answer $(5+3c)/7$ to any challenge $c$. The prediction is an integer only if $c\equiv 3\pmod 7$. For the other six challenges in seven, a prover who answers with an integer must contradict the prediction. The answer and the prediction are then two different openings of one commitment, and seven times their difference is in the kernel of $A$.

The same holds when the answers are fractions themselves. A challenge cancels a given factor of the denominator of $s$ only if it lies in one particular class modulo that factor, so a fresh, wide challenge is very unlikely to cancel much. If the third answer matches the prediction, then the denominator of $s$ is almost surely not much longer than that of this one answer. Nothing squares.

We want this over the ring $R=\mathbb{Z}[X]/(X^d+1)$, where challenges can be numerous and still have small coefficients. There a division can also make a vector *longer*, because $c-c'$ may be tiny under one of the ring's complex embeddings $v$. Number theory has a measure that treats both kinds of growth alike, the *height*:

```math
h_T(s)=\underbrace{\log_2N\,\mathrm{den}(s)}_{\text{bits of denominator}}+\underbrace{\sum_v2\log_2^{+}(|s_v|/T)}_{\text{bits of size above }T}.
```

Here $`N\,\mathrm{den}(s)`$ is the norm of the ideal of denominators of $s$, $T$ is a scale of our choosing, and $\log_2^{+}=\max(\log_2,0)$. The heart of this page is the *drop lemma* (Lemma 6): after a fixed change of scale, the height of $u+cs$ is rarely much below that of $s$. Take $d=256$, and challenges with Gaussian coefficients of standard deviation 7.5. Then each of the first 11 levels of extraction adds between 188 and 229 bits to the bound on height. That is less than one bit for each coefficient of a ring element, and it is the bits per coefficient that enter the Module-SIS bound.

## What it gives

Each of our extractors returns either witnesses, which may be fractions, or a solution to Module-SIS. The proofs cover classical provers. The figures in the three results below are for the challenges just described, and need a modulus whose prime ideal factors are all large (section B), which rules out small moduli that split completely.

**One fold** (Theorem 1). About $1+2f$ runs of the prover extract all $f$ inputs that were multiplied by a challenge, with error $f\cdot 2^{-131.8}$. The extractor takes vectors of bounded height and returns vectors of bounded height, so it can be nested.

**Lattice Bulletproofs** (Theorems 3 and 4). This protocol folds the two halves of a witness together in each of $\mu$ rounds. For $\mu\le 11$, a single repetition has knowledge error $\mu\cdot 2^{-131.8}$, with an extractor that makes about $4^{\mu}$ runs. Against $Q$ queries to a random oracle, Fiat–Shamir multiplies the error by $Q+1$ and the runs by $Q+2$. Asymptotically, with security parameter $\lambda$, $\mu=O(\log\lambda)$ and a witness of polynomial length and norm, a modulus of $O(\mu\log\lambda)$ bits suffices. The interest here is in the analysis: for a witness of 1 MB, we compute proofs of several megabytes, while LaBRADOR, by [Beullens and Seiler](https://eprint.iacr.org/2022/1341), proves $2^{20}$ constraints in 58 kB.

**Trees of merges without norm checks** (Theorem 5). A merge first reduces the claims about its inputs to linear claims of one shape, and then folds. Only the witness at the root has its norm checked, against a bound $B$. For trees up to 11 levels deep, every input gets an opening of bounded height that satisfies its claim, or else we solve Module-SIS with norm $2^{21.4}B$. This holds in the random-oracle model, for any reduction of claims that is sound round by round, and Lemma 13 shows that a batched sumcheck for constraint systems such as R1CS is one. The folds contribute an error of $(Q+1)2^{-131.8}$ for each edge of the full tree.

The Module-SIS bound sets the size of a commitment, which in Tachyon is 32 bytes at any depth. Section H computes the sizes below, for binary trees over witnesses of $2^{23}$ bits. The first row uses short *ternary* challenges, with coefficients in $`\{-1,0,1\}`$, at every level, tuned to the same error as ours. The last row uses them at the leaves, where extraction ends and so needs no bound on height.

| Size of a commitment | Depth 2 | Depth 3 | Depth 6 |
| --- | --- | --- | --- |
| Two-run extraction | 11 kB | 39 kB | 2.3 MB |
| Height extraction, all challenges Gaussian | 17 kB | 23 kB | 45 kB |
| Height extraction, ternary challenges at the leaves | 12 kB | 19 kB | 40 kB |

On these trees, heights beat two runs from depth 3. They also beat repetition with small challenge sets, which avoids the squaring too but takes an estimated 690 kB at depth 6. But they help only when two things hold: the tree has to be at least three levels deep, and later challenges or inputs can depend on earlier challenges, as they do when challenges come from a hash. Otherwise a wide, shallow tree gives shorter commitments, as does a simpler extractor that section H sketches for a verifier who draws the challenges after the whole tree is fixed. And a merge can check norms after all, by a random projection of each input. By a sketch in section H, this gives shorter commitments than heights, of 4, 5 and 9 kB at these depths, but prover and verifier must then each multiply by a matrix with 256 entries for every coefficient of a witness.

No extractor can remove the growth of the honest witness, which gains 7.5 bits of norm at each binary level with Gaussian challenges. So the depth is capped in advance. The extracted vectors are fractions, held more loosely at a leaf that takes a ternary challenge. For an exact short opening, the claim itself must bound the coefficients, say by forcing them to be bits. The protocols do not hide their witnesses. And the verifier of Theorem 5 reads every merge itself: moving that work inside a circuit, as [recursion](../../07-recursion.md) requires, is beyond these proofs.

## Related work

[Bünz and Fisch](https://eprint.iacr.org/2022/458) prove a single repetition of Bulletproofs sound over lattices by extracting rational openings, which are either consistent or break the commitment. Their challenges are integers. [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) recast that analysis with an extractor that chooses its challenges adaptively, and carry it to some rings. These are the closest works, and section I compares them with ours. It also explains why the limits that [Albrecht and Lai](https://eprint.iacr.org/2021/202) prove for a fixed slack do not apply: our slack depends on the prover. Rational openings also serve in the range proofs of [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153), and in the arguments over the integers of [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316) and of [Fu](https://eprint.iacr.org/2025/1536). [Wang and Fu](https://eprint.iacr.org/2026/1962), and [Wang](https://eprint.iacr.org/2026/2011), get short kernel vectors by comparing openings before clearing their denominators.

The protocols follow the lattice Bulletproofs of [Bootle, Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2020/737) and of [Attema, Cramer and Kohl](https://eprint.iacr.org/2021/307), and the folding of [Boneh and Chen](https://eprint.iacr.org/2024/257), whose LatticeFold keeps witnesses short by decomposition and range checks. Cyclo, by [Garreta, Lipmaa, Luhaäär and Osadnik](https://eprint.iacr.org/2026/359), drops the norm check on the accumulator. [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) check norms by random projections, and [Osadnik](https://eprint.iacr.org/2026/1809) builds a compact folding scheme on them.

On the side of technique, a fold's extractor redraws one challenge at a time, as in the coordinate-wise extraction of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846), who credit [Baum et al.](https://eprint.iacr.org/2018/560) with the strategy. For short integral answers, the candidate $(w-w')/(c-c')$ is a *weak opening* in the sense of [Attema, Lyubashevsky and Seiler](https://eprint.iacr.org/2020/517), and [LaBRADOR](https://eprint.iacr.org/2022/1341) already argues that a further answer matches the prediction or breaks binding. [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) and [Aardal et al.](https://eprint.iacr.org/2024/311) rewind many-round Fiat–Shamir proofs, as we do in section F, and [Lyubashevsky and Neven](https://eprint.iacr.org/2017/122) use a search that is fast in expectation, as we do in section D.

## Lean and code

[Lean](../../lean/recursion/lattice-fold-height-extraction) proves algebraic steps of Lemmas 1, 6 and 10, of the corollary on binding and of Theorems 1 and 2, with the ring, its valuations and its norms as hypotheses, and we name them where they stand. The heights, probabilities and extractors are argued on paper. The [code](../../code/recursion/lattice-fold-height-extraction) evaluates the bounds and times an honest fold.

## A. Heights and breaks

This section defines height, and shows that two different openings of small height solve Module-SIS. Throughout, $\mathrm{e}$ is Euler's number, and letters introduced inside a lemma, proof or example are local to it.

### The ring

Let $d\ge 256$ be a power of two, $R=\mathbb{Z}[X]/(X^d+1)$, and $K$ its field of fractions. Sending $X$ to a complex root of $X^d+1$ embeds $K$ in $\mathbb{C}$. Up to conjugation there are $d/2$ such embeddings, the *places*, and a subscript $v$ always names one. For $x\in K^m$, $x_v\in\mathbb{C}^m$ is the coordinatewise embedding and $|x_v|$ is its Hermitian norm.

We write $\Vert x\Vert$ for the Euclidean norm of the coefficient vector, so that $`\Vert x\Vert^2=\mathrm{mean}_v|x_v|^2`$, and $\mathrm{op}(x)=\max_v|x_v|\ge\Vert x\Vert$ for the operator norm. The map $`a\mapsto(\sqrt{2/d}\,a_v)_v`$ extends to an isometry $\mathbb{R}^d\to\mathbb{C}^{d/2}$. The algebraic norm of $a\in K$ is $N(a)=\prod_v|a_v|^2\le\Vert a\Vert^d$, and that of an ideal $J\ne 0$ is $NJ=|R/J|$.

Elements of $R$ do not factor uniquely, but ideals do, so the denominator of a vector "in lowest terms" is an ideal. For a prime ideal $P$ and $s\in K^m$, the *exponent* of $s$ at $P$ is $`e_P(s)=\max(0,-\min_j\mathrm{ord}_Ps_j)`$, and

```math
\mathrm{den}(s)=\{a\in R:\ as\in R^m\}=\prod_PP^{e_P(s)}.
```

It will help that $R$ has only one small prime, $P_2=(1-X)$, of norm 2. Every other prime ideal lies over an odd prime, which is unramified, and has norm $\equiv 1\bmod 2d$. Call these the *odd* primes, and let $N_0>2d$ be their least norm. For $d=256$ it is $N_0=7681$, since no smaller prime power is $1\bmod 512$.

The modulus $q$ is an odd prime, $R_q=R/qR$, and the prime ideals $\mathfrak{q}$ over $q$ are the *slots*. A fraction can be reduced mod $q$ if it has $`\mathrm{ord}_{\mathfrak{q}}\ge 0`$ at every slot. Such fractions form a ring $`R_{(q)}\subset K`$, with $`R_{(q)}/qR_{(q)}=R_q`$ and $`qR_{(q)}\cap R=qR`$. An element of $R$ is a unit of $`R_{(q)}`$ exactly if it lies in no slot, and we then call it a *unit mod $q$*.

### Statements and witnesses

The Module-SIS problem $\mathrm{MSIS}(\beta)$, for $`\beta<q`$, gives a uniform $A\in R_q^{n\times m}$ and asks for $x\in R^m$ with $Ax=0\bmod q$ and $`0<\Vert x\Vert\le\beta`$. Such an $x$ is a *$`\beta`$-solution*. Our extractors work for every $A$ and output a witness or a solution. So $q$ must exceed the bound on that solution, and the problem must be hard against the extractor's *expected* running time.

A statement is a pair $(M,t)$. The matrix $M$ is $A$ stacked on a possibly empty matrix $F$ over $R_q$, and $t=(C,y)$. It says that the commitment $C$ opens to a vector $s$ with $Fs=y$. For $T>0$, the *height* of $s\in K^m$ at scale $T$ is

```math
h_T(s)=\log_2N\,\mathrm{den}(s)+\sum_v2\log_2^{+}(|s_v|/T).
```

We use two kinds of witness. The first is the main one, and the second serves the asymptotic results.

- A witness in $\mathcal{H}(T,h)$ is a vector $`s\in R_{(q)}^m`$ with $Ms=t\bmod q$ and $h_T(s)\le h$.
- A witness in $\mathcal{X}(\alpha,\zeta,H)$ is a pair $(a,z)\in R\times R^m$ with $a\ne 0$, $\mathrm{op}(a)\le\alpha$ and $\Vert z\Vert\le\zeta$, such that $s=z/a$ lies in $`R_{(q)}^m`$, $Ms=t\bmod q$ and $`\log_2N\,\mathrm{den}(s)\le H`$. In particular $Mz=at\bmod q$, so this is a relaxed opening with slack $a$.

A *break* for $A$ is a nonzero $`x\in R_{(q)}^m`$ with $Ax=0\bmod q$. It may be fractional and long, so it is not yet a solution. What decides whether it leads to one is its *degree*,

```math
\deg x=\log_2N\,\mathrm{den}(x)+\sum_v2\log_2|x_v|.
```

This is finite for every nonzero $x\in K^m$, because a nonzero coordinate is nonzero at every place.

The first lemma says that a short integer vector has small height, and that combinations of vectors of small height have small degree. Its last part carries a break up through one round of Bulletproofs.

**Lemma 1 (heights and degrees).**

(i) If $w\in R^m$ and $\Vert w\Vert\le B$, then $`h_{2B}(w)\le d/(8\mathrm{e}\ln 2)`$, which is below 17 for $d=256$. Also $h_T(w)=0$ for $T\ge\mathrm{op}(w)$.

(ii) Let $w_1,\ldots,w_r\in K^m$ have $h_T(w_l)\le h$, let $x=\sum_l\gamma_l\otimes w_l\ne 0$ with $\gamma_l\in R^{r'}$, and let $\bar{\gamma}$ be the geometric mean over $v$ of $`\sum_l|\gamma_{l,v}|`$. Then $\deg x\le rh+d\log_2(T\bar{\gamma})$ and $\bar{\gamma}\le\sum_l\Vert\gamma_l\Vert$.

(iii) If $c\in R$ and $x$ is a break for $cA_0+A_1$, then $(cx,x)$ is a break for $`(A_0\ A_1)`$ of degree at most $\deg x+\frac{d}{2}\log_2(1+\Vert c\Vert^2)$, and $`|(cx,x)_v|\le(1+\mathrm{op}(c))|x_v|`$.

*Proof.* (i) Put $u_v=|w_v|^2/4B^2$, whose mean is at most $1/4$. Since $\max(\ln u,0)\le u/\mathrm{e}$, the height is at most $\frac{d}{2}\cdot\frac{1}{4}/(\mathrm{e}\ln 2)$. The second claim is the definition.

(ii) We have $\prod_l\mathrm{den}(w_l)\subseteq\mathrm{den}(x)$, so $`N\,\mathrm{den}(x)\le\prod_lN\,\mathrm{den}(w_l)`$. Also $`|x_v|\le T\sum_l|\gamma_{l,v}|\cdot\prod_l\max(1,|w_{l,v}|/T)`$. Take $2\log_2$ and sum over the $d/2$ places. The geometric mean is at most the root mean square, which obeys the triangle inequality.

(iii) We have $`(A_0\ A_1)(cx,x)=(cA_0+A_1)x`$, the denominators agree, $`|(cx,x)_v|^2=(1+|c_v|^2)|x_v|^2`$, and the logarithm is concave. ∎

Lean proves the inclusion of denominators in (ii) (`den_sum`). The bounds at the places are on paper.

### From a break to a solution

Multiplying a break by any of its denominators gives an integer vector in the kernel. These multiples form a lattice of rank only $d$, however large $m$ is, and the degree is the logarithm of its covolume. So a break of small degree has a short multiple. To find one, the extractor runs the slide reduction of [Gama and Nguyen](https://doi.org/10.1145/1374376.1374408) (STOC 2008), whose output has a worst-case guarantee.

**Lemma 2 (solving a break).** Let the block size $\mathsf{b}\ge 2$ divide $d$, let $`\gamma_{\mathsf{b}}`$ be Hermite's constant, $\varepsilon>0$, and $`g_{\mathsf{b}}=((1+\varepsilon)\gamma_{\mathsf{b}})^{(d-1)/(2(\mathsf{b}-1))}`$. From a break $x$, polynomially many shortest-vector calls in dimension $\mathsf{b}$ give a $`g_{\mathsf{b}}2^{\deg x/d}`$-solution.

*Proof.* For $a\in\mathrm{den}(x)$, we have $ax\in R^m$ and $`A(ax)\in qR_{(q)}^n\cap R^n=qR^n`$. So $`\Lambda=\mathrm{den}(x)\,x`$ is an integer lattice of rank $d$ in the kernel, with a computable basis. The form $`\Vert ax\Vert^2=\mathrm{mean}_v|x_v|^2|a_v|^2`$ on $R=\mathbb{Z}^d$ has eigenvalues $|x_v|^2$, each twice. So $Rx$ has covolume $\prod_v|x_v|^2$, and $\Lambda$ has covolume $2^{\deg x}$. Slide reduction outputs a nonzero vector of norm at most $`g_{\mathsf{b}}`$ times the $d$-th root of the covolume. ∎

Write $`g(H)=g_{\mathsf{b}}2^{H/d}`$. At $d=256$ and $\varepsilon=2^{-10}$, [Blichfeldt](https://doi.org/10.1090/s0002-9947-1914-1500976-6)'s bound $`\gamma_{\mathsf{b}}\le\frac{2}{\pi}((1+\mathsf{b}/2)!)^{2/\mathsf{b}}`$ gives $`\log_2g_{\mathsf{b}}\le 9.76`$ for $\mathsf{b}=32$. Our figures use this block size, at which exact enumeration is cheap. For comparison, $\mathsf{b}=64$ gives 6.45, and an exact shortest vector of the whole lattice ($\mathsf{b}=256$) would give 2.50. A constant $\mathsf{b}$ has $`\log_2g_{\mathsf{b}}=\Theta(d)`$, so the asymptotic statements use section D in place of Lemma 2.

**Corollary (binding).** Two witnesses $s\ne s'$ in $\mathcal{H}(T,h)$ for statements with one commitment give a $2Tg(2h)$-solution. Two such witnesses in $\mathcal{X}(\alpha,\zeta,H)$ with $z/a\ne z'/a'$ give a $2\alpha\zeta$-solution.

*Proof.* The difference $s-s'$ is a break; apply Lemma 1(ii) with $\gamma=\pm 1$, and Lemma 2. In the second case $a'z-az'$ is nonzero, integral and in the kernel, and $\Vert a'z\Vert\le\mathrm{op}(a')\Vert z\Vert$. ∎

Lean proves the second case, given the bounds on operator norms (`binding`).

A witness in $\mathcal{H}(T,h)$ need not be short, even when it is integral, because one place can hold all its height. But it gives a short relaxed opening. The vectors $(Ta,as)$ with $a\in\mathrm{den}(s)$ form a lattice of rank $d$ and covolume $`N\,\mathrm{den}(s)\prod_v(T^2+|s_v|^2)\le 2^h(2T^2)^{d/2}`$. As in Lemma 2, slide reduction finds $a\ne 0$ with $as\in R^m$, $`\Vert a\Vert\le\sqrt{2}\,g(h)`$ and $`\Vert as\Vert\le\sqrt{2}\,Tg(h)`$. At the heights 205 and 2335 of levels 1 and 11 in section B, the bound on $\Vert a\Vert$ is $2^{11.1}$ and $2^{19.4}$. This slack need not be a unit mod $q$.

### Computing with heights

A vector of height at most $h$ has the integer denominator $`N\,\mathrm{den}(s)\le 2^h`$, and $|s_v|\le T2^{h/2}$, so it has polynomial size. Ideals and their sums, quotients and norms are computed by Hermite normal forms, and nothing is factored. The extractor computes one normal form for each challenge that it tries. That takes polynomial time but is slow: each of the $m$ coordinates adds a matrix of size $d\times d$ to be eliminated, so we estimate over $md^3=2^{39}$ operations at $m=2^{15}$ and $d=256$. Our figures count only runs of the prover.

Comparisons with thresholds are exact. The field $K$ is Galois and contains $\sqrt{-1}$, so $x_v$, $`\mathrm{Re}\,x_v`$, $`\mathrm{Im}\,x_v`$ and $|x_v|^2$ are elements of $K$ under one fixed embedding. We take the parameters $T^2,\rho^2,L^2,\Gamma,b,p$ of this section and the next to be rational, rounding up where a formula gives an irrational $L$, $\Gamma$ or $T$, and we take $`h,k,H,k_{*}`$ to be integers. Each test then asks for the sign of a real element of $K$ of polynomial size. A nonzero element is bounded below through its norm, so polynomially many bits decide the sign.

## B. The drop lemma

A challenge $c$ can make the height of $u+cs$ drop below that of $s$ in two ways. It can cancel a factor $J$ of the denominator, by lying in one coset of $J$. Or it can shrink the vector at a place $v$, by having $c_v$ close to one complex number $z_v$. Either way, each bit of height lost costs about a factor of two in probability, or more. We first show that these costs multiply, over all primes and places at once. Then we sum over every way of losing $k$ bits.

### Gaussian challenges

For a width $s$, let $\varrho_s(x)=\exp(-\pi\Vert x\Vert^2/s^2)$. For a full lattice $\Lambda$ with dual $`\Lambda^{*}`$, Poisson summation gives $`\varrho_s(\Lambda+x)\le\varrho_s(\Lambda)=s^d\det(\Lambda)^{-1}\varrho_{1/s}(\Lambda^{*})`$.

Let $\chi$ be the discrete Gaussian on $R=\mathbb{Z}^d$ with mass proportional to $`\varrho_{\hat{s}}`$. Put $\sigma=\hat{s}/\sqrt{2\pi}$ and $\tau^2=d\sigma^2$, so that $`\varrho_{\hat{s}}(c)=\exp(-\sum_v|c_v|^2/\tau^2)`$. A challenge thus has coefficients of size about $\sigma$, and embeddings of size about $\tau$. Put $\eta=0.45\sqrt{d}$ and $K_0=d\log_2(\hat{s}/\eta)$.

The next lemma weighs the event that $c$ lies in a coset and is also close to given points, with a Gaussian bump in place of "close". The weight is at most about $2^{-\delta}$, as if the conditions were independent. A challenge has only so much entropy, so the bound stops falling at $2^{-K_0}$.

**Lemma 3 (weighted cosets).** For an ideal $J\ne 0$, $x\in R$, $z_v\in\mathbb{C}$, $t_v\ge 0$ and $\delta=\log_2NJ+\sum_v\log_2(1+t_v\tau^2)$,

```math
\mathbb{E}_{c\sim\chi}\Big[1(c\in x+J)\prod_v\mathrm{e}^{-t_v|c_v-z_v|^2}\Big]\le 1.02\,\max(2^{-\delta},2^{-K_0})\prod_v\mathrm{e}^{-t_v|z_v|^2/(1+t_v\tau^2)}.
```

*Proof.* The bumps merge with the Gaussian, and stretch the ideal $J$ at each place. Completing the square,

```math
|c_v|^2/\tau^2+t_v|c_v-z_v|^2=(1+t_v\tau^2)|c_v-z'_v|^2/\tau^2+t_v|z_v|^2/(1+t_v\tau^2)
```

for some $`z'_v`$. So the expectation is the last product of the statement times $`\varrho_{\hat{s}}(\Lambda+x')/\varrho_{\hat{s}}(\mathbb{Z}^d)`$, for some shift $x'$. Here $\Lambda=EJ$, the map $E$ scales place $v$ by $\sqrt{1+t_v\tau^2}$, and $\det\Lambda=2^{\delta}$. The denominator is at least $\hat{s}^d$. For the numerator, widen the Gaussian to $s'=\max(\hat{s},\eta 2^{\delta/d})$. Then $`\varrho_{\hat{s}}(\Lambda+x')\le\varrho_{s'}(\Lambda)=s^{\prime d}2^{-\delta}\varrho_1(s'\Lambda^{*})`$, and $(s'/\hat{s})^d2^{-\delta}=\max(2^{-\delta},2^{-K_0})$. It remains to show that $\varrho_1(\Lambda')\le 1.02$ for $`\Lambda'=s'\Lambda^{*}`$.

This holds because an ideal, however it is stretched, has no vector that is very short for its determinant. The inner product is $\mathrm{Tr}(x\bar{y})/d$ and $R$ is self-dual for it, so $`\Lambda^{*}=E^{-1}\overline{J^{-1}}`$. A nonzero $y\in\overline{J^{-1}}$ has $N(y)\ge 1/NJ$, so by the inequality of arithmetic and geometric means,

```math
\Vert E^{-1}y\Vert^2\ge\Big(\prod_v|y_v|^2/(1+t_v\tau^2)\Big)^{2/d}\ge 2^{-2\delta/d}.
```

Thus $\Lambda'$ has no nonzero vector shorter than $\eta$, and [Banaszczyk](https://doi.org/10.1007/BF01445125)'s tail argument finishes the proof. For $r\ge 1$, Poisson summation gives $\varrho_r(\Lambda')\le r^d\varrho_1(\Lambda')$, and $\varrho_1(y)\le\mathrm{e}^{-\pi\eta^2(1-r^{-2})}\varrho_r(y)$ for $\Vert y\Vert\ge\eta$. With $r^2=2\pi\cdot 0.2025$ this gives

```math
\varrho_1(\Lambda')-1\le(0.45\sqrt{2\pi\mathrm{e}}\,\mathrm{e}^{-0.2025\pi})^d\varrho_1(\Lambda')\le 0.0178\,\varrho_1(\Lambda'),
```

so $\varrho_1(\Lambda')\le 1.02$. ∎

A Gaussian is unbounded, so we also need to know how rarely a challenge, or an honest fold, is large.

**Lemma 4 (tails).** Let $c,c_1,\ldots,c_f$ be independent with distribution $\chi$, and fix vectors $w_1,\ldots,w_f$, not all zero. Let $(Y,Y_0)$ be $`(\Vert\sum_ic_iw_i\Vert^2,\ \tau^2\sum_i\Vert w_i\Vert^2)`$ or $(|c_v|^2,\tau^2)$. Then $`\mathbb{E}\,\mathrm{e}^{tY/Y_0}\le 1/(1-t)`$ for $`0\le t<1`$, $\mathbb{E}Y\le Y_0$, and $\Pr[Y>xY_0]\le x\mathrm{e}^{1-x}$ for $x\ge 1$. Also $\Pr[\Vert c\Vert^2>x\tau^2]\le(x\mathrm{e}^{1-x})^{d/2}$ for $x\ge 1$.

*Proof.* Completing the square, $`\mathbb{E}\,\mathrm{e}^{\langle y,c\rangle}=\mathrm{e}^{\sigma^2\Vert y\Vert^2/2}\varrho_{\hat{s}}(\mathbb{Z}^d-\sigma^2y)/\varrho_{\hat{s}}(\mathbb{Z}^d)\le\mathrm{e}^{\sigma^2\Vert y\Vert^2/2}`$. In the orthonormal coordinates $`\xi_{i,v}=\sqrt{2/d}\,c_{i,v}`$, the quantity $Y$ is a Hermitian form, either $`\sum_v|\sum_i\xi_{i,v}w_{i,v}|^2`$ or $\frac{d}{2}|\xi_v|^2$. Its eigenvalues $\lambda_j\ge 0$ satisfy $2\sigma^2\sum_j\lambda_j=Y_0$, and each occurs twice in the real form $Y=\Vert Wc\Vert^2$. Put $t'=t/Y_0$. For a standard normal vector $G$ we have $`\mathrm{e}^{t'Y}=\mathbb{E}_G\,\mathrm{e}^{\sqrt{2t'}\langle G,Wc\rangle}`$, so

```math
\mathbb{E}\,\mathrm{e}^{t'Y}\le\mathbb{E}_G\,\mathrm{e}^{t'\sigma^2\Vert W^{\top}G\Vert^2}=\prod_j(1-2t'\sigma^2\lambda_j)^{-1}\le(1-t)^{-1}.
```

The derivative at 0 gives the mean, and Markov's inequality at $t=1-1/x$ gives the tail. For $\Vert c\Vert^2$, keep the product, which is $(1-2t'\sigma^2)^{-d/2}$, and take $2t'\sigma^2=1-1/x$. ∎

### Good distributions

Most of what follows needs only the bound of Lemma 3 and a bound on size. Fix $\tau$ and $K_0$. A distribution $\nu$ on $R$ is *good*, with constants $(\omega,L,\Gamma,\varepsilon_t)$, if

- the expectation of Lemma 3 under $\nu$ is at most $\omega\max(2^{-\delta},2^{-K_0})$ for all $J,x,z,t$, and
- the *typical* challenges, those with $\Vert c\Vert\le L$ and $\mathrm{op}(c)\le\Gamma$, have mass at least $1-\varepsilon_t$.

With $t=0$, the first condition bounds the mass of a coset. Taking $NJ$ large, a single point has mass at most $\omega 2^{-K_0}$. Taking $J$ to be each slot in turn, $c-x$ fails to be a unit mod $q$, for fixed $x$, with probability at most

```math
\kappa_u=\omega\sum_{\mathfrak{q}}\max(1/N\mathfrak{q},\,2^{-K_0}).
```

By Lemmas 3 and 4, $\chi$ is good for any $L,\Gamma\ge\tau$, with $\omega=1.02$ and $\varepsilon_t=(x\mathrm{e}^{1-x})^{d/2}+\frac{d}{2}x'\mathrm{e}^{1-x'}$, where $x=L^2/\tau^2$ and $x'=\Gamma^2/\tau^2$. Our statements assume exact sampling. A sampler whose distribution is pointwise at most $1+\varepsilon'$ times a good one is still good, with $\omega$ and $\varepsilon_t$ multiplied by $1+\varepsilon'$. If the good one is $\chi$, the whole bound of Lemma 3 holds with that factor, so such a sampler also serves for the sharp pairs below. For $\varepsilon'\le 1/100$, the errors $\kappa'$ and $\kappa_B$ that sections C and E give for Set I stay below $2^{-131.8}$.

A wide enough uniform distribution is good too, because it is at most a constant times a mixture of shifted Gaussians.

**Lemma 5 (uniform challenges).** Let $`\Pr_{\chi}[\mathrm{op}(c)>\Gamma_{\chi}]\le 2^{-10}`$, $`b\ge d(\Gamma_{\chi}+d+1)`$ and $`\mathcal{C}_b=\{c\in R:\mathrm{op}(c)\le b\}`$. The uniform distribution on $`\mathcal{C}_b`$ is good with constants $(2.78,b,b,0)$, and with exact real arithmetic it is sampled in at most $\mathrm{e}$ expected trials.

*Proof.* Let $\psi$ be the distribution of $c_0+c_1$, with $c_0$ uniform on $`\mathcal{C}_{b+\Gamma_{\chi}}`$ and $c_1\sim\chi$. For $`c\in\mathcal{C}_b`$ we have $`\psi(c)\ge(1-2^{-10})/|\mathcal{C}_{b+\Gamma_{\chi}}|`$.

We compare the sizes of the two sets by volume. A point of the centered unit cube has $\mathrm{op}\le d/2$. So the cubes around the points of $`\mathcal{C}_r`$ cover the polydisc $`\{\mathrm{op}\le r-d/2\}`$ and lie in the polydisc of radius $r+d/2$. The volume of a polydisc is proportional to the $d$-th power of its radius. Hence $`|\mathcal{C}_{b+\Gamma_{\chi}}|/|\mathcal{C}_b|\le(1+(\Gamma_{\chi}+d)/(b-d/2))^d\le\mathrm{e}`$, and the uniform distribution is pointwise at most $\mathrm{e}\psi/(1-2^{-10})$. Given $c_0$, Lemma 3 applies to $c_1$ with shifted $x$ and $z$, and $`1.02\,\mathrm{e}/(1-2^{-10})<2.78`$.

To sample, round a uniform point of the polydisc of radius $b+d/2$, and accept if the result is in $`\mathcal{C}_b`$. Each accepted cube lies inside the polydisc, and acceptance has probability at least $(1+d/(b-d/2))^{-d}\ge 1/\mathrm{e}$. ∎

### Pencils and patterns

The answers that two runs predict form a family $w(c)=s_0+cs_1$, with $s_0,s_1\in K^m$. In a fold we want to bound only the slope $s_1$, and in Bulletproofs we want both halves. If $s_1\ne 0$, define $z_v$ by $`s_{0,v}=-z_vs_{1,v}+s_v^{\perp}`$, with $s_v^{\perp}$ orthogonal to $`s_{1,v}`$. Then

```math
|w(c)_v|^2=|c_v-z_v|^2|s_{1,v}|^2+|s_v^{\perp}|^2,
```

so $z_v$ is the value of $c_v$ that makes the answer smallest at $v$. We draw a small disc around it, of radius $r_v$. While a typical challenge stays outside the disc, the vector that we want is at most $\mathsf{C}$ times as large as the answer at $v$, for a constant $\mathsf{C}$ that a change of scale absorbs. Inside the disc, each halving of the distance can cost two bits of height.

Fix a basic radius $`0<\rho\le\Gamma+1`$, and put $p=\rho^2/\tau^2$. For small $p$, this is about the probability that a Gaussian $c_v$ lands in the likeliest disc of that radius. A *pencil* is a vector $s$ with such a family $w(c)$ and a constant $\mathsf{C}$, of one of three kinds.

- A *fold* has $u,s\in K^m$ and $w(c)=u+cs$, so $(s_0,s_1)=(u,s)$. Here $\mathsf{C}=1/\rho$ and $r_v=\rho$.
- A *pair* has $s=(s_0,s_1)$, $\mathsf{C}=(2\Gamma+2)/\rho$ and $r_v=\rho$. A place is *far*, out of reach of typical challenges, if $|z_v|\ge 2\Gamma+1$.
- A *sharp pair* is a pair with a better constant, defined only for $\nu=\chi$, $\tau=120$, $p=2^{-9}$ and $\Gamma=10.3\tau$. A Gaussian seldom comes near a distant point, so distant discs can be larger: $r_v=\max(\rho,\sqrt{1+|z_v|^2}/16)$. Then $\mathsf{C}=16$, and a place is far if $|z_v|^2>200\tau^2$.

At each place we count the halvings. Put $i_v(c)=0$ if $s_1=0$ or $v$ is far, and otherwise $i_v(c)=\lceil\log_2^{+}(r_v/|c_v-z_v|)\rceil$, which is infinite if $c_v=z_v$.

At the primes we record what $c$ cancels. An enormous denominator would have too many factors to sum over, so we watch only enough of it to reach a given height $H$. Delete prime factors of $\mathrm{den}(s)$ one at a time, in a fixed order, while some deletion keeps the norm at least $2^H$. Call the result $`I'=\prod_PP^{e'_P}`$. (The deletion is only for the analysis: extractors use $I'$ only where it equals $\mathrm{den}(s)$.) The canceled part is $J(c)=\prod_PP^{j_P(c)}$, with $`j_P(c)=\max(0,e'_P-e_P(w(c)))`$.

A *pattern* is a pair $\Pi=(J,(i_v))$ with $J\mid I'$, and the pattern of $c$ is $\Pi(c)=(J(c),(i_v(c)))$. Patterns are ordered coordinatewise. Each has a *gain*, and a number $\delta$ that measures in bits how unlikely it is:

```math
\mathrm{gain}_{\xi}(\Pi)=\log_2NJ+\sum_{i_v>0}\log_2(\xi 4^{i_v}),\qquad\delta(\Pi)=\log_2NJ+\sum_v\delta_{i_v}.
```

Here $\delta_0=0$ and $\delta_i=\log_2(1+\alpha_04^{i-1}/p)$ for $i\ge 1$, with $\alpha_0=0.7$. At $\xi=1$ the gain bounds the bits of height that the challenge hides. Only section D needs a larger $\xi$.

### The bound

The lemma is a Chernoff bound, summed over patterns. Its constants are those sums, with one factor for the primes and one for each place. Lemma 3 says nothing below $2^{-K_0}$, so we treat very unlikely patterns separately. The cutoff is a number $`k_{*}>0`$ with $`\Delta=K_0-k_{*}\ge\max(\delta_1,2)`$.

For $H>0$, $`0<\theta<1`$ and $\xi\ge 1$, put $n_H=H/\log_2N_0+1$, $Z_0(x)=(1+N_0^{-x})^{n_H}/(1-2^{-x})$, and

```math
Z_1(\theta,\xi)=Z_0(1-\theta)\Big(1+\mathrm{e}^{\alpha_0}\sum_{i\ge 1}(\xi 4^i)^{\theta}2^{-\delta_i}\Big)^{d/2},\qquad Z_2(\theta)=Z_0(1-\theta)\Big(1+\mathrm{e}^{\alpha_0}\sum_{i\ge 1}2^{-(1-\theta)\delta_i}\Big)^{d/2}.
```

The errors for passing the cutoff, and for dropping $k$ bits, are

```math
\kappa_{*}=\omega(1+n_H2^{-\Delta})\inf_{\theta}2^{-\theta k_{*}}Z_2(\theta),\qquad\kappa(H,k,\xi)=\omega\inf_{\theta}2^{-\theta k}Z_1(\theta,\xi)+\kappa_{*}.
```

We write $\kappa(H,k)$ for the value at $\xi=1$. Part (d) below is the statement that the extractor of section C uses.

**Lemma 6 (drop).** For a pencil, $H>0$, $T>0$ and $c$ drawn from a good distribution, the following hold.

(a) $`J(c)\,\mathrm{den}(w(c))\subseteq I'`$, and for typical $c$, $`|s_v|\le\mathsf{C}2^{i_v(c)}|w(c)_v|`$ wherever $i_v(c)$ is finite. So for typical $c$, $`\min(h_{\mathsf{C}T}(s),H)\le h_T(w(c))+\mathrm{gain}_1(\Pi(c))`$, and the same holds with $`\log_2N\,\mathrm{den}`$ in place of both heights.

(b) $`\Pr[\delta(\Pi(c))\ge k_{*}]\le\kappa_{*}`$.

(c) $`\mathbb{E}[2^{\theta\,\mathrm{gain}_{\xi}(\Pi(c))};\ \delta(\Pi(c))<k_{*}]\le\omega Z_1(\theta,\xi)`$, so $`\Pr[\mathrm{gain}_{\xi}\ge k\text{ or }\delta\ge k_{*}]\le\kappa(H,k,\xi)`$.

(d) If $H=h+k$ and $`h_{\mathsf{C}T}(s)>H`$, then $`\Pr[c\text{ typical},\ h_T(w(c))\le h]\le\kappa(H,k)`$. The same holds with $`\log_2N\,\mathrm{den}`$ in place of both heights.

*Proof.* *The truncated denominator.* Either nothing is deleted, which is the case if $`N\,\mathrm{den}(s)\le 2^H`$, or $NI'\ge 2^H$. Removing any one factor of $I'$ leaves a norm below $2^H$, so $I'$ has at most $n_H$ odd factors, counted with multiplicity.

*Part (a).* The inclusion says that $`j_P+e_P(w)\ge e'_P`$. If $s_1=0$, then $s=0$ or $|s_v|=|w_v|$, so let $s_1\ne 0$. For a fold, $|s_v|\le|w_v|/|c_v-z_v|\le 2^{i_v}|w_v|/\rho$. For pairs, $`|s_v|^2=(1+|z_v|^2)|s_{1,v}|^2+|s_v^{\perp}|^2`$, so

```math
|s_v|/|w_v|\le\max\big(1,\sqrt{1+|z_v|^2}/|c_v-z_v|\big).
```

At a place that is not far, both kinds of pair have $\sqrt{1+|z_v|^2}\le\mathsf{C}r_v$ and $\mathsf{C}\ge 2$, which gives the claim. At a far place of a pair, $|c_v-z_v|\ge|z_v|-\Gamma\ge(|z_v|+1)/2$, so the ratio is at most 2. At a far place of a sharp pair, $|c_v-z_v|\ge|z_v|-10.3\tau\ge 0.27|z_v|$, so the ratio is below 4.

For the heights, the truncation gives $`\min(h_{\mathsf{C}T}(s),H)\le\log_2NI'+\sum_v2\log_2^{+}(|s_v|/\mathsf{C}T)`$. Now use $`\log_2NI'\le\log_2NJ(c)+\log_2N\,\mathrm{den}(w)`$ and $\log_2^{+}(|s_v|/\mathsf{C}T)\le\log_2^{+}(|w_v|/T)+i_v$.

*One pattern.* Let $\Pi=(J,(i_v))$ be finite, with $n(\Pi)$ places where $i_v>0$. We claim that

```math
\Pr[\Pi\le\Pi(c)]\le\omega\,\mathrm{e}^{\alpha_0n(\Pi)}\max(2^{-\delta(\Pi)},2^{-K_0}).
```

First, the challenges that cancel $J$ lie in one coset of $J$. Let $j_P(c),j_P(c')\ge j\ge 1$. Then $w=w(c)$ and $w'=w(c')$ have exponent at most $`e'_P-j`$ at $P$. We have $(c-c')s_1=w-w'$ and $(c-c')s_0=cw'-c'w$, so $`e_P((c-c')s)\le e'_P-j`$ for every kind of pencil. As $`e_P(s)\ge e'_P\ge 1`$, some coordinate of $s$ has order $-e_P(s)$, so $`\mathrm{ord}_P(c-c')\ge e_P(s)-e'_P+j\ge j`$.

Second, we cover each disc with a bump. If $i_v(c)\ge i\ge 1$, then $v$ is not far and $`|c_v-z_v|<r_v2^{-(i-1)}`$. So $1\le\mathrm{e}^{\alpha_0}\mathrm{e}^{-t_v|c_v-z_v|^2}$ for $t_v=\alpha_04^{i-1}/r_v^2$. If every $r_v$ is $\rho$, then $\log_2(1+t_v\tau^2)=\delta_i$, and the claim holds because the distribution is good.

For a sharp pair, the last product in Lemma 3 pays for the larger discs. Let $v$ be a place that is not far, with $r_v>\rho$. Put $x=|z_v|^2/\tau^2\le 200$ and $x'=x+\tau^{-2}$, so that $r_v>\rho$ means $x'>1/2$. Then $y=t_v\tau^2=256\alpha_04^{i-1}/x'\ge 179.2/x'$, while $2^{\delta_i}=1+2x'y$. The factor of Lemma 3 at $v$ is $\mathrm{e}^{-xy/(1+y)}\le\mathrm{e}^{-\phi}$, where $\phi=179.2x/(x'+179.2)$ increases with $x$. For $x'\le 10$ we have $\phi\ge 0.947x'-10^{-4}\ge\ln 2x'$, since $0.947x'-\ln 2x'$ has minimum $1-\ln(2/0.947)>0.25$. For $10\le x'\le 201$ we have $\phi>9>\ln 402$. So the factor is at most $1/(2x')\le(1+y)/(1+2x'y)$. It turns $1/(1+y)$ into $2^{-\delta_i}$, and against $2^{-K_0}$ it is at most 1. This proves the claim.

*Part (c).* Sum the claim over the finite $\Pi$ with $`\delta(\Pi)<k_{*}<K_0`$, weighted by $`2^{\theta\,\mathrm{gain}_{\xi}}`$, and then extend the sum to all finite patterns. The sum $`\sum_{\Pi}\mathrm{e}^{\alpha_0n}2^{\theta\,\mathrm{gain}_{\xi}-\delta}`$ factors over primes and places. The prime $P_2$ contributes at most $1/(1-2^{\theta-1})$. An odd $P$ contributes $`1+x+\ldots+x^{e'_P}\le(1+x)^{e'_P}`$, with $x=(NP)^{\theta-1}\le N_0^{\theta-1}$. Each place contributes the bracket of $Z_1$. Markov's inequality and (b) give the second claim. In the same way, $`\sum_{\Pi}\mathrm{e}^{\alpha_0n}2^{-(1-\theta)\delta}\le Z_2(\theta)`$.

*Part (b).* If $`\delta(\Pi(c))\ge k_{*}`$, climb from the empty pattern toward $\Pi(c)$ by single steps, each adding one prime factor or one unit of one $i_v$. Let $\Pi$ be the first pattern with $`\delta(\Pi)\ge k_{*}`$, reached from $\Pi'$. It exists because $\delta_i\to\infty$. The patterns with $`k_{*}\le\delta\le K_0`$ have total probability at most $`\omega\sum\mathrm{e}^{\alpha_0n}2^{-\delta}2^{\theta(\delta-k_{*})}\le\omega 2^{-\theta k_{*}}Z_2`$.

Otherwise the last step exceeds $\Delta$. A step at a place adds $\delta_1$ or $`\delta_{i+1}-\delta_i\le 2`$, and $P_2$ adds 1, so the step is one of at most $n_H$ odd primes. These cases have probability at most

```math
\omega n_H2^{-K_0}\sum_{\delta(\Pi')<k_{*}}\mathrm{e}^{\alpha_0n(\Pi')}\le\omega n_H2^{-K_0}2^{(1-\theta)k_{*}}Z_2=\omega n_H2^{-\Delta}2^{-\theta k_{*}}Z_2.
```

*Part (d).* By (a), the event forces $`\mathrm{gain}_1\ge k`$. Apply (c). ∎

Lean proves the step at the primes. If two challenges cancel the same power of a prime, they are congruent modulo that prime power (`coset_val` and `coset_dedekind` for a fold, `coset_pair` for a pair), hence also modulo $J$ (`coset_crt`). At the places it proves only the bound for a fold, $|w(c)_v|\ge|s_v|\,|c_v-z_v|$ (`proj_inf`). The bounds for pairs, the probabilities and the sums over patterns are on paper.

A large drop is no artifact of the proof: a lucky challenge really does cancel a large denominator.

**Proposition 7 (the drop is real).** For $c\sim\chi$ and an ideal $J\ne 0$, $\Pr[c\in J]\ge 1/NJ$. Hence no $`k<131`$ satisfies Lemma 6(d) for folds with error $2^{-132}$, when $`\varepsilon_t<2^{-132}`$.

*Proof.* We have $`\varrho_{\hat{s}}(J+x)\le\varrho_{\hat{s}}(J)`$, so the zero coset is the heaviest of the $NJ$ cosets. Take $u=0$, $s=(1-X)^{-131}$, $h=0$ and $T=(\Gamma+1)\mathrm{op}(s)$. Then $`h_{T/\rho}(s)=131`$, and $h_T(cs)=0$ for typical $c\in P_2^{131}$, an event of probability above $2^{-132}$. ∎

### Parameters

**Set I** has the Gaussian challenges of the opening, and aims at an error of $2^{-132}$. It takes $d=256$, $\sigma=7.5$, $p=2^{-9}$, $`k_{*}=344`$, $L=1.67\tau$ and $\Gamma=10.3\tau$. These give $\tau=120$, $\rho^2=28.125$, $K_0=354.47$ and $\varepsilon_t\le 2^{-137.7}$. We start from the height $H_0=17$ of Lemma 1(i), and put $`H_j=H_{j-1}+k_j`$. We [compute](../../code/recursion/lattice-fold-height-extraction/constants.py) that $\kappa(H_j,k_j)\le 2^{-132}$ for these values:

| Level $j$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Drop $k_j$ | 188 | 193 | 199 | 204 | 208 | 212 | 216 | 220 | 223 | 226 | 229 |
| Height $H_j$ | 205 | 398 | 597 | 801 | 1009 | 1221 | 1437 | 1657 | 1880 | 2106 | 2335 |

The drops creep upward because a larger denominator has more factors to cancel. They stay within a factor of two of the 131 bits that Proposition 7 requires. Set I also assumes $\kappa_u\le 2^{-137.9}$. This holds if $`\sum_{\mathfrak{q}}1/N\mathfrak{q}\le 2^{-138}`$: for example, with 64 slots of norm at least $2^{144}$, or with any prime $q\ge 2^{146}$.

**The asymptotic set** takes $`\lambda\le d<2\lambda`$, $\sigma^2=2.1d$, $p=1/d$, $`k_{*}=\lfloor 2.9d\rfloor`$, $L=3\tau$, $\Gamma=\tau\sqrt{d}$, $k=3d$ and $H=O(d\log d)$. Then $\hat{s}\ge 8\eta$, so $K_0\ge 3d$ and $\Delta\ge 0.1d\ge\delta_1$. Also $\tau=O(d)$ and $n_H=O(d)$. We will need two estimates, both for $\xi\le 6.25$.

- For $\theta\le 1/2$ the bracket of $Z_1$ is $1+O(1/d)$. That of $Z_2(1/2)$ is $1+O(d^{-1/2})$, and $Z_0(1/2)=2^{O(\sqrt{d})}$. So $`\kappa_{*}`$, $\kappa(H,3d,\xi)$ and $\varepsilon_t$ are at most $2^{-1.4d}$ for large $d$.
- For $\theta\le 3/\log_2d$ we have $N_0^{\theta-1}\le(2d)^{\theta-1}\le 8/d$, so $Z_1(\theta,\xi)=O(1)$.

For the uniform challenges of Lemma 5, $b\ge d(\tau\sqrt{d}+d+1)=O(\lambda^{2.5})$ suffices, and then $L=\Gamma=b$. The set assumes $\kappa_u\le 2^{-\lambda}$. A prime $q\equiv 5\bmod 8$ with $q>16$ has two slots of norm $q^{d/2}$, and satisfies this.

## C. One fold

The extractor wants the prover's answer to a challenge that avoids some small bad set, and that set depends on earlier answers. It could retry until it gets one, but a prover who answers only bad challenges would keep it waiting forever. So after each failed try it gives up with a small probability. We state this loop in general, since every extractor on this page is built from it.

Let $\nu$ be a distribution on a set of *contents*. These are challenges here, and the contents of a random oracle's entries in sections F and G. A *line* is a randomized algorithm $\mathsf{F}$ that maps a content $c$ to an answer or fails, such as a prover with all its challenges but one held fixed. Let $`\mathsf{p}=\Pr_{c\sim\nu}[\mathsf{F}(c)\text{ answers}]`$. Take a decidable set $G$, and a fixed rational $`\kappa_G<1`$ with $\nu(G)\ge 1-\kappa_G$; an error bound used as $\kappa_G$ is rounded up to a rational. Then $\mathrm{Retry}(G,\kappa_G)$ repeats the following try.

> Draw $c\sim\nu$, and run $\mathsf{F}(c)$ with fresh randomness. If it answers $w$ and $c\in G$, return $(c,w)$. Otherwise abort with probability $\kappa_G$.

The loop may take about $1/\mathsf{p}$ tries. But we enter it only after the prover has answered once, which happens with probability $\mathsf{p}$, so on average it costs about one try.

**Lemma 8 (the cost of Retry).** Let a random history, independent of the randomness of Retry, determine $G$ and whether Retry is entered, with $\Pr[\text{entered}]\le\mathsf{p}$. Then, without conditioning on entry:

- Retry ends with probability 1, at an expected cost of at most $\mathbb{E}[\text{cost of one try}]/(1-\kappa_G)$.
- It aborts with probability at most $\kappa_G/(1-\kappa_G)$.
- Let $\phi\ge 0$ be a function of history, content and answer, with $`\mathbb{E}_{c,\mathsf{F}}[\phi;\ \mathsf{F}(c)\text{ answers},\,c\in G]\le\Phi`$ for every history. Then $\mathbb{E}[\phi;\text{ Retry returns}]\le\Phi/(1-\kappa_G)$.

*Proof.* If $\mathsf{p}=0$, Retry is never entered. Otherwise fix a history that enters, and write $\kappa=\kappa_G$. With $\mathsf{g}=\Pr[\text{answer},c\in G]\ge\mathsf{p}-\kappa$, a try ends the loop with probability $\kappa+\mathsf{g}(1-\kappa)\ge\mathsf{p}(1-\kappa)+\kappa^2$. Tries are independent and identically distributed, so their expected number is at most $1/(\mathsf{p}(1-\kappa))$. Whether a try is made depends only on earlier tries. So the expected total of the cost, of the indicator of aborting, or of $\phi$, is that number times the expectation for one try. Multiply by the probability of entry. ∎

### The extractor

In the *fold game*, statements $(M,t_0),(M,t_1),\ldots,(M,t_f)$ are fixed. A randomized prover receives $c\sim\nu^f$, where $\nu$ is good. With probability $\epsilon$ it *answers*, either with a witness in $\mathcal{H}(T,h)$ for $(M,t_0+\sum_ic_it_i)$ or with a break. We allow fractions and breaks so that this prover can itself be the extractor of the level above. The line for input $i$ is the prover with the other challenges fixed.

The extractor runs the prover once to get $(c,w)$, and fails if there is no answer or some $c_i$ is atypical. Whenever an answer is a break, it outputs that at once. For each $i$ it does *the step*:

1. *Find a candidate.* Get $`(c',w')=\mathrm{Retry}(\{\text{typical},\ c'-c_i\text{ a unit mod }q\},\ \kappa_u+\varepsilon_t)`$. Put $s_i=(w-w')/(c_i-c')$ and $u=w-c_is_i$.
2. *Measure it.* If $`h_{T/\rho}(s_i)\le h+k`$, keep $s_i$.
3. *Otherwise find a contradiction.* The candidate is too high, so by the drop lemma almost every prediction $u+c''s_i$ is too high to be an answer. Get $`(c'',w'')=\mathrm{Retry}(\{\text{typical},\ h_T(u+c''s_i)>h\},\ \kappa(h+k,k)+\varepsilon_t)`$, and output $x=(c'-c'')w+(c''-c_i)w'+(c_i-c')w''$.

Put $\kappa_0=\kappa(h+k,k)+\kappa_u+3\varepsilon_t$, which we take to be below 1, and $\kappa'=\kappa_0/(1-\kappa_0)$. For Set I and $`(h,k)=(H_{j-1},k_j)`$ with $j\le 11$, we have $\kappa'\le 2^{-131.8}$.

**Theorem 1 (one fold).** The extractor makes at most $1+2f(1+\kappa')$ expected runs. With probability at least $\epsilon-f\kappa'$ it outputs one of the following:

- witnesses $s_i\in\mathcal{H}(T/\rho,h+k)$ for $(M,t_i)$, for $i=1,\ldots,f$ (nothing is extracted for $t_0$);
- a break that the prover gave it;
- a break of degree at most $3h+d\log_2(5.2LT)$, which gives a $5.2LTg(3h)$-solution.

If all the prover's witnesses are integral and of norm at most $B$, that last break is itself a $5.2\Gamma B$-solution.

*Proof.* The set of the first Retry has the stated mass because $\nu$ is good. The pencil $(u,s_i)$ is fixed before $c''$ is drawn, so the set of the second has it by Lemma 6(d). Given the other challenges, the first run is a run of line $i$, so each Retry is entered with probability at most $\mathsf{p}$. Lemma 8, averaged over the other challenges, bounds the runs and the aborts, and atypical first challenges cost $f\varepsilon_t$. As $c_i-c'$ is a unit mod $q$, we have $`s_i\in R_{(q)}^m`$ and $Ms_i=t_i\bmod q$.

In item 3, the coefficients $\gamma=(c'-c'',c''-c_i,c_i-c')$ annihilate $(1,1,1)$ and $(c_i,c',c'')$, so $Ax=0\bmod q$. Since $w=u+c_is_i$ and $w'=u+c's_i$,

```math
x=(c_i-c')(w''-u-c''s_i),
```

which is nonzero because $`h_T(w'')\le h<h_T(u+c''s_i)`$.

It remains to bound $x$. The $\gamma_l$ are the sides of a triangle. For three points of norm at most $r$, the squared sides sum to $3\sum\Vert c\Vert^2-\Vert\sum c\Vert^2\le 9r^2$. So $\sum\Vert\gamma_l\Vert\le\sqrt{27}L\le 5.2L$, and Lemmas 1(ii) and 2 apply. For integral answers, the same bound at each place gives $`|x_v|^2\le 9\Gamma^2(|w_v|^2+|w'_v|^2+|w''_v|^2)`$, so $\Vert x\Vert^2\le 27\Gamma^2B^2$. ∎

Lean proves the algebra of item 3, with denominators cleared as in Theorem 2 below: $x$ is in the kernel, has the displayed form, and is nonzero exactly off the pencil (`three_answers`). The bounds on $x$, the runs and the error are on paper.

In Set I, level $j$ takes witnesses with $`h_T\le H_{j-1}`$ to witnesses with $`h_{T/5.3}\le H_j`$, or solves Module-SIS with norm $`2^{19.8+3H_{j-1}/256}T`$. The output has the same shape as the input. So after $j$ nested levels from an integral witness of norm $B$, the witnesses are in $\mathcal{H}(2B\rho^{-j},H_j)$. Theorem 5 makes this exact for trees of merges.

## D. Clearing a small denominator

As $d$ grows, slide reduction at a constant block size loses a factor $2^{\Theta(d)}$. For asymptotic results we therefore carry an explicit relaxed opening $(a,z)$ from level to level, and let its slack grow only by a polynomial factor. At $d=256$, Lemma 2 gives smaller bounds, so none of our figures uses this section.

Suppose that the third answer $z/a$ lies *on the pencil*, that is, it equals the prediction $w(c)$. Then its slack $a$ almost serves for $s$ too. It misses only what the challenge hid: the factor $J(c)$ of the denominator, and $i_v(c)$ halvings at each place. So we look for a short multiplier $`a^{*}\in J(c)`$ that is especially small at those places, and take $`a^{*}a`$ as the new slack.

We find it by the method of [Blum, Kalai and Wasserman](https://doi.org/10.1145/792538.792543) (STOC 2000) and of [Wagner](https://doi.org/10.1007/3-540-45708-9_19) (CRYPTO 2002), which sorts random samples into buckets, subtracts within each bucket, and repeats. The search is cheap only because the ideal's norm is small. A norm of $2^{\Theta(d)}$ would take it beyond polynomial time, but by the drop lemma a fresh challenge rarely hides that much.

**Lemma 9 (a short multiplier).** Let $J\ne 0$ be an ideal, $i_v\ge 0$ and $\ell\ge 1$ integers, and $S\subset R$ a set that we can sample uniformly, whose elements have $\mathrm{op}\le\Omega/2$. Put

```math
M_c=NJ\prod_{i_v>0}6.25\cdot 4^{i_v},\qquad M_b=\lceil 6M_c^{1/\ell}\rceil,\qquad n_1=2^{\ell+1}M_b,\qquad\Omega'=0.71\cdot 2^{\ell}\Omega,
```

and let $|S|\ge 4n_1M_c$. An algorithm using at most $\frac{8}{3}n_1$ expected samples, and polynomial time per sample, finds $`0\ne a^{*}\in J`$ with $`|a_v^{*}|\le\Omega'2^{-i_v}`$ for all $v$.

*Proof.* We describe each sample by coordinates that take at most $M_c$ values in all, and clear them in $\ell$ stages of at most $M_b$ buckets each.

*Digits* describe the class mod $J$. Let $\epsilon_1,\ldots,\epsilon_d$ be the coefficient basis and $`G_k=J+\sum_{j>k}\mathbb{Z}\epsilon_j`$, so that $G_0=R$ and $G_d=J$. The quotient $`G_{k-1}/G_k`$ is cyclic, generated by $\epsilon_k$, and its orders $`\mathsf{h}_k`$ satisfy $`\prod_k\mathsf{h}_k=NJ`$. Define the digits $`x_k\in[0,\mathsf{h}_k)`$ of $x$ by $`x-\sum_{j\le k}x_j\epsilon_j\in G_k`$. They depend only on $x\bmod J$, and are computed from the normal form of $J$. If $x$ and $y$ share their first $k-1$ digits, then $`x-y\in G_{k-1}`$, and its digit $k$ is $`x_k-y_k\bmod\mathsf{h}_k`$.

*Indices* describe the position at each place with $i_v>0$. Put $o_v=\Omega 2^{-i_v}/2$, and give a sample $x$ the two indices $`\lfloor\mathrm{Re}\,x_v/o_v\rfloor`$ and $`\lfloor\mathrm{Im}\,x_v/o_v\rfloor`$. Each takes at most $2^{i_v+1}+1\le 2.5\cdot 2^{i_v}$ values. The index of a signed sum of samples is the signed sum of their indices. A sample's digits and indices together are its *label*, so there are at most $M_c$ labels.

*Stages.* Draw $n_1$ samples. Stage $t=0,\ldots,\ell-1$ holds a list of signed sums of $2^t$ samples, with no sample used twice, and an ordered list of the coordinates that are still open, digits first. Each open coordinate has a *reading* among $n$ consecutive integers, and $n$ is its *range*. A digit is read as its representative in a known interval. An index lies in a known interval, and is read as its distance from the left end, divided by $2^t$ and rounded down.

The stage takes open coordinates whole, as long as the product $\mathsf{w}$ of their ranges stays at most $M_b$. If another remains, of range $n$, the stage cuts its readings into at most $`n'=\lfloor M_b/\mathsf{w}\rfloor<n`$ intervals of length $l=\lceil n/n'\rceil$. Elements that agree on the whole coordinates and on the interval share a bucket. Pair them within buckets, and subtract.

*Progress.* Digits taken whole become zero and stay zero. A cut digit now has a representative in $[-(l-1),l-1]$, so its range is $`\min(2l-1,\mathsf{h}_k)`$. A cut index is now below $l2^t$ in absolute value, so its range in units of $2^{t+1}$ is at most $l$. The cut coordinate comes first in the next stage, where it is taken whole or cut again. An untouched digit keeps its range $`\mathsf{h}_k`$. An untouched index has never been cut, so it lies in an interval of width $2^{t+1}(n-1)$ and keeps its range $n$.

Since $`2l-1<2n/n'+1\le 3n/n'\le 6n\mathsf{w}/M_b`$, each stage with a cut divides the product of the open ranges by at least $M_b/6\ge M_c^{1/\ell}$. That product starts at no more than $M_c$, so the last stage finds it at most $M_c^{1/\ell}\le M_b$, and takes everything that is open. Each bucket wastes at most one element, so the lengths of the lists obey $`n_{\mathrm{new}}+M_b\ge(n_{\mathrm{old}}+M_b)/2`$, and at least $M_b$ elements survive.

*The output is short.* Let $`a^{*}`$ be the first survivor. All its digits vanish, so $`a^{*}\in J`$. An index taken whole at stage $t$ is then below $2^t$ in absolute value, and it at most doubles in each later stage, so it ends below $2^{\ell-1}$. The fractional parts, $2^{\ell-1}$ of each sign, sum to less than $2^{\ell-1}$ in absolute value. So $`|a_v^{*}|<\sqrt{2}\,2^{\ell}o_v\le\Omega'2^{-i_v}`$. Where $i_v=0$, we simply have $`|a_v^{*}|\le 2^{\ell}\Omega/2`$.

*The output is often nonzero.* All decisions depend only on the labels, and given the labels, the samples are independent and uniform among the elements that bear them. A sample is the only element of $S$ with its label with probability at most $M_c/|S|$, so with probability at least $3/4$ none is. Then, given all the samples in $`a^{*}`$ but one, $`a^{*}=0`$ has probability at most $1/2$. So a pass succeeds with probability at least $3/8$, and we repeat until one does. ∎

In the asymptotic set, take $\ell=\log_2d$ and $S=[-2^{10},2^{10}]^d$. Then $\Omega=2^{11}d$ and $`\Omega'<2^{11}d^2`$, and $|S|\ge 2^{11d}\ge 4n_1M_c$ whenever $M_c\le 2^{9d}$.

The extractor needs a third challenge whose pattern it can afford to search. Given a pencil and a bound $H$, let $\Pi(c)$ be the pattern for $H+3d$, and define a set $`G^{*}`$ of typical challenges by cases.

- If $`\log_2N\,\mathrm{den}(s)>H+3d`$, then $`G^{*}`$ holds those with $`\log_2N\,\mathrm{den}(w(c))>H`$, whose prediction cannot be an answer.
- Otherwise it holds those with $`\mathrm{gain}_{6.25}<3d`$ and $`\delta<k_{*}`$. Here $I'=\mathrm{den}(s)$, and the exponent of $J(c)$ at $P$ is $e_P(s)-\min(e_P(s),e_P(w(c)))$. So we can compute $J(c)=\mathrm{den}(s)(\mathrm{den}(s)+\mathrm{den}(w(c)))^{-1}$ without factoring.

**Lemma 10 (the new slack).** In the asymptotic set, $`G^{*}`$ misses mass at most $\kappa(H+3d,3d,6.25)+\varepsilon_t$. Let a Retry on a subset of $`G^{*}`$, entered as in Lemma 8, return $c$ and $(a,z)$, with the bounds of $\mathcal{X}(\alpha,\zeta,H)$ and $z/a=w(c)$. Then Lemma 9 for $\Pi(c)$ gives $`(a^{*}a,\,a^{*}as)`$, with the bounds of $\mathcal{X}(\Omega'\alpha,\mathsf{C}\Omega'\zeta,H+3d)$. The expected cost of this search, without conditioning on entry, is polynomial.

*Proof.* The mass comes from Lemma 6(d) in the first case, since $Z_1$ increases with $\xi$, and from Lemma 6(c) in the second. An answer on the pencil has $`\log_2N\,\mathrm{den}(w(c))\le H`$, which excludes the first case. In the second, all $i_v$ are finite and $`M_c=2^{\mathrm{gain}_{6.25}}<2^{3d}`$. By Lemma 6(a),

```math
a^{*}a\in J(c)\,\mathrm{den}(w(c))\subseteq\mathrm{den}(s)\qquad\text{and}\qquad|a_v^{*}a_vs_v|\le\Omega'2^{-i_v}\cdot\mathsf{C}2^{i_v}|a_vw(c)_v|.
```

Taking mean squares gives the bound on the norm. The search takes $O(d(1+M_c^{1/\ell}))$ expected samples. Apply Lemma 8 with $\phi=1+M_c^{1/\ell}$, for which Lemma 6(c) gives $\Phi=1+\omega Z_1(1/\log_2d,6.25)=O(1)$. ∎

Lean proves the displayed inclusion and the bound at one place of a fold, given a multiplier with the properties of Lemma 9 (`mult_ideal`, `mult_ideal_exists`, `cell_le`, `mult_place`). The search for the multiplier is on paper.

**Theorem 2 (one fold, asymptotically).** In the asymptotic set, let the answers of the fold game be witnesses in $\mathcal{X}(\alpha,\zeta,H)$, or solutions. There is an extractor with $1+2f(1+o(1))$ expected runs and polynomial further expected time. With probability at least $\epsilon-O(f2^{-\lambda})$, it outputs witnesses in $\mathcal{X}(\Omega'\alpha,\Omega'\zeta/\rho,H+3d)$ for $(M,t_1),\ldots,(M,t_f)$, or a solution that the prover gave it, or a $5.2\Gamma\alpha^2\zeta$-solution.

*Proof.* Replace items 2 and 3 of the step by a Retry on $`G^{*}`$, which is always made. If the answer is on the pencil, use Lemma 10. Otherwise $x\ne 0$, as in Theorem 1. Then $aa'a''x=\gamma_1a'a''z+\gamma_2aa''z'+\gamma_3aa'z''$ is integral and in the kernel, and it is bounded as in the integral case, with an extra factor $\alpha^2$. ∎

So each level multiplies the slack by $O(\lambda^2)$, where two-run extraction squares it.

## E. Lattice Bulletproofs

Lattice Bulletproofs prove knowledge of a short preimage by folding its two halves together, again and again. The usual analysis needs a small set of challenges, so the protocol has to be repeated (section I). With heights we can use wide challenges and run it once.

### The protocol

The statement is $(A,y)$, and the witness is a short $w\in R^m$ with $Aw=y$, where $m=2^{\mu}m_0$. A round splits $`A=(A_0\ A_1)`$ and $w=(w^0,w^1)$. The prover sends the cross terms $y_L=A_1w^0$ and $y_R=A_0w^1$, and the verifier sends a challenge $c$. They continue with

```math
A'=cA_0+A_1,\qquad y'=y_L+cy+c^2y_R,\qquad w'=w^0+cw^1.
```

After $\mu$ rounds the prover sends $w\in R^{m_0}$, and the verifier checks the equation and a norm. We analyze two variants. The *uniform variant* takes $b$ as in Lemma 5, and for $m_0=1$ it is Figure 5 of [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038), whose $\beta$ is our $b+1$. The *Gaussian variant* has much shorter challenges. The last three rows of the table are constants for the analysis.

| | Uniform variant | Gaussian variant |
| --- | --- | --- |
| Challenge | uniform on $`\mathcal{C}_b`$ | drawn from $\chi$ |
| Final check | $\mathrm{op}(w)\le B$ | $\Vert w\Vert\le B$ |
| Starting scale $T_0$; height $H_0$ | $B$; 0 | $2B$; $\lceil d/(8\mathrm{e}\ln 2)\rceil$, which is 17 in Set I |
| Constant $\mathsf{C}$ of the pair | $(2b+2)/\rho$ | $(2\Gamma+2)/\rho$, or 16 in Set I (a sharp pair) |
| $L'$; $M'$ | $b+1$; $b+1$ | $\sqrt{1+L^2}$; $2L'$ |

**Lemma 11 (completeness).** For an honest prover the equation always holds. The uniform variant with $`B=\sqrt{m_0}\,\alpha(b+1)^{\mu}`$ accepts every witness whose coordinates have $\mathrm{op}\le\alpha$. The Gaussian variant with $B=B_0(\Theta\tau)^{\mu}$ rejects a witness of norm at most $B_0$ with probability at most $\big((r+1)^{r+1}\mathrm{e}^{-r+1/\tau^2}\Theta^{-2r}\big)^{\mu}$, for every $r\ge 1$. In Set I, with $\mu=10$, $r=11$ and $\Theta=2^{1.82}$, this is below $2^{-128}$.

*Proof.* We have $(cA_0+A_1)(w^0+cw^1)=y_L+cy+c^2y_R$. In the uniform variant, a round multiplies the bound on each coordinate by $1+b$. In the Gaussian variant $`|w'_v|^2\le(1+|c_v|^2)|w_v|^2`$, so the final squared norm is at most $B_0^2$ times a weighted mean over $v$ of $`\prod_i(1+|c_{i,v}|^2)`$. Put $Y=(1+|c_v|^2)/\tau^2$. By convexity and independence, the $r$-th moment of that squared norm is at most $`B_0^{2r}\tau^{2r\mu}\max_v(\mathbb{E}\,Y^r)^{\mu}`$. Use $Y^r\le(r/\mathrm{e}t)^r\mathrm{e}^{tY}$ and Lemma 4 at $t=r/(r+1)$, and then Markov's inequality. ∎

### Extraction

The protocol has *knowledge error* $\kappa$ with $\mathsf{t}$ runs if there is an extractor with the following property. For every $(A,y)$ and every deterministic prover that is accepted with probability $\epsilon$, it runs the prover at most $\mathsf{t}$ times in expectation, and produces the stated output with probability at least $\epsilon-\kappa$.

Our extractor undoes one round at a time, starting from the last. Two answers give a candidate $s=(s_0,s_1)$ for both halves. A third answer on its pencil shows that the candidate satisfies the equation and has small height. If the third answer is off the pencil, we need a fourth to make a break, because $y'$ is quadratic in $c$.

Put $T_j=\mathsf{C}^jT_0$ and $`H_j=H_{j-1}+k_j`$. The error of a round is $\kappa_B=\kappa_0/(1-\kappa_0)$, where now

```math
\kappa_0=\max_j\kappa(H_j,k_j)+3\kappa_u+3\omega 2^{-K_0}+4\varepsilon_t<1.
```

For the Gaussian variant in Set I with $\mu\le 11$, we have $\kappa_B\le 2^{-131.8}$. Part (a) of the theorem is the concrete statement, and part (b) the asymptotic one. Part (c) adds that for uniform challenges, the slack need not grow with the number of rounds at all.

**Theorem 3 (Bulletproofs in one repetition).**

(a) Either variant has knowledge error $\mu\kappa_B$ with $(4+3\kappa_B)^{\mu}$ runs. The output is a witness in $`\mathcal{H}(T_{\mu},H_{\mu})`$, or a $\beta$-solution for $A$ with $`\beta=\max_{j<\mu}32M^{\prime 4}L^{\prime\,\mu-1-j}T_j\,g(4H_j)`$.

(b) In the asymptotic set with $\mu=O(\log\lambda)$, either variant has knowledge error $O(\mu 2^{-\lambda})$ with $O(4^{\mu})$ runs and polynomial further expected time. The output is a witness in $\mathcal{X}(\Omega^{\prime\mu},(\mathsf{C}\Omega')^{\mu}B,3d\mu)$, or a solution with $`\beta=\max_{j<\mu}32(\Gamma+1)^{\mu+3-j}(\mathsf{C}\Omega^{\prime 4})^jB`$. This is $\lambda^{O(\mu)}B$ if $\Gamma=\mathrm{poly}(\lambda)$.

(c) In the setting of (b), and with its error and cost, the uniform variant has a second extractor. The output is a witness $`s\in\mathcal{H}(T_{\mu},3d)`$ with a slack $0\ne a\in\mathrm{den}(s)$ such that $`\mathrm{op}(a)\le\Omega'<2^{11}d^2`$ and $`\mathrm{op}(as)\le 2\Omega'T_{\mu}`$, or a solution with $`\beta=\max_{j<\mu}64(b+1)^{\mu+3-j}\Omega^{\prime 4}T_j`$.

In (b) and (c), let $b$ be polynomial in $\lambda$ and $B=\lambda^{O(\mu)}$, which by Lemma 11 is enough for a witness of polynomial length and norm. Then $\log_2\beta=O(\mu\log\lambda)$, so $\log_2q=O(\mu\log\lambda)$ suffices for $q>\beta$. By the [core-SVP estimate](../../conventions.md#lattices), Module-SIS at such a modulus and bound has block size $O(n\lambda/\mu)$, so $\lambda$ bits of security take rank $n=\Omega(\mu)$.

*Proof of (a).* We build an extractor $`\mathsf{E}_j`$ for a prover with $j$ rounds left. $`\mathsf{E}_0`$ answers with the accepted $w$, which is in $\mathcal{H}(T_0,H_0)$ by Lemma 1(i). $`\mathsf{E}_{j+1}`$ reads $y_L$ and $y_R$, and uses the line that continues the prover with $c$ and runs $`\mathsf{E}_j`$ on it. Write $T=T_j$, $h=H_j$ and $Y(c)=y_L+cy+c^2y_R$. Every Retry below asks for a typical challenge, and whenever the answer to a typical $c_l$ is a break $x$, the extractor outputs $(c_lx,x)$.

1. Run the line once to get $(c_1,w_1)$. Fail if there is no answer or $c_1$ is atypical.
2. Retry for $c_2$, with $c_2-c_1$ a unit mod $q$. Put $s_1=(w_1-w_2)/(c_1-c_2)$, $s_0=w_1-c_1s_1$ and $s=(s_0,s_1)$, whose entries lie in $`R_{(q)}`$.
3. Retry for $c_3$, with both differences units mod $q$. If $`h_{\mathsf{C}T}(s)>H_{j+1}`$, also require $h_T(s_0+c_3s_1)>h$. If $w_3=s_0+c_3s_1$, output $s$.
4. Otherwise Retry for $`c_4\notin\{c_1,c_2,c_3\}`$, and output $x=\sum_l\gamma_l(c_lw_l,w_l)$. Here $\gamma_l=(-1)^lV_l$, and $V_l$ is the Vandermonde determinant of the three challenges other than $c_l$.

*The witness.* An answer has $h_T(w_3)\le h$. So if it is on the pencil, the extra requirement was not imposed, and $`h_{T_{j+1}}(s)\le H_{j+1}`$. The polynomial $(cA_0+A_1)(s_0+cs_1)-Y(c)$ over $R_q^n$ has degree at most 2, and it vanishes at three points whose Vandermonde determinant is a unit. So its linear coefficient $A_0s_0+A_1s_1-y$ is zero.

*The break.* For a polynomial $\pi$ of degree at most 3, the sum $\sum_l\gamma_l\pi(c_l)$ is its cubic coefficient times $\pm V$, where $V\ne 0$ is the determinant of all four challenges. So $Ax=\sum_l\gamma_lY(c_l)=0$. If $x$ were zero, the interpolant $\pi$ of the $w_l$ over $K$ would have no cubic term, and neither would $c\pi(c)$. Then $\pi$ would be linear, although $w_3$ is off the pencil.

To bound $x$, put $`M_v=\max_l(1+|c_{l,v}|^2)^{1/2}`$, so that $`|V_{l,v}|(1+|c_{l,v}|^2)^{1/2}\le 8M_v^4`$. The geometric mean of $M_v$ is at most $M'$, because $M_v\le b+1$ in the uniform variant and $`\mathrm{mean}_vM_v^2\le 4(1+L^2)`$ in the Gaussian one. Lemma 1(ii) gives $\deg x\le 4h+d\log_2(32M^{\prime 4}T)$. Each of the $\mu-1-j$ earlier rounds adds at most $d\log_2L'$, by Lemma 1(iii). We apply Lemma 2 only once, at the end.

*Error and cost.* Besides $\varepsilon_t$ each, the three sets miss mass $\kappa_u$, $`2\kappa_u+\kappa(H_{j+1},k_{j+1})`$ and $3\omega 2^{-K_0}$. The second is Lemma 6(d), for a pair or a sharp pair. By Lemma 8, $`\mathsf{E}_{j+1}`$ answers with probability at least $\mathsf{p}-\kappa_B$, and its expected cost is at most $1+3(1+\kappa_B)$ times the largest expected cost of $`\mathsf{E}_j`$. Induct on $j$.

*Proof of (b).* Now $`\mathsf{E}_j`$ answers with a witness in $\mathcal{X}(\alpha_j,\zeta_j,3dj)$, where $\alpha_j=\Omega^{\prime j}$ and $\zeta_j=(\mathsf{C}\Omega')^jB$, or with an integral break. The set for $c_3$ is $`G^{*}`$, with the conditions on units. On the pencil, use Lemma 10. Off it, write the answers as $(a_l,z_l)$ and output $a_1a_2a_3a_4x$. This vector is integral, and its size at $v$ is at most $`8(\Gamma+1)^4\alpha_j^3\sum_l|z_{l,v}|`$, so its norm is at most $32(\Gamma+1)^4\alpha_j^3\zeta_j$. Each earlier round multiplies that by at most $\Gamma+1$. The expected costs obey $`\mathsf{t}_{j+1}\le(4+O(2^{-\lambda}))\mathsf{t}_j+\mathrm{poly}`$.

*Proof of (c).* Part (b) allows the worst drop, $3d$, in every round. But the rounds have fresh challenges, so even the sum of their drops rarely passes $3d$. We can then cap the height at $H=3d$ throughout, and search for a whole new slack in each round.

$`\mathsf{E}_0`$ answers $(w,1)$, and the set for $c_3$ has only the conditions on units. On the pencil, $`\mathsf{E}_j`$ fails if $`h_{T_j}(s)>H`$. Otherwise it runs Lemma 9 with $J=\mathrm{den}(s)$ and $i_v=\lceil\log_2^{+}(|s_v|/2T_j)\rceil$, and answers $`(s,a^{*})`$, which has the stated bounds. If $i_v>0$, then $|s_v|/T_j>2^{i_v}$, so the place contributes more than $2i_v$ to the height, while $\log_2(6.25\cdot 4^{i_v})\le 6i_v$. Thus $`M_c\le 2^{3h_{T_j}(s)}\le 2^{9d}`$, as Lemma 9 requires. Off the pencil, four answers of $`\mathsf{E}_j`$ give $\mathrm{op}(a_1a_2a_3a_4x)\le 32(b+1)^4\Omega^{\prime 3}\cdot 2\Omega'T_j$.

It remains to bound the failures and the cost of the search. For the analysis, *flag* $s$ if $`\delta(\Pi(c_3))\ge k_{*}`$, for the pattern with this $H$, or if $w_3$ is flagged. Treat the flag as part of the answer. Let $\mathsf{O}$ be the event that $`\mathsf{E}_j`$ gets a third answer on the pencil, or for $j=0$ that the verifier accepts. Taking suprema over provers with $j$ rounds left, put

```math
\psi_j=\sup\Pr[\mathsf{O},\text{flagged}],\qquad\varphi_j(\theta)=\sup\mathbb{E}\big[2^{\theta\min(h_{T_j}(s),H)};\ \mathsf{O},\text{unflagged}\big],
```

so that $\psi_0=0$ and $\varphi_0\le 1$. On $\mathsf{O}$, Lemma 6(a) gives $`\min(h_{T_j}(s),H)\le h_{T_{j-1}}(w_3)+\mathrm{gain}_1(\Pi(c_3))`$, and $`h_{T_{j-1}}(w_3)\le H`$. For each $c_3$, the line runs $`\mathsf{E}_{j-1}`$ with fresh randomness on a prover with $j-1$ rounds left. So with $\iota=1/(1-2\kappa_u)$, Lemma 8 and Lemma 6(b) and (c) give

```math
\varphi_j\le\iota\omega Z_1(\theta,1)\varphi_{j-1},\qquad\psi_j\le\iota(\kappa_{*}+\psi_{j-1}).
```

The height passes the cap with probability at most $\psi_j+2^{-H/2}\varphi_j(1/2)\le O(j)2^{-1.4d}+2^{-1.5d+O(\sqrt{d}\log d)}=O(2^{-\lambda})$. For the search, $\mathbb{E}[M_c^{1/\ell}]\le\varphi_j(3/\log_2d)+\psi_j2^{9d/\log_2d}=O(1)^j+O(1)$, as $`9/\log_2d\le 9/8<1.4`$. ∎

## F. Fiat–Shamir

When challenges come from a hash, the extractor asks for a new one by resampling an entry of the random oracle. The prover may then walk away from that entry and build its proof on another. But it can only choose among the $Q$ entries that it has read, or name one more unseen. Lemma 12 shows that this factor of $Q+1$ is all that we lose.

### The oracle

The oracle is a table $O$ of independent entries, queried classically. The name of an entry fixes the distribution of its content, which is one challenge or a vector of independent challenges. In practice the sampler draws all its randomness from an extendable-output function, and not from a short seed. Our bounds are for the ideal table. A function with a chaining value or capacity of 256 bits gives two names the same stream with probability about $Q^2\cdot 2^{-257}$ after $Q$ calls. That stays below $Q\cdot 2^{-131.8}$ up to $Q=2^{125}$, but it outweighs the errors of Set II (section H), for which 512 bits are enough.

Names are injective encodings. Each starts with the public parameters $pp$ and a tag for its role: expanding $A$, Bulletproofs, or a merge (section G). The string $pp$ is fixed before the prover runs. It lists the protocol and its variant, $d,q,n,m$, the matrix $A$ or its seed, the sampler, $\mu$, and all bounds on depth, arity and norm. For merges it also lists the claim reduction and its number of rounds, the field and shape of claims, and the admitted types of claim. If the oracle expands $A$ from a seed, the reduction from Module-SIS programs those entries, and no Retry resamples them.

A prover $\mathsf{P}^O$ makes at most $Q$ queries. We take it to be deterministic, and average over its randomness. Extractors sample tables lazily and work on modified copies.

What we resample is a *block*. A *family of blocks* is a set of disjoint parts of the table such that each entry meets at most one of them. We use two kinds, both among the entries for Bulletproofs and merges. In the first, a block is coordinate $i$ of one entry, for a fixed $i$. In the second, it is all the entries under one prefix, taken from a prefix-free set.

Let the output of $\mathsf{P}^O$ name a block $\mathrm{ix}$, or none. Let $\mathsf{E}(O)$ be a randomized algorithm that first runs $\mathsf{P}^O$, and makes $\mathsf{t}$ expected runs over a random $O$. Fix a block $\mathsf{a}$ and the rest $`O_{-\mathsf{a}}`$ of the table. The line $`\mathsf{F}_{\mathsf{a}}`$ puts its content into $\mathsf{a}$ and runs $\mathsf{P}$. It fails if $\mathrm{ix}\ne\mathsf{a}$, and otherwise continues with $\mathsf{E}$.

**Lemma 12 (Retry in an oracle).** Let Retry on $`\mathsf{F}_{\mathrm{ix}}`$ be entered only after $\mathsf{E}(O)$ has answered. Then it aborts with probability at most $(Q+1)\kappa_G/(1-\kappa_G)$, and makes at most $(Q+1+\mathsf{t})/(1-\kappa_G)$ expected runs. The other costs of $\mathsf{E}$ are multiplied by $1/(1-\kappa_G)$, and the last bound of Lemma 8 holds with $(Q+1)\Phi$. If blocks hold single challenges, the content of $\mathrm{ix}$ in $O$ is atypical with probability at most $(Q+1)\varepsilon_t$.

*Proof.* Call $\mathsf{a}$ *possible* if some content of $\mathsf{a}$ gives $\mathrm{ix}=\mathsf{a}$. This depends only on $`O_{-\mathsf{a}}`$. If $\mathsf{P}^O$ does not read $\mathsf{a}$, its run is the same for all contents, so $\mathsf{a}$ is possible only if it equals $\mathrm{ix}(O)$. Hence at most $Q+1$ blocks are possible for each $O$.

Given $`O_{-\mathsf{a}}`$, the content of $\mathsf{a}$ is fresh. So Retry on $`\mathsf{F}_{\mathsf{a}}`$ is entered with probability at most $\mathsf{p}$, and never if $\mathsf{a}$ is not possible. Apply Lemma 8, where a try costs one run, plus the rest of $\mathsf{E}$ if $\mathrm{ix}=\mathsf{a}$. Average over $`O_{-\mathsf{a}}`$ and sum over $\mathsf{a}$, using $`\sum_{\mathsf{a}}\Pr[\mathsf{a}\text{ possible}]\le Q+1`$ and $`\sum_{\mathsf{a}}1(\mathrm{ix}=\mathsf{a})\le 1`$. The last claim is the same sum, by independence. ∎

A try that lands on the wrong block costs only one run. That is why $Q+1$ is added to $\mathsf{t}$ and does not multiply it, so nested extractors pay the factor only once.

### Non-interactive Bulletproofs

The challenge of round $i$ is the entry named by $pp$, $i$, $y$, all earlier $(y_L,y_R,c)$ and the new $(y_L,y_R)$. The prover outputs $y$ and a proof that lists its challenges, and the verifier checks them against $O$.

**Theorem 4 (Bulletproofs under Fiat–Shamir).** There are extractors that first run $\mathsf{P}^O$ and then produce, for the $y$ of that run:

(a) the output of Theorem 3(a), with probability at least $\Pr[\text{accept}]-\mu(Q+1)\kappa_B$, in $(4+3\kappa_B)^{\mu}(Q+2)$ expected runs;

(b) in the setting of Theorem 3(b), its output, with probability at least $\Pr[\text{accept}]-O(\mu(Q+1)2^{-\lambda})$, in $O(4^{\mu}(Q+2))$ expected runs and $`(Q+1)\,\mathrm{poly}`$ further expected time.

*Proof.* $`\mathsf{E}_0(O)`$ runs the prover and the verifier, and answers if the proof is accepted. $`\mathsf{E}_{j+1}(O)`$ runs $`\mathsf{E}_j(O)`$ and undoes one round as in Theorem 3, with $\mathrm{ix}$ the entry of round $\mu-j$. The name of that entry determines the statement of the round and $(y_L,y_R)$. In every try that answers, the verifier accepted the try's first run. So the listed challenge is the resampled content, $`\mathsf{E}_j`$ answers for the statement folded with it, and the algebra is unchanged. Lemma 12 gives a loss of $(Q+1)\kappa_B$ per round, and $`\mathsf{t}_{j+1}+Q+1\le(4+3\kappa_B)(\mathsf{t}_j+Q+1)`$ with $`\mathsf{t}_0=1`$. It also gives the factor $Q+1$ on the search of Lemma 10. ∎

Theorem 3(c) does not carry over in this way. Its proof needs the challenges of the later rounds to be fresh in every try, and here they come from the same table.

## G. Trees of merges without norm checks

We now return to merging. Commitments fold directly, but the claims about them must first be brought to one linear shape. So a merge has two steps, and neither of them makes a new commitment, checks a norm or decomposes a witness. Whoever merges receives the inputs' witnesses in the clear.

### The merge

An *input* consists of a commitment $C_i$, a level $j_i$, and a *claim*, which is a decidable predicate on a vector $\varsigma\in R_q^m$. A *fresh* input, a leaf of the tree, has level 0 and any admitted claim. An *accumulator* $(j,C,F,y)$ has level $j\ge 1$ and the claim $F\varsigma=y$. A merge takes at most $f$ inputs of level below $D$, with witnesses $w_i$.

The string $\mathrm{in}$ holds $pp$, the role tag, and all the inputs with their types and levels, encoded so that the set of all such strings is prefix-free. In the name of an entry, it is followed by a tag for the round or for the fold.

1. *Claim reduction* is a public-coin protocol of $R_0$ rounds. Its transcript fixes a matrix $F'$, and it ends with values $y_i$ from the prover and a check. Each challenge is the entry named by $\mathrm{in}$ and the transcript so far.
2. *The fold* takes its challenges $c_i\sim\chi$ from the entry named by $\mathrm{in}$, the whole transcript with all the $y_i$, and a nonce. The output is the accumulator $(1+\max_ij_i,\sum_ic_iC_i,F',\sum_ic_iy_i)$, with witness $\sum_ic_iw_i$.

At the root, the *decider* accepts $w\in R^m$ for $(j,C,F,y)$ if $Aw=C$, $Fw=y$ and $\Vert w\Vert\le B_j$. An accumulator of level $D$ never merges again. Anyone who holds an accumulator and its witness can use up its levels, by merging it alone.

Extraction ends at a fresh input, so that input's challenge need not be wide. The *ternary variant* uses Set I for accumulators, and gives each fresh input a uniform challenge among the $2^{167.4}$ ring elements with 32 coefficients $\pm 1$ and the rest 0. It requires every slot to have norm above $(2\sqrt{32})^d$. This holds for 8 slots if $q>2^{28}$, and for 16 slots if $q>2^{56}$.

### Claim reduction

We ask two things of the reduction. It is *complete* if an honest prover with valid witnesses passes, with $y_i=F'w_i$. It is *$`\varepsilon_r`$-sound round by round* if, for every $\varsigma=(\varsigma_i)$ that violates some claim, there is a set of *doomed* transcripts such that

- the empty transcript is doomed;
- from a doomed transcript and any message of the prover, the next challenge leaves the set with probability at most $\varepsilon_r$;
- after a doomed transcript of $R_0$ rounds, the check rejects if $y_i=F'\varsigma_i$ for all $i$.

This is the round-by-round soundness of [Canetti et al.](https://eprint.iacr.org/2018/1004), taken for each fixed tuple of vectors in place of each false statement.

Two sumchecks, batched over all the inputs, give such a reduction for constraint systems on the coefficients of the witnesses. The first treats the constraints, in the manner of [Setty](https://eprint.iacr.org/2019/550)'s Spartan, and the second brings every claim to one point. Keeping the linear claims that a sumcheck leaves as the accumulator, and batching them with fresh claims under random weights, comes from the HyperNova of [Kothapalli and Setty](https://eprint.iacr.org/2023/573). LatticeFold does the same over lattices.

Let $m=2^{m'}$ and $d=2^{d'}$, and let $`E\supseteq\mathbb{F}_q`$ be a finite field. For $r\in E^{\nu}$ and $`a\in\{0,1\}^{\nu}`$ put $\mathrm{eq}(r,a)=\prod_i(r_ia_i+(1-r_i)(1-a_i))$, and write $\tilde{g}(r)=\sum_a\mathrm{eq}(r,a)g(a)$ for the multilinear extension of a table $g$. Read $\varsigma\in R_q^m$ as the table of its coefficients $`\varsigma(j,u)\in\mathbb{F}_q`$, with $`j\in\{0,1\}^{m'}`$ and $`u\in\{0,1\}^{d'}`$. For $r\in E^{m'}$ put $`\mathrm{ev}_r(\varsigma)=\sum_j\mathrm{eq}(r,j)\varsigma[j]\in E[X]/(X^d+1)`$. In a basis of $E$ this is a matrix with $`[E:\mathbb{F}_q]`$ rows and entries in $`\mathbb{F}_q`$, so it is $R_q$-linear. If $`y=\mathrm{ev}_r(\varsigma)`$ has coefficients $y(u)\in E$, then $\tilde{\varsigma}(r,r')=\tilde{y}(r')$.

There are two kinds of claim. An accumulator claims $`\mathrm{ev}_{r_i}(\varsigma_i)=y_i^{\mathrm{old}}`$. A fresh input has affine maps $`z_{i,k}=M_{i,k}\varsigma_i+b_{i,k}`$ over $`\mathbb{F}_q`$, for $k\le\mathsf{k}$, from the coefficients to tables on $`\{0,1\}^{\ell}`$, and a polynomial $P_i$ of total degree at most $\mathsf{g}$. It claims that $`P_i(z_{i,1}(a),\ldots,z_{i,\mathsf{k}}(a))=0`$ for every row $a$. With $P=Z_1Z_2-Z_3$ this is R1CS, and a row with $z_1=z_2=z_3$ equal to one coefficient says that it is a bit. A shorter system is padded by repeating a row. Every challenge is uniform, with independent coordinates in $E$. The verifier keeps a running value $\sigma$, rejects a polynomial above its degree bound, and makes all its checks at the end. The letters $\sigma$, $\eta$, $G$, $\lambda_i$ and $\gamma_i$ are local to this reduction and Lemma 13.

1. The first challenge is $\vartheta\in E^{\ell}$ and a weight $\lambda_i\in E$ for each fresh input. Put $`G=\mathrm{eq}(\vartheta,\cdot)\sum_i\lambda_iP_i(\tilde{z}_{i,1},\ldots,\tilde{z}_{i,\mathsf{k}})`$ and $\sigma=0$.
2. A sumcheck of $\ell$ rounds shows that $G$ sums to $\sigma$. In each round the prover sends a polynomial $\mathsf{h}$ of degree at most $\mathsf{g}+1$, the check is $\mathsf{h}(0)+\mathsf{h}(1)=\sigma$, and the challenge $x$ sets $\sigma=\mathsf{h}(x)$. The challenges form a point $\varrho\in E^{\ell}$.
3. The prover sends $`v_{i,k}=\tilde{z}_{i,k}(\varrho)`$, and the check is $`\mathrm{eq}(\vartheta,\varrho)\sum_i\lambda_iP_i(v_{i,1},\ldots,v_{i,\mathsf{k}})=\sigma`$. The challenge is $\eta\in E^{d'}$, with weights $`\gamma_{i,k}`$ for the fresh inputs and $\gamma_i$ for the accumulators. Put $`\Lambda_i(j,u)=\sum_k\gamma_{i,k}\sum_a\mathrm{eq}(\varrho,a)M_{i,k}(a;j,u)`$ for a fresh input and $`\Lambda_i(j,u)=\gamma_i\,\mathrm{eq}(r_i,j)\,\mathrm{eq}(\eta,u)`$ for an accumulator, and set

```math
\sigma=\sum_{i\text{ fresh}}\sum_k\gamma_{i,k}\big(v_{i,k}-\tilde{b}_{i,k}(\varrho)\big)+\sum_{i\text{ not fresh}}\gamma_i\,\tilde{y}_i^{\mathrm{old}}(\eta).
```

4. A sumcheck of $m'+d'$ rounds and degree 2 shows that $`\sum_i\tilde{\Lambda}_i\tilde{\varsigma}_i`$ sums to $\sigma$. It ends at a point $(r,r')$, and $`F'=\mathrm{ev}_r`$.
5. The prover sends the $y_i$, and the last check is $`\sum_i\tilde{\Lambda}_i(r,r')\,\tilde{y}_i(r')=\sigma`$.

**Lemma 13 (batched sumcheck).** This reduction has $R_0=\ell+m'+d'+2$ rounds. It is complete, and $\varepsilon_r$-sound round by round with $\varepsilon_r=(1+\max(\ell,\mathsf{g},d'))/|E|$.

*Proof.* Fix $\varsigma$. After each challenge let $`\sigma^{*}`$ be the *true value*: the sum of the polynomial of the current sumcheck over the variables that are still free, with the others set to their challenges. It depends only on $\varsigma$ and the challenges. For valid witnesses $G$ vanishes on the cube, the honest messages pass every check and keep $`\sigma=\sigma^{*}`$, and the last check holds by $\tilde{\varsigma}_i(r,r')=\tilde{y}_i(r')$.

Now let $\varsigma$ violate a claim. Call a nonempty transcript doomed if (a) a check on its messages fails, or (b) $`\sigma\ne\sigma^{*}`$, or (c) it ends before the challenge of item 3 and the claim of some accumulator is false. A transcript that is doomed by (a) stays so, and one that is doomed by (c) stays so up to item 3.

*Item 1.* Unless (c) holds, a fresh claim is false. Then $`\sigma^{*}=\sum_i\lambda_i\sum_a\mathrm{eq}(\vartheta,a)P_i(z_i(a))`$ is a nonzero polynomial in $(\vartheta,\lambda)$ of total degree at most $\ell+1$. So (b) holds except with probability $(\ell+1)/|E|$.

*A round of a sumcheck.* Let (b) hold, and let the message $\mathsf{h}$ pass its check. The true polynomial $`\mathsf{h}^{*}`$ of the round has $`\mathsf{h}^{*}(0)+\mathsf{h}^{*}(1)=\sigma^{*}`$, so $`\mathsf{h}\ne\mathsf{h}^{*}`$. The two agree at no more than $\mathsf{g}+1$ points, or 2 in item 4.

*Item 3.* Let the check pass. If (b) held, then some $`v_{i,k}\ne\tilde{z}_{i,k}(\varrho)`$, since the true values give $`\sigma^{*}=G(\varrho)`$. If (c) held, then some table $`e_i=y_i^{\mathrm{old}}-\mathrm{ev}_{r_i}(\varsigma_i)`$ is nonzero. After the challenge,

```math
\sigma-\sigma^{*}=\sum_{i\text{ fresh}}\sum_k\gamma_{i,k}\big(v_{i,k}-\tilde{z}_{i,k}(\varrho)\big)+\sum_{i\text{ not fresh}}\gamma_i\,\tilde{e}_i(\eta).
```

This is a nonzero polynomial in $(\gamma,\eta)$ of total degree at most $d'+1$, whose coefficients are fixed before the challenge.

*Item 5.* If $y_i=F'\varsigma_i$ for all $i$, the left side of the last check is $`\sigma^{*}`$. So a transcript that is doomed by (a) or (b) is rejected. ∎

Besides the $y_i$, a merge sends at most $\ell(\mathsf{g}+2)+f\mathsf{k}+3(m'+d')$ elements of $E$. The verifier computes the $`\tilde{\Lambda}_i(r,r')`$ itself, with a number of operations in $E$ that is linear in $2^{\ell}$, $md$ and the number of nonzero entries of the matrices.

### Completeness

The nonce lets an honest prover try again when a fold comes out too long. So the bounds $B_j$ can sit just above the average.

**Lemma 14 (completeness).** Let the claim reduction be complete, let fresh witnesses have norm at most $B_0$, and put $`B_j^2=1.1f\tau^2B_{j-1}^2`$, except that $B_1^2=35.2fB_0^2$ in the ternary variant. For all valid inputs, each nonce gives a valid output with probability at least $1/11$.

*Proof.* The $c_i$ are independent and symmetric, so $\mathbb{E}\Vert\sum c_iw_i\Vert^2=\sum\mathbb{E}\Vert c_iw_i\Vert^2$. By Lemma 4, a term is at most $\tau^2\Vert w_i\Vert^2$. For a ternary challenge it equals $32\Vert w_i\Vert^2$, because the signs are independent and $\Vert X^kw\Vert=\Vert w\Vert$. Apply Markov's inequality. ∎

### Extracting a tree

In the *tree game*, $\mathsf{P}^O$ outputs a tree of merge proofs with their challenges, and a witness for the root. A directed acyclic graph is first unrolled into a tree. The verifier checks every proof against $O$, checks that every accumulator input equals the output of its child and that every other input is fresh, and runs the decider. Levels fall strictly along paths, so inputs have depth at most $D$, and those at depth $D$ are fresh.

We name nodes and inputs by their paths from the root: input $i$ of node $\pi$ is $\pi i$, at depth $|\pi|+1$. There are at most $\mathsf{N}=f+\ldots+f^D$ names of inputs and $`\mathsf{N}_0=1+\ldots+f^{D-1}`$ names of nodes. Put $B=B_D$, $T_j=2B\rho^{-j}$, $H_0=\lceil d/(8\mathrm{e}\ln 2)\rceil$ and $`H_j=H_{j-1}+k_j`$, and let $\kappa'$ be the largest error of section C over the depths $j\le D$.

**Theorem 5 (trees).** Let the claim reduction be $\varepsilon_r$-sound round by round. There is an extractor that first runs $\mathsf{P}^O$, and makes at most $3\mathsf{N}(3+2\kappa')^D(Q+2)$ expected runs. With probability at least

```math
\Pr[\text{accept}]-\mathsf{N}(Q+1)\kappa'-\mathsf{N}_0(Q+R_0)\varepsilon_r
```

it outputs openings for all the inputs of that first tree, or a $\beta$-solution. The opening of an input at depth $j$ is a vector $`s\in R_{(q)}^m`$ such that $As=C$, the input's claim holds for $s\bmod q$, and $`h_{T_j}(s)\le H_j`$. The bound is

```math
\beta=\max\Big(5.2\Gamma B,\ \max_{1\le j<D}5.2LT_jg(3H_j),\ \max_{1\le j\le D}2T_jg(2H_j)\Big).
```

In the ternary variant, a fresh input at depth $j$ is not held to the height $H_j$. Its opening has the form $(w-w')/(c-c')$, with ternary $c\ne c'$ and with $w,w'$ of height at most $`H_{j-1}`$ at scale $`T_{j-1}`$ (integral and of norm at most $B$ if $j=1$). The second term of $\beta$ runs over $`j<D-1`$ and the third over $`j<D`$, and there is a fourth term, $`\max_{1\le j<D}8\sqrt{32}\,T_jg(4H_j)`$. Two different openings of that form, at one depth and for one commitment, give a $\beta$-solution.

*Proof.* We apply Theorem 1 down every path. The new difficulty is that claim reduction is sound for vectors fixed before its challenges, while the extractor finds its vectors afterward. So if they violate a claim, it extracts that merge a second time, with all its challenges resampled. Different vectors break binding. And if the same vectors tend to come back, then they were in effect fixed in advance, and soundness applies.

*One path.* $\mathsf{E}^{\emptyset}(O)$ runs the prover and the verifier, and on acceptance answers with the root witness, which is in $\mathcal{H}(T_0,H_0)$. $\mathsf{E}^{\pi i}(O)$ first runs $\mathsf{E}^{\pi}(O)$. It fails if that fails, or if node $\pi$ or its input $i$ is absent from the tree of this first run, and it passes on any break. Otherwise it fails if $c_i$ is atypical, and does the step of section C, with $\mathsf{E}=\mathsf{E}^{\pi}$ and with $\mathrm{ix}$ coordinate $i$ of the fold entry of node $\pi$. It answers with the step's break, or with $s_i$ if that satisfies the claim of input $i$.

By induction, when $\mathsf{E}^{\pi}$ answers with a vector for a node $\pi$ at depth $j$, that vector is a witness in $\mathcal{H}(T_j,H_j)$ for the node's output in the first run. Indeed, the verifier checked that this output equals the parent's input, the extractor tested the claim, and height does not depend on the statement.

The name of the block fixes $F'$ and all the $(C_l,y_l)$, and the other coordinates lie outside the block. So each try that answers gives an answer of the fold game at the resampled challenge, however the rest of the tree changes. By Lemma 12 the step fails with probability at most $(Q+1)\kappa'$, and the runs at depth $j$ obey $`\mathsf{t}_j+Q+1\le(3+2\kappa')(\mathsf{t}_{j-1}+Q+1)`$. The step's breaks give the first two terms of $\beta$.

*All paths.* The extractor walks the tree of its first run from the root. At a node $\pi$ with a witness, it does the steps for all the inputs from that witness. It stops at a break or a failed step. Along each path this is a run of $\mathsf{E}^{\pi i}(O)$, possibly stopped early. So the failed steps have total probability at most $\mathsf{N}(Q+1)\kappa'$, and the runs total at most $`\mathsf{N}\mathsf{t}_D`$.

*False claims.* Let $\tilde{\mathsf{E}}^{\pi}(O)$ run $\mathsf{E}^{\pi}(O)$ and all the steps at $\pi$, and answer $s=(s_i)$ if every step gives a vector and some claim is false. When this happens, the extractor runs one last Retry, with $\mathsf{E}=\tilde{\mathsf{E}}^{\pi}$, all contents allowed and $\kappa_G=0$. Its block is all the entries under the prefix $\mathrm{in}$ of node $\pi$. Summed over $\pi$, this costs at most $`\mathsf{N}_0(Q+1)+\mathsf{N}\mathsf{t}_D`$ runs. It returns an $s'$ for the same inputs, and if $s'\ne s$, binding gives the third term of $\beta$.

It remains to bound the probability that $s'=s$. Fix a block $\mathsf{a}$ and $`O_{-\mathsf{a}}`$. Let $\mathsf{m}$ be the distribution of the answer of $`\mathsf{F}_{\mathsf{a}}`$, given that it answers, and let $`s^{*}`$ be its likeliest value. Then $`\Pr[s'=s]\le\mathsf{p}\sum_s\mathsf{m}(s)^2\le\mathsf{p}\,\mathsf{m}(s^{*})`$, which is the probability that $\mathrm{ix}=\mathsf{a}$ and $\tilde{\mathsf{E}}^{\pi}(O)$ answers $`s^{*}`$.

On that event $`\varsigma=s^{*}\bmod q`$ violates a claim, and yet the check accepted $y_i=F'\varsigma_i$. So some challenge of node $\pi$ left the doomed set of $\varsigma$, a set that depends only on $`O_{-\mathsf{a}}`$. Run $\mathsf{P}^O$, and then read the $R_0$ entries of the claim reduction at $\pi$. Each newly read entry of $\mathsf{a}$ is fresh, and its name fixes the transcript and the message, so it leaves the set with probability at most $\varepsilon_r$. Summing the expected reads over $\mathsf{a}$ gives $(Q+R_0)\varepsilon_r$ for each $\pi$.

*The ternary variant.* Distinct ternary challenges have $`0<N(c-c')\le(2\sqrt{32})^d<N\mathfrak{q}`$, so their difference is a unit mod $q$. For a fresh input, do only item 1 of the step, with $`G=\{c'\ne c_i\}`$ and $\kappa_G=2^{-167}$. Keep both answers beside $s_i$, but let $\mathsf{m}$ still be the distribution of $s$ alone. Inputs at depth $D$ are fresh, which shortens the two ranges of $j$.

If a fresh input has $s_i=(w_1-w_2)/(c_1-c_2)$ and a different $`s'_i=(w_3-w_4)/(c_3-c_4)`$, then $(c_3-c_4)(w_1-w_2)-(c_1-c_2)(w_3-w_4)$ is a break with $\sum\Vert\gamma_l\Vert\le 8\sqrt{32}$. Lemmas 1(ii) and 2 give the fourth term. At the root this break is integral, of norm at most $`256B<5.2\Gamma B`$. ∎

### What the theorem covers

The extracted vectors are fractions, but a claim can make them exact. If a fresh claim forces every coefficient of $\varsigma$ into $`\{0,1\}`$, then $s\bmod q$ is an ordinary short opening of $C$ that satisfies the claim. A coefficient that the claim leaves free can be any element of $`\mathbb{F}_q`$.

The count $\mathsf{N}$ is of possible names, so it is about $f^D$ even when the tree is a chain. The bound on runs is therefore polynomial only for $D\log_2f=O(\log\lambda)$. If unrolling a graph gives one node two names, the theorem does not say that they get the same vector. And the proof needs a verifier outside any circuit, which reads every merge and hashes its inputs without first compressing them.

## H. Sizes and errors

We take $d=256$, Set I, and a witness of $2^{23}$ bits, which is 1 MB and has $B_0=2^{11.5}$. By the [core-SVP estimate](../../conventions.md#lattices), a commitment for which $\mathrm{MSIS}(\beta)$ is hard takes $nd\log_2q=60.8(\log_2\beta)^2$ bits. The constant 60.8 is for BKZ block size 638, that of ML-DSA-65's SIS instance. A [script](../../code/recursion/lattice-fold-height-extraction/sizes.py) computes the sizes and errors below.

We do not raise the block size to pay for the extractor's running time. Each run repeats the prover's $Q$ queries, so the bound on that time grows as $Q^2$. For binary trees of depth 2, 6 and 11, Theorem 5 allows $2^{7.3}$, $2^{18.1}$ and $2^{31.0}$ times $Q+2$ runs, and their queries reach the $2^{186}$ of block size 638 at about $Q=2^{89}$, $2^{84}$ and $2^{78}$. Bulletproofs with $\mu=10$ reach it at $2^{83}$. The errors below allow a far larger $Q$, and Set II lowers them but not this cost. To cover the $Q=2^{124.8}$ at which the error at depth 6 reaches 1 would take block size 917, and commitments 31% longer.

### Trees

Each cell gives the size of a commitment, with $\log_2\beta$ in parentheses. The first four trees are binary, and the last three each have 4,096 leaves.

| Arity $f$, depth $D$ | Heights, ternary variant | Heights, all Gaussian | Two runs | Projections (sketch) |
| --- | --- | --- | --- | --- |
| 2, 2 | 12 kB (39.1) | 17 kB (47.2) | 11 kB (37.5) | 4 kB (23.6) |
| 2, 3 | 19 kB (50.3) | 23 kB (54.7) | 39 kB (71.6) | 5 kB (26.5) |
| 2, 6 | 40 kB (72.7) | 45 kB (77.1) | 2.3 MB (553) | 9 kB (35.2) |
| 2, 11 | 99 kB (114.4) | 101 kB (115.1) | 2.4 GB (17,643) | 19 kB (49.6) |
| 16, 3 | 23 kB (54.8) | 27 kB (59.2) | 44 kB (76.1) | 7 kB (31.0) |
| 64, 2 | 15 kB (44.1) | 21 kB (52.2) | 14 kB (42.5) | 6 kB (28.6) |
| 4,096, 1 | not needed | not needed | 5 kB (26.2) | not needed |

With all challenges Gaussian, almost all the growth with depth is that of the honest witness. A level of extraction adds $3k_j/d$ bits to $\log_2\beta$ through the height, but it takes off $\log_2\rho=2.4$ bits through the scale, and the two nearly cancel. We compute $\beta\le 2^{21.4}B$ for every $D\le 11$. The ternary variant starts from a smaller $B$, and reaches $\beta=2^{25.1}B$ at $D=11$.

The table leaves out the root witness, which the decider reads. Coded as a point of the ball of radius $B$, it takes 13, 21 and 45 MB in the ternary variant at binary depths 2, 3 and 6. Up to depth 5 that is more than all the fresh witnesses of the tree together.

The extracted openings do get looser with depth. Going up a level multiplies the honest bound by $\tau\sqrt{1.1f}$, and coming down divides the scale only by $\rho$. So each level loses $\log_2(\tau/\rho)=4.5$ bits, besides the factor for the arity and $k_j/d\le 0.9$ bits of height.

The column for two runs is tuned to the same error. At every level it uses ternary challenges of weight 25 with $\mathrm{op}\le 9.9$. In sampling, one in 16 meets that bound, which leaves $2^{135.6}$ challenges. This set is invariant under negation and under the Galois group, so $`\mathbb{E}|c_v|^2=25`$ at every place, and honest norms grow by $\sqrt{27.5f}$ per level as in Lemma 14. Extraction starts from bounds $(\alpha,\zeta)=(1,B)$ on the slack and the numerator, maps them to $(19.8\alpha^2,2\alpha\zeta)$ at each level, and ends with $\beta=2\alpha\zeta$. This wins at depth 2, and if the shape is free, a single wide fold is shorter still.

### Other ways around the squaring

The arguments for the first three alternatives are sketches, and the same script computes their sizes.

**Repetition.** With a suitable small set of challenges, the slack is a known constant. [Bootle, Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2020/737), [Cini, Malavolta, Nguyen and Wee](https://eprint.iacr.org/2024/281), and [Fenzi, Knabenhans, Nguyen and Pham](https://eprint.iacr.org/2024/1964) use small challenge sets in related ways. For our trees, cut each witness into 15 columns with a commitment each, and fold by a matrix of monomials $\pm X^i$, with error $15f\cdot 2^{-135}$. Since $2/(c-c')$ is integral with $\mathrm{op}\le 163$, the slack is $2^D$, and $\log_2\beta$ grows by 10.9 bits per binary level. The 15 commitments take about 130, 230 and 690 kB at depths 2, 3 and 6, and 2.0 MB at depth 11. That is shorter than two runs from depth 5, and 11 to 20 times as long as our ternary variant.

**A tree fixed in advance.** Suppose that the verifier draws the challenges itself, after the tree and all the fresh commitments are fixed. Then an extractor can change one challenge and keep all the others, even the later ones. [Bünz and Fisch](https://eprint.iacr.org/2022/458), and [Wang and Fu](https://eprint.iacr.org/2026/1962), give related arguments. Every extracted vector is now a difference of two root witnesses, divided by $c-c'$ and by the challenges above it, or else a relation of degree 2 in the challenges gives a $16\cdot 9.9^2B$-solution. With the challenges of weight 25 and worst-case honest growth, binary trees of depth 2, 3 and 6 have $\log_2\beta=30.7$, 35.0 and 48.0, or about 7, 9 and 17 kB. So heights matter only when later challenges or inputs can depend on earlier challenges.

**Projections.** A random projection certifies a norm approximately, as in the arguments of [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) and the folding scheme of [Osadnik](https://eprint.iacr.org/2026/1809). In our terms a bound on the norm is one more claim. Let $\Pi$ have 256 rows with independent entries $-1,0,1$ of probabilities $1/4,1/2,1/4$. Lemmas 4.1 and 4.2 of [Beullens and Seiler](https://eprint.iacr.org/2022/1341), after [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397), give two bounds of about $2^{-128}$, and they rest on a heuristic estimate of the tails. One is on $`\Vert\Pi w\Vert>\sqrt{337}\,\Vert w\Vert`$. The other is on $`\Vert\Pi\varsigma\bmod q\Vert<\sqrt{30}\,b`$, for a vector whose centered lift has norm at least $b$, with $b\le q/125$. Soundness rests on the second. With 25 in place of 30 it is proved in Lean, at $2^{-136.6}$ and for $b\le q/4$, in [note 000001](../../../000001-threshold-ml-dsa/proofs/moulin-unaided-engine.md#3-tools), and for general parameters in [note 000005](../../../000005-pq-voprf/writeup/app/construction.tex). That change leaves the sizes below as they are. The first bound concerns only honest provers, and Chernoff's bound proves it at $2^{-122}$.

Let an accumulator of level $j$ also claim that the centered lift of $\varsigma$ has norm below $`b_j=\sqrt{337/30}\,B_j`$. In Lemma 13, draw $\Pi$ with the first challenge. In item 3 the prover also sends $p_i=\Pi\varsigma_i$ for each accumulator, the verifier checks $`\Vert p_i\Vert<\sqrt{337}\,B_j`$, and the 256 equations join the second sumcheck under weights of their own. Then $\varepsilon_r$ is about $2^{-128}$ for each merge, so a binary tree of depth 6 has an error of about $2^{-122}Q$, against $2^{-124.8}Q$ for heights. The extractor does only item 1 of the step, at every level, and replaces a vector that meets its claims by its centered lift, which is integral and, for an accumulator, short. So it can use the challenges of weight 25 throughout. Their differences are units mod $q$ if every slot has norm above $10^d$, which holds for 8 slots if $q>2^{26.6}$ and for 4 slots if $q>2^{13.3}$. Two different vectors for one input give a break as in the ternary variant, integral and of norm at most $8\cdot 9.9$ times the longest answer. That answer is the root witness, since $`b_{j-1}<B_j`$, so $\beta=79.2B$. For $f\ge 2$, any $q>\beta$ also meets $`b_{D-1}\le q/125`$. This is the table's last column. The price is 256 more integers for each accumulator, and a matrix with $256md=2^{31}$ entries that the prover applies to each one and the verifier evaluates at $(r,r')$ in every merge.

**Range checks.** Decomposing the witness and checking its digits, as in the LatticeFold of [Boneh and Chen](https://eprint.iacr.org/2024/257), stops even the honest growth. Our [fold that range-checks only the accumulator](accumulator-only-ranging.md) binds at a norm below $2^{28}$, for another ring and another shape of witness. Its extraction is proved for one interactive step, and assumed for trees.

### Errors

One merge of 16 inputs has error $16\kappa'=2^{-127.8}$. Binary trees of depth 2, 3 and 6 have $\mathsf{N}=6$, 14 and 126, so their folds contribute $2^{-129.2}$, $2^{-128.0}$ and $2^{-124.8}$, each times $Q+1$. These are the knowledge errors of a rewinding extractor, and not round-by-round errors.

Wider challenges leave more room for the factor $Q+1$. **Set II** takes $\sigma=17.5$, $p=2^{-7}$, $`k_{*}=657`$, $L=1.95\tau$, $\Gamma=14\tau$ and $k_j=395,405,414,423,431,438$. We [compute](../../code/recursion/lattice-fold-height-extraction/constants.py) $\kappa(H_j,k_j)\le 2^{-261}$ and $\varepsilon_t\le 2^{-266}$, and the modulus must make $\kappa_u$ as small. With all challenges Gaussian, binary trees of depth 2, 3 and 6 then have commitments of 20, 27 and 58 kB, against 17, 23 and 45 kB in Set I.

### One tree in full

Take the ternary variant with $f=16$ and $D=3$. It has $m=2^{15}$, rank $n=13$, and $q\approx 2^{54.85}$ with 8 slots. This is the largest rank for which the formula's modulus stays above $\beta$, and a commitment takes 22,880 bytes. Let the fresh claims be R1CS with $2^{24}$ rows, half of which say that the coefficients are bits, and let $|E|=q^3$. Then Lemma 13 has $R_0=49$ and $\varepsilon_r=2^{-159.9}$. The error is $2^{-119.7}(Q+1)+2^{-151.8}(Q+49)$, and the extractor makes $2^{18.4}(Q+2)$ runs.

Folding the witnesses is cheap. It is done over the integers, so the modulus and the rank do not enter. At the root it [takes](../../code/recursion/lattice-fold-height-extraction/bare_fold_times.out) about 0.15 s with a double-precision transform, or 0.03 s for a binary tree of the same depth. That is for one nonce, and Lemma 14 bounds the expected number of nonces by 11. These times leave out the claim reduction, which works in a field of 165 bits. Its first sumcheck runs over $2^{24}$ rows for each fresh input, and its second over $2^{23}$ coefficients for every input.

The verifier reads 4,368 commitments, about 100 MB, and 23 MB of values $y_i$, which have three ring elements each. The sumchecks add 4.4 kB to each of the 273 merges, and the root witness, coded as a point of the ball of radius $B=2^{34}$, adds 26 MB. In each of the 256 merges of fresh inputs, the verifier also evaluates the matrices of the claims at a point, which for general matrices takes over $2^{24}$ operations in $E$. In a circuit, the 22,880 bytes of one commitment would take 358 hash calls, at 64 bytes per call.

### Bulletproofs

We set $B$ for a completeness error of $2^{-128}$ in the Gaussian variant, and code the last message as a point of the ball of radius $B$. The uniform variant takes $b=2^{18.54}$ and $`B=2^8\sqrt{m_0}\,(b+1)^{\mu}`$, and its drops $k_j$ run from 188 to 232. Both have $\kappa_B\le 2^{-131.8}$ when $`\sum_{\mathfrak{q}}1/N\mathfrak{q}\le 2^{-138}`$.

| Rounds $\mu$ | 5 | 8 | 10 |
| --- | --- | --- | --- |
| $\log_2\beta$, uniform variant | 275 | 391 | 468 |
| $\log_2\beta$, Gaussian variant | 138.3 | 186.4 | 218.2 |
| Proof, Gaussian variant | 3.1 MB | 4.5 MB | 7.3 MB |

A round adds about 16 bits to $\log_2\beta$ with Gaussian challenges, against 38.6 with uniform ones. Even so, all three proofs are longer than the 1 MB witness, and the verifier takes time linear in $nm$.

## I. Earlier analyses of lattice Bulletproofs

**A fixed slack.** [Bootle, Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2020/737), [Albrecht and Lai](https://eprint.iacr.org/2021/202), and [Attema, Cramer and Kohl](https://eprint.iacr.org/2021/307) already reach $\log_2q=O(\mu\log\lambda)$, with a slack that is fixed in advance. They use small challenge sets, and repeat. With $2d+1$ challenges, Attema, Cramer and Kohl get an error of about $\mu/d$ per repetition. At $\mu=10$ and $d=256$, that makes 28 repetitions for an error of $2^{-128}$.

Albrecht and Lai show that this approach has limits. For slack 2, the differences of challenges must divide 2. By their Theorem 3, no construction gives such sets with more than $2d+1$ elements for all powers of two $d$, though a particular $d$ may allow it. Their Theorem 6, with the remarks after it, treats three-move protocols with a fixed slack $a$ and an *algebraic* extractor, roughly one that outputs a linear combination of the answers. With a single challenge, the knowledge error cannot fall below about $1/N\mathfrak{p}$, for any prime ideal $\mathfrak{p}$ that does not contain $a$.

Our results are consistent with both, because we extract less: neither an opening with a fixed slack nor an exact short preimage of $y$. Our slack is an element of $\mathrm{den}(s)$, which the prover influences. Indeed, Proposition 7 uses their strategy of answering on one coset, and shows that at error $\kappa$, a denominator of norm about $1/\kappa$ cannot be excluded, even for one fold.

**Integer challenges.** [Bünz and Fisch](https://eprint.iacr.org/2022/458) let the slack depend on the prover, and prove one repetition sound for integer challenges in $[0,2^{\lambda})$. Each round then adds $O(\lambda)$ bits to $\beta$. Theorem 3 adds $O(\log\lambda)$ bits, but it needs the ring, which spreads a challenge over $d$ small coefficients.

**Ring challenges.** [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) analyze the uniform variant with $m_0=1$, as an application of their adaptive special soundness. Their Theorem 10.6 extracts a relaxed opening whose numerator and slack are coprime, or a solution. Over $\mathbb{Z}$, and over imaginary quadratic rings of class number 1, that is the whole statement. Over cyclotomic rings it assumes an oracle that puts fractions in lowest terms, lengthening the numerator by a factor of at most $\gamma$. The extractor may also fail, by outputting a denominator that has small algebraic norm but large embeddings, and they argue heuristically that this is rare. And to make the error negligible, their Corollary 11.9 must allow denominators of doubly exponential norm, although they expect a singly exponential norm to suffice.

Theorem 3(c) gets there for our rings, by a different route. It covers the same protocol with a denominator of norm at most $2^{3d}$, and it needs no oracle and has no failure output. For witnesses with coordinates of $\mathrm{op}\le\alpha$, the bounds compare as follows.

| Largest embedding of | Their Theorem 10.6 | Our Theorem 3(c) |
| --- | --- | --- |
| the slack | $8(b+1)^3$ | $`\Omega'<2^{11}d^2`$ |
| an entry of the numerator | $m^9\alpha(b+1)^{10\mu}\gamma^{\mu}$ | $2\Omega'\alpha(2(b+1)^2/\rho)^{\mu}$ |

Both bounds on the slack are independent of the number of rounds, and both are for the interactive protocol. Under Fiat–Shamir, which is outside the scope of their paper, our bound is the $\Omega^{\prime\mu}$ of Theorem 4(b).

In other ways their setting is the wider one. We need a power-of-two cyclotomic ring with $d\ge\lambda$, and a modulus for which $\kappa_u$ is negligible. We need $b$ as large as Lemma 5 asks, which is far more than it takes to have $2^{\lambda}$ challenges. Our fraction can be reduced mod $q$, but its numerator and slack need not be coprime. We prove knowledge soundness with our own extractor, and say nothing about theirs or about adaptive special soundness.
