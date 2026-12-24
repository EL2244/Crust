# A short proof of mutual correlated agreement up to the Johnson bound

[Tachyon](../../01-tachyon.md) keeps its polynomial openings short with an inner-product argument over elliptic curves. Our [hash-based proofs](../../06-short-proofs.md) commit to Reed–Solomon codewords under a Merkle root, and shrink them by *folding*: the verifier draws a challenge $z$, and two words $f$ and $g$ are replaced by the one word $f+zg$.

To prove this sound, we need to know that a fold hides nothing. If $f+zg$ matches a codeword on many positions, then $f$ and $g$ should each match a codeword on those same positions. [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) call this *mutual correlated agreement*. For how many challenges can it fail?

It can fail for some. Take two codewords and spoil the same position in both, adding $a$ to make $f$ and $b$ to make $g$. At $z=-a/b$ the errors cancel, and the fold is a codeword although neither word is. Each spoiled position can buy the prover one such challenge. We want to show that, however the words are chosen, the failures are a negligible part of a large field.

Much depends on what "many positions" means. Say that the code has length $n$ and degree at most $D$, and that "many" means at least a *threshold* $A$. Suppose that a prover cheats with words that match no codewords on $A$ common positions. Unless the challenge is one of the failures, its fold then matches any codeword on fewer than $A$. A verifier that opens a random position misses this with probability below $A/n$. So the lower the threshold that our bound allows, the fewer openings we need, and the shorter the proof.

In *unique decoding*, $A$ exceeds $(n+D)/2$, only one codeword can match, and an opening gives at most one bit of soundness. The *Johnson regime* is $A^2>nD$, where a list of codewords can match. For a code of rate 1/24 it reaches down to about a fifth of the positions, where an opening gives 2.3 bits.

[Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) proved the bound that we use, for the whole Johnson regime and in every characteristic. This page gives a short, self-contained proof of their bound, slightly loosened, which needs little beyond linear algebra and unique factorization. In this form, three integers certify each parameter set. Lean checks the certificates, and a form of the theorem that covers our folds.

Our running example is [the wallet proof from BLAKE3](blake3-leaf-proof.md), by which a wallet shows that its payment is valid. With this bound it opens 76 positions, where unique decoding would need 227 on the same codes.

## The theorem

The theorem covers any number of words, combined by powers of one challenge. The fold above is the case $\ell=1$. We write $`y_{+}=\max(y,0)`$.

**Theorem (mutual correlated agreement).** Let $F$ be any field, let $\alpha_1,\ldots,\alpha_n\in F$ be distinct evaluation points, and let $`1\le D<A\le n`$ and $\ell\ge 1$. Take words $f^{(0)},\ldots,f^{(\ell)}\in F^n$. Call $z\in F$ *bad* if there is a set of at least $A$ positions on which $`\sum_{\kappa}z^{\kappa}f^{(\kappa)}`$ agrees with a polynomial of degree at most $D$, while some $f^{(\kappa)}$ agrees with none.

*Part 1.* If integers $m,B,H\ge 0$ satisfy

```math
\sum_{j=0}^{B}(mA-Dj)_{+}(H+1-\ell j)_{+}>n\sum_{k=0}^{m-1}(m-k)(H+1-\ell k)_{+},
```

then the number of bad $z$ is at most

```math
E=(2B-1)H+\frac{n-D}{A-D}\big(\ell B+H(1+4DB)\big)+\ell(n-D-1)B.
```

*Part 2.* If $D\le n-2$ and an integer $m\ge 3$ has $A\ge(1+\frac{1}{2m})\sqrt{nD}$, then such $B$ and $H$ exist with

```math
E<\frac{8}{3}\,\ell\,\frac{n^2}{D}\Big(m+\frac{1}{2}\Big)^3.
```

*Part 3.* The same bounds hold for *interleaved* words, in which each $f^{(\kappa)}$ has several rows and all rows must agree on one set of positions. The number of rows does not matter.

The triple $(m,B,H)$ is the *certificate*. It appears only in the analysis, so it costs the protocol nothing, and we are free to search for a good one.

Other combinations follow from the bound $E$ for lines, over a field of $q$ elements. If any number of words are combined with independent uniform coefficients, the coefficients are bad with probability at most $E/(q-1)$, by a reduction of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051). If words are folded in pairs, layer after layer, with one fresh challenge for each layer, part 3 gives $E/q$ for each layer. Dao, Kominers and Thaler state these as their Corollaries 7.2 and 7.8.

Part 2 shows how the count grows as $A$ falls toward $\sqrt{nD}$, the *Johnson bound*. If $A/n$ exceeds $\sqrt{D/n}$ by a gap $\eta$, we can take $m$ proportional to $1/\eta$, and at a fixed rate the count is $O(\ell n/\eta^3)$. The earlier bound of [Ben-Sasson et al. (2025)](https://eprint.iacr.org/2025/2055) has $\eta^5$ in place of $\eta^3$.

We prove nothing for $A^2\le nD$. Dao, Kominers and Thaler do go past that point when the characteristic is large, but our wallet proof uses binary fields. A count linear in $n$ cannot go further for every code: Ben-Sasson et al. (2025) show that some Reed–Solomon codes have $\Omega(n^{1.99})$ bad challenges at or beyond the Johnson bound. Section 10.4 of Dao, Kominers and Thaler lists the obstacles beyond it in small characteristic, and leaves open whether the cube can be improved.

## The idea

Take the fold $f+zg$. Each bad challenge $z$ comes with a polynomial $P_z$ that matches the fold on at least $A$ positions.

Suppose for a moment that these polynomials all lay on one line, so that $P_z=\hat f+z\hat g$ for two fixed polynomials $\hat f$ and $\hat g$. Then we would be back in the first example. A challenge could be bad only by making the errors $f-\hat f$ and $g-\hat g$ cancel at some position, and there would be at most $n$ bad challenges. The difficulty is that, this far from the code, the $P_z$ need not line up. We show that all but a few of them fall on a few lines. There are three steps.

**All bad challenges solve one equation.** [Guruswami and Sudan](https://doi.org/10.1109/18.782097)'s list decoder finds a polynomial that has every nearby codeword as a root. If we keep the challenge as a variable $Z$, the same method gives one nonzero $Q(X,Z,Y)$ with $Q(X,z,P_z(X))=0$ for every bad $z$. The certificate says that there are more coefficients to choose than conditions to meet. Now think of polynomials in $X$ as scalars. Then $Q=0$ is an equation in two unknowns, $Z$ and $Y$, and each pair $(z,P_z)$ is a solution. We study one irreducible factor $G$ of $Q$ at a time.

**Agreement at a position is a second equation.** By implicit differentiation, $G$ tells us all the derivatives of a simple root in terms of the root itself. Taylor's formula then gives the root's value at any point.

For a small case, take $D=1$ and $G=Y^2-c(X,Z)$, in odd characteristic. A solution $(z,P)$ has $P^2=c$. Differentiating in $X$ gives $2PP'=c_X$. Since $P$ is linear, its value at $\alpha_i$ is $P+(\alpha_i-X)P'$, and so $2P\cdot P(\alpha_i)=2P^2+(\alpha_i-X)c_X$. Thus a nonzero $P$ matches the fold at position $i$ exactly when $(z,P)$ is also a zero of

```math
N_i=2Y^2+(\alpha_i-X)\,c_X-2Y(f_i+Zg_i).
```

This *test polynomial* depends on the position, but is the same for every challenge.

**Two equations have few common solutions, unless they share a factor.** This is Bézout's bound, and it sorts the positions into two kinds. Where $G$ divides $N_i$, every simple solution matches the fold. Elsewhere, only a few do.

If more than $D$ positions are of the first kind, they determine each $P_z$ by interpolation. The $P_z$ then lie on one line, which is the easy case. Otherwise each bad challenge must match on at least $A-D$ positions of the second kind. Each such position can serve only a few challenges, so there are few in all.

The small case also shows what goes wrong in characteristic 2. There $2P$ is zero, and no root is simple. The remedy is to treat $Y^2$ as the unknown and follow $P^2$ in place of $P$. This loses nothing, since two values agree exactly when their squares do.

Sections B to E make these steps exact, and Sections F to H draw the three parts of the theorem from them.

## What it gives a proof system

The wallet proof commits twice, first to its witness and then to a folded version under a second code. We call these its two *levels*. It has two [profiles](../../conventions.md#security-bounds): P1 aims at an error of $2^{-128}$ in each round, and P2 at $2^{-256}$. Challenges come from a field of $q$ elements, so a fold's challenge is bad with probability at most $E/q$. Before positions are drawn the prover does some proof of work, or *grinding*, which supplies part of the target.

| Profile, level | $q$ | $n$, $D$, $A$ | $E/q$ at most | Grinding bits | Openings | Openings with unique decoding |
|---|---|---|---|--:|--:|--:|
| P1, first | $2^{192}$ | 196608, 8191, 40156 | $2^{-140.8}$ | 18 | 48 | 117 |
| P1, second | $2^{192}$ | 114688, 511, 7721 | $2^{-150.6}$ | 19 | 28 | 110 |
| P2, first | $2^{320}$ | 417792, 16383, 82901 | $2^{-272.6}$ | 18 | 102 | 252 |
| P2, second | $2^{320}$ | 139264, 1023, 12061 | $2^{-279.7}$ | 16 | 68 | 243 |

The exponents are rounded toward zero. At P1, the 76 openings give [a proof of 89 kB](../../code/short-proofs/blake3-leaf-proof/bounds.out) for a demonstration circuit of 1,983 BLAKE3 compressions. Its weakest round has error $2^{-128.0}$. At this grinding, no better bound within the Johnson regime could save an opening on these codes. With one opening fewer, the round of positions falls [2.0 to 3.6 bits](../../code/short-proofs/johnson-correlated-agreement/tables.out) short even at the least threshold.

The price is a large field. At the table's threshold, the first code has $E$ of about $2^{51.1}$, so a fold without grinding needs a field of 180 bits to reach its target. No bound on bad challenges could bring that below 146. The lists have a cost too, since the soundness proof must follow every codeword that a commitment might match. Section I works through both.

## A. Definitions

Throughout, $F$ is a field of characteristic $p\ge 0$, which may be infinite or imperfect. The points $\alpha_1,\ldots,\alpha_n\in F$ are distinct, $`[n]=\{1,\ldots,n\}`$, and $`1\le D<A\le n`$ and $\ell\ge 1$ are integers. We write $`F[X]_{\le D}`$ for the polynomials of degree at most $D$, zero included, so the Reed–Solomon code has dimension $D+1$. Put $\lambda=(n-D)/(A-D)\ge 1$.

A word $w\in F^n$ is *a codeword on* $S\subseteq[n]$ if some $`P\in F[X]_{\le D}`$ has $P(\alpha_i)=w_i$ for all $i\in S$. A *curve* of degree $\ell$ is a tuple $f=(f^{(0)},\ldots,f^{(\ell)})$ of words in $F^n$, and a *line* is a curve with $\ell=1$. At each position a curve gives a polynomial $`f_i(Z)=\sum_{\kappa=0}^{\ell}f_i^{(\kappa)}Z^{\kappa}\in F[Z]`$, and at each challenge it gives a word $`f(z)=(f_i(z))_{i\in[n]}`$. For $z\in F$ and $P\in F[X]$, the *agreement set* is $`S(z,P)=\{i:P(\alpha_i)=f_i(z)\}`$.

**Definition (bad challenge).** A challenge $z\in F$ is *bad* for $f$ if there is $S\subseteq[n]$ with $|S|\ge A$ such that $f(z)$ is a codeword on $S$ and some $f^{(\kappa)}$ is not.

A protocol meets this definition as a game. An attacker outputs a curve $f$, receives a uniform $z$ from a fixed finite set $C\subseteq F$, and wins by giving a set $S$ that shows $z$ to be bad. It wins with probability at most the largest number of bad challenges divided by $|C|$. Its computing power plays no part, so the bound covers quantum attackers as well as classical ones. If the words lie in a subfield of the field that challenges come from, $F$ is the larger field.

**Definition (certificate).** A triple of integers $m,B,H\ge 0$ is a *certificate* for $(n,D,A,\ell)$ if $`N_{\mathrm{var}}>N_{\mathrm{eq}}`$, where

```math
N_{\mathrm{var}}=\sum_{j=0}^B(mA-Dj)_{+}(H+1-\ell j)_{+},\qquad N_{\mathrm{eq}}=n\sum_{k=0}^{m-1}(m-k)(H+1-\ell k)_{+}.
```

Its *bound* is the number $E$ of part 1, namely $E=(2B-1)H+\lambda(\ell B+H(1+4DB))+\ell(n-D-1)B$.

A certificate has $m\ge 1$, since $m=0$ gives $`N_{\mathrm{var}}=0`$. It has $B\ge 1$, since $B=0$ gives $`N_{\mathrm{var}}=mA(H+1)\le nm(H+1)\le N_{\mathrm{eq}}`$.

The first lemma lets us replace $S$ by a whole agreement set. Its second half is the form that a soundness proof uses: unless the challenge is bad, every codeword near the fold is itself a fold of codewords near the original words.

**Lemma 1 (full agreement sets).** (a) A challenge $z$ is bad if and only if some $`P\in F[X]_{\le D}`$ has $|S(z,P)|\ge A$ and some $f^{(\kappa)}$ is not a codeword on $S(z,P)$.

(b) If $z$ is not bad and $`P\in F[X]_{\le D}`$ has $|S(z,P)|\ge A$, there are unique $`\hat{f}^{(0)},\ldots,\hat{f}^{(\ell)}\in F[X]_{\le D}`$ such that $\hat{f}^{(\kappa)}$ agrees with $f^{(\kappa)}$ on $S(z,P)$. They satisfy $`P=\sum_{\kappa}z^{\kappa}\hat{f}^{(\kappa)}`$, and $S(z,P)$ is exactly the set of $i$ with $\hat{f}^{(\kappa)}(\alpha_i)=f_i^{(\kappa)}$ for all $\kappa$.

*Proof.* (a) If $S$ shows $z$ to be bad through the polynomial $P$, then $S\subseteq S(z,P)$, and a word that is not a codeword on $S$ is not one on a superset. For the converse, take $S=S(z,P)$.

(b) The $\hat{f}^{(\kappa)}$ exist by (a). Uniqueness and the formula for $P$ hold because two polynomials of degree at most $D$ that agree on $A>D$ points are equal. Where all the $\hat{f}^{(\kappa)}$ agree with their words, $P(\alpha_i)=f_i(z)$, so the common set lies in $S(z,P)$. The other inclusion is the choice of the $\hat{f}^{(\kappa)}$. ∎

**Polynomials as scalars.** Put $R=F[X]$. This is an integral domain, and $F[X,Z,Y]=R[Z,Y]$ is a unique factorization domain whose units are the nonzero elements of $F$. For $G\in R[Z,Y]$ and $w,u\in R$, we write $G(w,u)\in R$ for the result of putting $Z=w$ and $Y=u$. We say that $G$ has *bidegree at most* $(h,b)$ if $\deg_ZG\le h$ and $\deg_YG\le b$. Both degrees add when nonzero polynomials are multiplied.

We use two standard facts about a domain $R$, both seen in its field of fractions. A nonzero polynomial in $R[Z]$ of degree at most $d$ has at most $d$ roots in $R$. A homogeneous linear system over $R$ with more unknowns than equations has a nonzero solution in $R$, since we can clear denominators.

## B. Interpolation

We look for a $Q$ that vanishes to order $m$ at each point $(X,Y)=(\alpha_i,f_i(Z))$, whatever $Z$ may be. A polynomial $P$ that agrees with $f(z)$ on $A$ positions then gives $Q(z,P)$ at least $mA$ zeros, counted with multiplicity. If its degree is less than that, $Q(z,P)$ must be zero.

This explains the certificate. The *multiplicity* $m$ is the order of vanishing, $B$ is the degree allowed in $Y$, and $H$ is the degree allowed in $Z$. The sum $`N_{\mathrm{var}}`$ counts the coefficients of $Q$, and $`N_{\mathrm{eq}}`$ counts the conditions on them.

**Lemma 2 (interpolation).** Let $(m,B,H)$ be a certificate and $f$ a curve of degree $\ell$. There is a nonzero $Q\in R[Z,Y]$ of bidegree at most $(H,B)$ such that $Q(z,P)=0$ for all $z\in F$ and $`P\in F[X]_{\le D}`$ with $|S(z,P)|\ge A$.

*Proof.* Let $Q$ range over the $F$-span of the monomials $X^aY^jZ^c$ with $j\le B$, $`a+Dj<mA`$ and $\ell j+c\le H$. The span has dimension $`N_{\mathrm{var}}`$, and its elements have bidegree at most $(H,B)$.

For $i\in[n]$, substitute $X=\alpha_i+U$ and $Y=f_i(Z)+V$ with new variables $U,V$, and write the result as $`\sum_{\mu,k}q_{i,\mu,k}(Z)U^{\mu}V^k`$. We require $`q_{i,\mu,k}=0`$ for all $i$ and all $`\mu+k<m`$.

To count these conditions, observe that the coefficient of $V^k$ in $Z^c(f_i(Z)+V)^j$ is $\binom{j}{k}Z^cf_i(Z)^{j-k}$. It is zero for $k>j$, and otherwise has degree at most $c+\ell(j-k)\le H-\ell k$. If $\ell k>H$, every monomial has $`j<k`$. So $`q_{i,\mu,k}=0`$ is a system of $`(H+1-\ell k)_{+}`$ linear equations over $F$ in the coefficients of $Q$. For each $`k<m`$ there are $m-k$ values of $\mu$, so there are $`N_{\mathrm{eq}}<N_{\mathrm{var}}`$ equations in all, and a nonzero solution $Q$ exists.

Now let $|S(z,P)|\ge A$ and $i\in S(z,P)$. Put $U=X-\alpha_i$, $Z=z$ and $V=P(X)-P(\alpha_i)$. Then $\alpha_i+U=X$ and $f_i(z)+V=P(X)$, so $`Q(z,P)=\sum_{\mu+k\ge m}q_{i,\mu,k}(z)U^{\mu}V^k`$. Since $X-\alpha_i$ divides both $U$ and $V$, its $m$-th power divides $Q(z,P)$. These divisors are pairwise coprime, so their product, of degree at least $mA$, divides $Q(z,P)$. But each monomial contributes degree at most $`a+Dj<mA`$. Hence $Q(z,P)=0$. ∎

## C. Elimination

Next we need Bézout's bound, in the form that keeps the two degrees apart. This matters because $H$ will be about $m^2$ while $B$ is only about $m$, up to factors that depend on the rate and on $\ell$. The usual proof eliminates $Y$ by a resultant. Here a count of unknowns is enough to find a combination of the two polynomials from which $Y$ has vanished.

**Lemma 3 (elimination).** Let $G\in R[Z,Y]$ be prime with $\deg_YG=b\ge 1$ and $\deg_ZG\le h$. Let $N\in R[Z,Y]$ have bidegree at most $(h',b')$ and not be divisible by $G$. Then at most $d=hb'+bh'$ values $w\in R$ admit $u\in R$ with $G(w,u)=N(w,u)=0$.

*Proof.* We have $N\ne 0$, since $G$ does not divide it. If $b'=0$, then $N\in R[Z]$ has at most $h'\le bh'=d$ roots.

Let $b'\ge 1$, so that $d\ge h$ and $d\ge h'$. Consider pairs $\phi,\psi\in R[Z,Y]$ of bidegrees at most $(d-h,b'-1)$ and $(d-h',b-1)$. The number of unknown coefficients in $R$ is

```math
b'(d-h+1)+b(d-h'+1)=(b+b')(d+1)-d=(b+b'-1)(d+1)+1.
```

The polynomial $\phi G+\psi N$ has bidegree at most $(d,b+b'-1)$. Setting its coefficients of $Y^1,\ldots,Y^{b+b'-1}$ to zero takes $(b+b'-1)(d+1)$ linear equations over $R$, one fewer than there are unknowns. So some $(\phi,\psi)\ne(0,0)$ has $\phi G+\psi N=\omega\in R[Z]$ with $\deg\omega\le d$.

Suppose that $\omega=0$. Then $G$ divides $\psi N$, and hence $\psi$, as $G$ is prime. Since $`\deg_Y\psi<b`$, this forces $\psi=0$, so $\phi G=0$ and $\phi=0$, a contradiction. So $\omega\ne 0$, and every common zero $(w,u)$ has $\omega(w)=0$. ∎

## D. Values of a root, without division

Let $u(X)$ be a root of $G$ at the challenge $z$, so that $G(X,z,u(X))=0$. Differentiating once gives the slope of $u$ as a fraction with denominator $G'=\partial G/\partial Y$. Differentiating again gives the next Taylor coefficient with denominator $(G')^3$, and the $r$-th has denominator $(G')^{2r-1}$. We now construct the numerators $T_r$ and bound their degrees.

Two choices make this work in every field. We use Taylor coefficients in place of derivatives, so no factorial appears. And we expand around the variable $X$ itself, so we never need a point of $F$ at which the denominator is nonzero.

Fix $G\in R[Z,Y]$ of bidegree at most $(h,b)$ with $b\ge 1$. Then $G'$ has bidegree at most $(h,b-1)$. With new variables $\xi,V$, expand

```math
G(X+\xi,Z,Y+V)=\sum_{\mu,k\ge 0}G_{\mu,k}\,\xi^{\mu}V^k,\qquad G_{\mu,k}\in R[Z,Y].
```

By the binomial theorem applied to each monomial, $`G_{0,0}=G`$, $`G_{0,1}=G'`$, $`G_{\mu,k}=0`$ for $k>b$, and $`G_{\mu,k}`$ has bidegree at most $(h,b-k)$.

Let $\Pi$ be the set of pairs $(\mu,k)$ other than $(0,0)$ and $(0,1)$. On $\Pi$ we have $2\mu+k-2\ge 0$. For $r\ge 1$ define

```math
T_r=-\sum_{(\mu,k)\in\Pi}G_{\mu,k}\,(G')^{2\mu+k-2}\sum_{r_1+\ldots+r_k=r-\mu}T_{r_1}\cdots T_{r_k}.
```

The inner sum is over tuples of integers $r_1,\ldots,r_k\ge 1$. For $k=0$ it is $1$ if $\mu=r$ and $0$ otherwise. For example, $`T_1=-G_{1,0}=-\partial G/\partial X`$, as implicit differentiation leads us to expect.

The recursion uses only earlier terms. If $\mu\ge 1$, each $`r_{\nu}\le r-\mu<r`$. If $\mu=0$, then $k\ge 2$ and each $`r_{\nu}\le r-1`$. The power of $G'$ is the one that puts all terms over a common denominator, since in every term

```math
(2\mu+k-2)+\sum_{\nu=1}^k(2r_{\nu}-1)=2\mu+k-2+2(r-\mu)-k=2r-2.\qquad(1)
```

**Lemma 4 (Taylor coefficients).** (a) $T_r$ has bidegree at most $`((2r-1)h,\ (2r-1)(b-1)+1)`$.

(b) Let $z\in F$ and $u\in R$ satisfy $G(z,u)=0$. Put $\sigma=G'(z,u)\in R$ and write $`u(X+\xi)=u+\sum_{r\ge 1}c_r\xi^r`$ with $c_r\in R$. Then $\sigma^{2r-1}c_r=T_r(z,u)$ for all $r\ge 1$.

*Proof.* (a) Induct on $r$. By (1), a term has $Z$-degree at most $h+(2r-2)h$. Its $Y$-degree is at most $(b-k)+(2r-2)(b-1)+k=(2r-1)(b-1)+1$.

(b) Apply the $F$-algebra map $R\to R[\xi]$, $X\mapsto X+\xi$, to the identity $G(X,z,u(X))=0$. The map fixes $z\in F$. With $`v=\sum_{r\ge 1}c_r\xi^r`$ and $`\gamma_{\mu,k}=G_{\mu,k}(z,u)\in R`$, it gives $`0=G(X+\xi,z,u+v)=\sum\gamma_{\mu,k}\xi^{\mu}v^k`$. Take the coefficient of $\xi^r$ for $r\ge 1$. The pair $(0,0)$ contributes nothing and $(0,1)$ contributes $\sigma c_r$, so

```math
\sigma c_r=-\sum_{(\mu,k)\in\Pi}\gamma_{\mu,k}\sum_{r_1+\ldots+r_k=r-\mu}c_{r_1}\cdots c_{r_k}.
```

Multiply by $\sigma^{2r-2}$ and split this power by (1). A term becomes $`\gamma_{\mu,k}\sigma^{2\mu+k-2}\prod_{\nu}\sigma^{2r_{\nu}-1}c_{r_{\nu}}`$, and by induction each factor $`\sigma^{2r_{\nu}-1}c_{r_{\nu}}`$ is $`T_{r_{\nu}}(z,u)`$. The right side is then $T_r(z,u)$. ∎

A root of degree at most $K$ has no Taylor coefficients beyond order $K$. So a finite sum gives its value at any point.

**Lemma 5 (value at a point).** Let $K\ge 1$, $e=2K-1$, $\alpha\in F$ and

```math
W_{\alpha}=(G')^eY+\sum_{r=1}^K(G')^{2(K-r)}T_r\,(\alpha-X)^r\in R[Z,Y].
```

Then $`W_{\alpha}`$ has bidegree at most $`(eh,\ e(b-1)+1)`$. If $z,u,\sigma$ are as in Lemma 4(b) and $\deg u\le K$, then $`W_{\alpha}(z,u)=\sigma^e\,u(\alpha)`$.

*Proof.* The factor $(\alpha-X)^r$ lies in $R$, and $2(K-r)+(2r-1)=e$, so Lemma 4(a) gives the bidegree. Since $\deg u\le K$, we have $c_r=0$ for $r>K$. Putting $\xi=\alpha-X$ in the expansion of $u(X+\xi)$ gives $`u(\alpha)=u+\sum_{r=1}^Kc_r(\alpha-X)^r`$. Multiply by $\sigma^e$ and use $\sigma^ec_r=\sigma^{2(K-r)}T_r(z,u)$. ∎

## E. One irreducible factor

We can now count the bad challenges that belong to one factor. From here on, fix the curve $f$. For each bad $z$, fix one polynomial $P_z$ as in Lemma 1(a), and put $S_z=S(z,P_z)$.

To allow for factors such as $Y^2-c$ in characteristic 2, we follow a power $P_z^s$ of the root. Call an integer $s$ *admissible* if $s=1$, or if $p>0$ and $s$ is a power of $p$. Then $y\mapsto y^s$ is a ring homomorphism of $F$. The whole argument can be seen in the case $s=1$.

**Lemma 6 (one factor).** Let $s$ be admissible. Let $G\in R[Z,Y]$ be irreducible with $G'\ne 0$, $b=\deg_YG$ and $h=\deg_ZG$. Let $\mathcal{Z}$ be a finite set of bad $z$ with $G(z,P_z^s)=0$. Put $e=2sD-1$ and $J=\ell sb+h(1+e(2b-1))$. Then

```math
|\mathcal{Z}|\le(2b-1)h+\max(\lambda J,\ \ell(n-D-1)).
```

The first term counts the challenges whose root is not simple. The maximum is over the two cases of the idea: the $P_z$ are scattered, or they line up.

*Proof.* $G$ is prime, and $b\ge 1$ because $G'\ne 0$. Put $u_z=P_z^s$, which has degree at most $sD$, and $\sigma_z=G'(z,u_z)$.

*Multiple roots.* $G'$ is nonzero and has $Y$-degree below $b$, so $G$ does not divide it. Lemma 3 with $N=G'$ and $(h',b')=(h,b-1)$ shows that at most $h(b-1)+bh=(2b-1)h$ values $z\in\mathcal{Z}$ have $\sigma_z=0$. Let $`\mathcal{Z}_1`$ be the rest.

*Test polynomials.* Take $K=sD\ge 1$ in Lemma 5 and put

```math
N_i=W_{\alpha_i}-(G')^e\sum_{\kappa=0}^{\ell}(f_i^{(\kappa)})^sZ^{s\kappa}.
```

This has bidegree at most $`(eh+s\ell,\ e(b-1)+1)`$ and does not depend on $z$. Since $y\mapsto y^s$ is a ring homomorphism, the sum takes the value $f_i(z)^s$ at $Z=z$. So for $`z\in\mathcal{Z}_1`$,

```math
N_i(z,u_z)=\sigma_z^e(P_z(\alpha_i)^s-f_i(z)^s)=\sigma_z^e(P_z(\alpha_i)-f_i(z))^s.
```

As $\sigma_z\ne 0$ and $R$ is a domain, $N_i(z,u_z)=0$ if and only if $i\in S_z$. Let $`I=\{i:G\text{ divides }N_i\}`$.

*Case $|I|\le D$.* For $i\notin I$, Lemma 3 bounds the number of $`z\in\mathcal{Z}_1`$ with $i\in S_z$ by $h(e(b-1)+1)+b(eh+s\ell)=J$. Enlarge $I$ to a set $I'$ of exactly $D$ positions, and count the pairs $(z,i)$ with $`z\in\mathcal{Z}_1`$ and $i\in S_z\setminus I'$ in two ways. Each $z$ is in at least $A-D$ pairs, and each of the $n-D$ positions outside $I'$ is in at most $J$. So $`|\mathcal{Z}_1|\le\lambda J`$.

*Case $|I|>D$.* For $`z\in\mathcal{Z}_1`$ and $i\in I$, the equation $G(z,u_z)=0$ gives $N_i(z,u_z)=0$, so $I\subseteq S_z$. Fix $I_0\subseteq I$ with $D+1$ positions, and let $`\hat{f}^{(\kappa)}\in F[X]_{\le D}`$ interpolate $f^{(\kappa)}$ on $I_0$. Then $P_z$ and $`\sum_{\kappa}z^{\kappa}\hat{f}^{(\kappa)}`$ agree on $D+1$ points, so they are equal.

It remains to count cancellations. Collect the errors at position $i$ in $`\Delta_i(Z)=\sum_{\kappa}(\hat{f}^{(\kappa)}(\alpha_i)-f_i^{(\kappa)})Z^{\kappa}`$, which does not depend on $z$ and is zero for $i\in I_0$. Since some $f^{(\kappa)}$ is not a codeword on $S_z$, some $i\in S_z$ has $\Delta_i\ne 0$, and yet $\Delta_i(z)=P_z(\alpha_i)-f_i(z)=0$. At most $n-D-1$ of the $\Delta_i$ are nonzero, and each has at most $\ell$ roots. So $`|\mathcal{Z}_1|\le\ell(n-D-1)`$. ∎

Every irreducible factor that involves $Y$ can be put in the form that Lemma 6 asks for.

**Lemma 7 (inseparable factors).** Let $\Phi\in R[Z,Y]$ be irreducible with $j=\deg_Y\Phi\ge 1$. There are an admissible $s$ and an irreducible $G$ with $\Phi(X,Z,Y)=G(X,Z,Y^s)$, $G'\ne 0$, $s\deg_YG=j$ and $\deg_ZG=\deg_Z\Phi$.

*Proof.* Let $s$ be the largest admissible integer that divides every exponent of $Y$ occurring in $\Phi$. It exists because $s=1$ qualifies and $s\le j$. This defines $G=\sum_kg_kY^k$, with $g_k\in R[Z]$ and the stated degrees. A factorization $G=G_1G_2$ into non-constants would give $\Phi=G_1(X,Z,Y^s)G_2(X,Z,Y^s)$ with non-constant factors, so $G$ is irreducible.

If $G'=0$, then $kg_k=0$ for all $k$. For $p=0$ this forces $\deg_YG=0$, contrary to $j\ge 1$. For $p>0$ it forces $p$ to divide every $k$ with $g_k\ne 0$, so $ps$ would qualify, contrary to the choice of $s$. ∎

## F. Proof of part 1

We charge each factor of $Q$ an amount that is linear in its two degrees. Degrees add, so the total is no more than the charge for one polynomial of bidegree $(H,B)$, however $Q$ splits.

*Proof.* It suffices to bound a finite set $\mathcal{B}$ of bad challenges. Take $Q$ from Lemma 2 and write it as a nonzero constant times irreducibles $\Phi_1\cdots\Phi_M$, with repeats allowed. Put $`j_{\nu}=\deg_Y\Phi_{\nu}`$ and $`h_{\nu}=\deg_Z\Phi_{\nu}`$, so that $`\sum j_{\nu}\le B`$ and $`\sum h_{\nu}\le H`$. For $z\in\mathcal{B}$ we have $Q(z,P_z)=0$ in the domain $R$, so some $`\Phi_{\nu}(z,P_z)=0`$, and we assign $z$ to one such $\nu$. (If $M=0$, then $\mathcal{B}$ is empty.) We claim that a factor $\Phi$ with degrees $j,h$ is assigned at most

```math
\chi(j,h)=(2B-1)h+\lambda(\ell j+h(1+4DB))+\ell(n-D-1)j
```

challenges. The function $\chi$ is linear, and its coefficients are nonnegative as $B\ge 1$ and $D\le n-1$. So the claim bounds the sum over all factors by $\chi(B,H)=E$.

If $j=0$, then $\Phi\in R[Z]$ is nonzero of degree $h$, and has at most $h\le(2B-1)h$ roots.

If $j\ge 1$, take $s$ and $G$ from Lemma 7, and put $b=j/s$. Then $G(z,P_z^s)=\Phi(z,P_z)=0$ for every assigned $z$, so Lemma 6 applies. Passing to $P_z^s$ multiplied the degree of the root by $s$, but it divided the degree of the factor by $s$, and the two effects cancel: $`e(2b-1)<4sDb=4Dj\le 4DB`$. So $J\le\ell j+h(1+4DB)$. The claim follows, since $b\le B$, $j\ge 1$, and a maximum of two nonnegative numbers is at most their sum. ∎

We gave a little away to keep $\chi$ simple. Lemma 6 has a maximum where $\chi$ has a sum, and $(2sD-1)(2b-1)$ where it has $4DB$. Dao, Kominers and Thaler keep the second saving. Their Lemma 5.3, with equations (37) and (38), replaces $4DB$ by $`(2D-1)(2B-1)+2(B-2D-1)_{+}`$, which is never larger. With the same certificates, this lowers $E$ by less than 0.7% in every row of the table in Section I. They also leave free the number of positions at which Lemma 6 changes case, which we fix at $D+1$. The larger values that we try do not help in those rows. Their closed form has the same constant $8/3$ as ours.

## G. Proof of part 2

Part 2 names a certificate and estimates its bound. We take $B$ to be about $m\sqrt{n/D}$ and $H$ about $\ell m^2n/(3D)$. The main term of $E$ is $4\lambda DBH$, and the product $BH$ is where the cube comes from.

Let $1\le D\le n-2$ and $m\ge 3$, and put $\tau=m+\frac{1}{2}$ and $x=\sqrt{D/n}\in(0,1)$. The hypothesis on $A$ then reads $mA\ge\tau nx$. Put

```math
\zeta=\tau/x,\qquad B=\lceil\zeta\rceil-1,\qquad H=\lceil\ell\tau^2/(3x^2)\rceil-1,\qquad\bar{H}=H+1.
```

**Lemma 8 (an explicit certificate).** This $(m,B,H)$ is a certificate.

*Proof.* We show that $n\bar{H}\tau^2/2$ lies between the two counts. Since $\tau>3x$, we have $\bar{H}\ge\ell\tau^2/(3x^2)>\ell\zeta$, and also $\zeta>B$ and $\zeta>m$. Since $D=nx^2$, we have $mA\ge\tau nx=D\zeta$. So every factor in both sums is positive, and

```math
N_{\mathrm{var}}\ge D\sum_{j=0}^B(\zeta-j)(\bar{H}-\ell j)=D(\bar{H}\Sigma_0-\ell\Sigma_1),
```

where $\Sigma_0=\sum_j(\zeta-j)$ and $\Sigma_1=\sum_jj(\zeta-j)$. Write $\zeta=B+\theta$ with $`0<\theta\le 1`$. Then $\Sigma_0=(B+1)\theta+B(B+1)/2$ and $\Sigma_1=\theta B(B+1)/2+(B^3-B)/6$. Expanding,

```math
\Sigma_0-\frac{\zeta(\zeta+1)}{2}=\frac{\theta(1-\theta)}{2}\ge 0,\qquad\frac{\zeta^3}{6}-\Sigma_1=\frac{B}{2}\Big(\theta^2-\theta+\frac{1}{3}\Big)+\frac{\theta^3}{6}>0,
```

because $\theta^2-\theta+\frac{1}{3}\ge\frac{1}{12}$. Therefore, using $\bar{H}\ge\ell\tau^2/(3x^2)$,

```math
N_{\mathrm{var}}>n\Big(\frac{\bar{H}\tau^2}{2}+\frac{\bar{H}\tau x}{2}-\frac{\ell\tau^3}{6x}\Big)\ge\frac{n\bar{H}\tau^2}{2}.
```

On the other side, $`N_{\mathrm{eq}}\le n\bar{H}\,m(m+1)/2=n\bar{H}(\tau^2-\frac{1}{4})/2`$. ∎

The estimate of $E$ follows Section B.2 of Dao, Kominers and Thaler.

**Lemma 9 (its bound).** This certificate has $`E<\frac{8}{3}\ell n\tau^3/x^2=\frac{8}{3}\ell n^2\tau^3/D`$.

*Proof.* We have $`B<\tau/x`$ and $`H<\ell\tau^2/(3x^2)`$. From $A>nx$ we get $`\lambda<(1-x^2)/(x-x^2)=(1+x)/x`$, and so $`\lambda-1<1/x`$. Write

```math
E\le 2BH+\lambda H+4\lambda DBH+\ell(\lambda-1)B+\ell(n-D)B,
```

divide by $\ell n\tau^3/x^2$, and put $y=1/n$. The five terms are then below $\frac{2y}{3x}$, $\frac{(1+x)y}{3\tau x}$, $\frac{4}{3}(1+x)$, $\frac{y}{\tau^2}$ and $\frac{x(1-x^2)}{\tau^2}$. None of these increases with $\tau$, and $\tau\ge\frac{7}{2}$, so their sum is at most

```math
\Upsilon=\frac{4}{3}(1+x)+\Big(\frac{16}{21x}+\frac{26}{147}\Big)y+\frac{4x(1-x^2)}{49}.
```

It remains to show that $`\Upsilon<\frac{8}{3}`$. From $1\le D\le n-2$ we get two bounds on $y$, namely $y\le x^2$ and $y\le(1-x^2)/2$.

For $x\le 1/\sqrt{3}$, use the first. Then $147(\frac{8}{3}-\Upsilon)\ge 196-320x-26x^2+12x^3$. This cubic decreases on $[0,1]$, and its value at $1/\sqrt{3}$ is $\frac{562}{3}-\frac{316}{\sqrt{3}}>4$.

For $x\ge 1/\sqrt{3}$, use the second. Then $147x(\frac{8}{3}-\Upsilon)\ge(1-x)(127x-56-25x^2-12x^3)$. The cubic factor has derivative at least $41$ on $[0,1]$, and its value at $1/\sqrt{3}$ is $\frac{123}{\sqrt{3}}-\frac{193}{3}>6$. ∎

Part 2 covers the whole Johnson regime. In terms of the gap $\eta=A/n-x$, its hypothesis is $m\ge x/(2\eta)$ with $\eta>0$, so a suitable $m$ exists exactly when $A^2>nD$. Taking $m=\max(3,\lceil x/(2\eta)\rceil)$ gives $E=O(\ell n/\eta^3)$ at fixed $D/n$. The excluded case $D=n-1$ needs no bound, since then every word is a codeword and no challenge is bad.

## H. Proof of part 3, list size and a lower bound

A proof system commits to many rows under one Merkle root and folds them all with one challenge. Let there be $\rho$ rows, so that we have words $f^{(\kappa,r)}\in F^n$ for $0\le\kappa\le\ell$ and $`0\le r<\rho`$. Call $z\in F$ *bad for the interleaved curve* if there is a set $S$ with $|S|\ge A$ on which $`\sum_{\kappa}z^{\kappa}f^{(\kappa,r)}`$ is a codeword for every $r$, while some $f^{(\kappa,r)}$ is not.

Applying part 1 to each row would multiply the bound by $\rho$. But part 1 holds over any field, so we can pack all the rows into one word over a larger field and apply it once.

**Lemma 10 (interleaving).** Let $E$ be the bound of a certificate for $(n,D,A,\ell)$. For every $\rho$, at most $E$ values $z\in F$ are bad for the interleaved curve.

*Proof.* Let $F_1=F(\beta)$ be the field of rational functions in one variable $\beta$, and put $f^{(\kappa)}=\sum_r\beta^rf^{(\kappa,r)}\in F_1^n$. Extend $1,\beta,\ldots,\beta^{\rho-1}$ to an $F$-basis of $F_1$, and let $\pi_r:F_1\to F$ be the $F$-linear map that reads the coordinate of $\beta^r$.

Let $z\in F$ be bad for the interleaved curve, through a set $S$ and polynomials $P^{(r)}$. Then $\sum_r\beta^rP^{(r)}$ agrees with $f(z)$ on $S$. Suppose that for every $\kappa$ some $`\hat{f}^{(\kappa)}\in F_1[X]_{\le D}`$ agrees with $f^{(\kappa)}$ on $S$, and apply $\pi_r$ to the coefficients of $\hat{f}^{(\kappa)}$. Since $\alpha_i\in F$, the resulting polynomial takes the value $\pi_r(\hat{f}^{(\kappa)}(\alpha_i))=f_i^{(\kappa,r)}$ at $\alpha_i$, for each $i\in S$. Then every $f^{(\kappa,r)}$ would be a codeword on $S$, which is false. So $z$ is bad for $f$ over $F_1$, where part 1 holds with the same certificate and bound. ∎

Two standard facts will help us to count the cost of working in the Johnson regime. The first is the list bound that gives the regime its name.

**Lemma 11 (Johnson list size).** Let $A^2>nD$ and $w^{(r)}\in F^n$ for $`0\le r<\rho`$. At most

```math
L=\Big\lfloor\frac{n(A-D)}{A^2-nD}\Big\rfloor
```

tuples $`(P^{(r)})_r`$ of polynomials in $`F[X]_{\le D}`$ have $P^{(r)}(\alpha_i)=w_i^{(r)}$ for all $r$ on a common set of at least $A$ positions.

*Proof.* Take $N\ge 1$ such tuples, and for each a set of exactly $A$ positions where it agrees. Two distinct tuples differ in some row, so their sets share at most $D$ positions. Let $d_i$ be the number of sets that contain $i$. Then $\sum_id_i=NA$ and $\sum_id_i^2\le NA+N(N-1)D$. Cauchy–Schwarz gives $(NA)^2/n\le\sum_id_i^2$, so $N(A^2-nD)\le n(A-D)$. ∎

The second is our opening example, with as many spoiled positions as the threshold allows. It accounts for the familiar error of about the code's length over the field's size. Dao, Kominers and Thaler cite Lemma 4.16 of [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) for a lower bound of this kind. It gives $\min(n-A,q)$ bad challenges for every linear code over a field of $q$ elements, in a range of thresholds.

**Lemma 12 (lower bound).** If $A\ge D+2$ and $C\subseteq F$ has $|C|\ge n-A+1$, then some line has at least $n-A+1$ bad challenges in $C$.

*Proof.* Fix $U\subseteq[n]$ with $n-A+1$ positions, and distinct $z_i\in C$ for $i\in U$. Put $f_i^{(0)}=-z_i$ and $f_i^{(1)}=1$ on $U$, and let both words be zero elsewhere. For $i\in U$, let $`S=([n]\setminus U)\cup\{i\}`$, which has size $A$. The word $f(z_i)$ is zero on $S$. A polynomial of degree at most $D$ that agreed with $f^{(1)}$ on $S$ would have $A-1>D$ roots and yet take the value $1$ at $\alpha_i$. So each $z_i$ is bad. ∎

## I. Parameters

We now apply the theorem to the four codes of [the wallet proof](blake3-leaf-proof.md). The first two are the levels of [its BLAKE3 prover](../../code/shared/blake3-proof) at P1. The last two are those of [a variant on BLAKE2b-384](../../code/short-proofs/blake3-leaf-proof/hashes) at P2, where they give [a proof of 288 kB](../../code/short-proofs/johnson-correlated-agreement/p2.out). Both fold along lines, so $\ell=1$ in this section.

### Finding a certificate

If $DB\le mA$, $B\le H$ and $m\le H$, no factor in $`N_{\mathrm{var}}`$ or $`N_{\mathrm{eq}}`$ is negative, and both are sums of quadratics. With $\bar{H}=H+1$, the condition $`N_{\mathrm{var}}>N_{\mathrm{eq}}`$ then becomes

```math
3nm(m+1)\bar{H}+nm+3(D\bar{H}+mA)B(B+1)<6(B+1)mA\bar{H}+DB(B+1)(2B+1)+nm^3.
```

These four inequalities are the predicate `CorrAgreeCount.Cert` that Lean decides. Checking a certificate thus takes a handful of multiplications, even when $H$ is in the hundreds of millions.

Finding one is nearly as easy. For fixed $m$ and $B$ the last inequality is linear in $H$, so one integer division gives the least $H$. Our search scans $m$ from the least feasible value to about 2.6 times that, takes $B$ at or slightly below $\lfloor(mA-1)/D\rfloor$, and keeps the least $E$. It may miss the best certificate, but any certificate gives a valid bound. [The scripts](../../code/short-proofs/johnson-correlated-agreement) run it.

### Choosing the threshold

The protocol never mentions $A$. We choose it in the analysis, to balance two errors. A larger $A$ lowers $E$ and the list size $L$, but makes it likelier that the openings miss a cheating prover.

Suppose that the verifier opens $t$ positions, and that a cheating prover's word matches on at most $A-1$. Independent uniform positions all land on matches with probability at most $((A-1)/n)^t$. The wallet proof instead splits $[n]$ into $t$ equal parts and draws one position from each. The same bound holds, because the product of the $t$ densities is at most the $t$-th power of their mean. So with $\Gamma$ bits of grinding, this *query round* meets a target of $2^{-\Lambda}$ if

```math
2^{-\Gamma}\Big(\frac{A-1}{n}\Big)^t\le 2^{-\Lambda}.
```

The table tries three thresholds for each code.

1. The first is the largest $A$ that meets the target with the profile's number of openings. The table under "What it gives a proof system" uses this one.
2. The second is $A=\lceil(1+1/8192)\sqrt{nD}\rceil$, very close to the Johnson bound. It gains up to a bit in the query round, the weakest, at the cost of a larger $E$. [The budget of all rounds](../../code/short-proofs/johnson-correlated-agreement/budget.out) takes it at P1 for that reason.
3. The third is the largest $A$ that meets the target with one more opening. The profiles have $n=t\cdot 2^d$, so for any other number of openings at the same $n$ we assume independent uniform positions.

| $n,D,\Gamma$ | $t,A$ | $m,B,H$ | $\log_2E$ | Part 2 | Query bits | $L$ | Fifth power |
|---|---|---|--:|--:|--:|--:|--:|
| 196608, 8191, 18 | 48, 40156 | 933, 4573, 2739233 | 51.10 | 52.37 | 128.00 | 3009 | 73.35 |
|  | 48, 40135 | 4845, 23739, 73756337 | 58.23 | 59.49 | 128.04 | 15619 | 111.22 |
|  | 49, 41479 | 17, 84, 1155 | 34.07 | 35.45 | 128.00 | 59 | 43.65 |
| 114688, 511, 19 | 28, 7721 | 81, 1223, 68187 | 41.30 | 43.72 | 128.00 | 820 | 59.22 |
|  | 28, 7657 | 3453, 51740, 114505573 | 57.43 | 59.78 | 128.34 | 34033 | out of range |
|  | 29, 8474 | 6, 97, 548 | 30.55 | 33.41 | 128.00 | 69 | 40.23 |
| 417792, 16383, 18 | 102, 82901 | 299, 1512, 291813 | 47.31 | 48.60 | 256.00 | 996 | 65.05 |
|  | 102, 82743 | 4857, 24530, 76416651 | 59.37 | 60.64 | 256.28 | 16140 | 89.71 |
|  | 103, 84213 | 33, 169, 3992 | 37.93 | 39.26 | 256.00 | 114 | 49.51 |
| 139264, 1023, 16 | 68, 12061 | 65, 766, 34116 | 40.28 | 42.39 | 256.01 | 512 | 55.84 |
|  | 68, 11938 | 4059, 47366, 123333865 | 58.07 | 60.13 | 257.01 | 31166 | out of range |
|  | 69, 12497 | 14, 168, 1866 | 33.85 | 36.16 | 256.00 | 116 | 44.75 |

"Part 2" is $\log_2$ of that part's closed form, at the least $m$ that it allows. "Query bits" is $\Gamma-t\log_2((A-1)/n)$. "Fifth power" is $\log_2$ of the earlier bound, in a form that we describe below. [A script](../../code/short-proofs/johnson-correlated-agreement/tables.py) computes the table, in exact arithmetic apart from the logarithms and the last column.

The search gains 1.3 to 2.9 bits over the closed form. The threshold matters much more. In the first code, one extra opening lets $A$ rise by about 3%, which takes $m$ from 933 to 17 and lowers $E$ by 17 bits. In the other direction there is nothing left to gain. With one opening fewer than the profile's, each code misses its target at every $A$ with $A^2>nD$, whatever the count of bad challenges.

### The size of the field

Without grinding, the bound $E/q$ meets the target once $\log_2q\ge\Lambda+\log_2E$. With the profiles' openings, that takes 180 bits at P1 and 304 at P2. With one more opening per level it takes 163 and 294.

A sharper count could do only so much. By Lemma 12, some line has $n-A+1$ bad challenges, and in all the first-level rows this exceeds $2^{17.2}$ at P1 and $2^{18.3}$ at P2. So no bound on the game of Section A meets the targets there with fewer than 146 and 275 bits. The wallet proof draws its challenges from an extension of the field with $2^{64}$ elements, so its size in bits is a multiple of 64. For folds without grinding, every bound from ours down to the best possible therefore leads to the same fields, of 192 and 320 bits. A circuit that verifies the proof pays for arithmetic in that field.

### The cost of lists

With unique decoding a commitment matches at most one codeword. In the Johnson regime the analysis must allow for $L$ of them, up to 3,009 at the first thresholds. Theorem 1 of [the wallet proof](blake3-leaf-proof.md) gives the resulting errors, in which we replace its slightly larger count of bad challenges by $E$. That theorem covers P1, and the figures for P2 are estimates from the same formulas.

- Each round before the first fold has its error multiplied by the first level's $L$. The largest such term is $2^{31}L/q$. At the first thresholds it needs a field of 171 bits at P1 and 297 at P2. With one more opening it needs 165 and 294.
- A fold has error $(E+2L)/q$.
- The second level needs an *out-of-domain* round, in which the prover gives its polynomial's value at a random point, to single out one member of the list. The error is $\binom{L}{2}D_0/q$, where $L$ is the second level's list size and $D_0$ is the first level's degree. At the first thresholds the numerator is $2^{31.4}$ at P1 and $2^{31.0}$ at P2.
- A query round has the further term $2^{-\Gamma}(t+1)L'/q$, where $L'$ is the next level's list size, or 1 at the last level. This is too small to change the largest $A$ that meets the target.

These are errors for interactive challenges. After Fiat–Shamir, an attacker can try many. By Theorem 2 of the same page, with $Q$ queries to the random oracle a round error $\varepsilon$ contributes $Q\varepsilon$ classically and $10Q^2\varepsilon$ quantumly, beside a term for hash collisions. At $\varepsilon=2^{-128}$ the quantum bound reaches 1 at $Q=2^{62.3}$, against $2^{64}$ before constants.

### Other bounds on the same codes

The table's last column evaluates Theorem 4.6 of Ben-Sasson et al. (2025), in the form that [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) give as their Theorem 4.12. That form takes the rate parameter to be $(D+2)/n$ for our codes, where part 2 uses $D/n$. The choice matters very near the Johnson bound: it inflates the entries at the second thresholds, and leaves out the two rows with $`A^2<n(D+2)`$. So we compare at the first thresholds. There the column exceeds $\log_2E$ by 16 to 22 bits, and the same expression at $D/n$ exceeds it by 15 to 21.

For the protocol, the difference is small, because a slightly larger $A$ shrinks either count so quickly. With the profiles' openings and grinding, Arnon, Boneh and Fenzi's form would need fields of 202 and 322 bits. To fit in 192 and 320 it needs $A=40213$ and $A=82927$ at the two first levels, where the query rounds have 127.90 and 255.95 bits. One more opening or one more bit of grinding makes that up. The cube saves this opening or bit, and leaves a wider margin.

The large gain is from working in the Johnson regime at all. Unique decoding leaves at most $n$ bad challenges (Theorem 4.9 of Arnon, Boneh and Fenzi), but its threshold is $(n+D+1)/2$. A design meant for it would choose other rates than ours. Still, each opening would give at most one bit, so every level would need at least $\Lambda-\Gamma$ of them.

## J. What Lean checks

[The Lean proofs](../../lean/short-proofs/johnson-correlated-agreement) cover lines. `CorrAgreeCount.bad_count` is part 1 over any field of positive characteristic, with the slightly larger bound $N=\lfloor E+H+B\rfloor$. In the table above, the relative difference is below $10^{-6}$. `CorrAgreeCount.interleaved_count` is part 3 over a field of $q$ elements, with the same bound, for a triple that satisfies `CorrAgreeCount.Cert` and has $`N<q-1`$. It takes a random combination of the rows in place of Lemma 10's larger field. `LeafProofGame.johnson` is the counting step of Lemma 11.

The definition has content at these sizes. `CorrAgreeCount.lower_bound` is Lemma 12 with $C=F$, and `CorrAgreeCount.first_level` puts both bounds together for the first code of the table, over a field of $2^{192}$ elements. At most a $2^{-140}$ share of the challenges is bad for any line, and 156,453 of them are bad for some line.

Our Lean does not cover part 2 or characteristic 0. For curves of higher degree it has only a form of Lemma 2, `VanishingCurves.vanishing_exists`, which belongs to [deal-and-leave batching](deal-leave-batching.md). Dao, Kominers and Thaler have a wider formalization, described in their Appendix I, which includes lines in every characteristic and interleaving at any width.

Lean's kernel checks all twelve certificates in the table, and that one opening fewer fails. It also checks certificates and round errors at $q=2^{192}$ for 25 distinct parameter sets of the wallet proof's system, at a target of $2^{-128}$, or $2^{-148}$ for two of them, with grinding counted.

Finally, `CorrAgreeCount.mutualAgreement_of_cert` lets a certificate replace the hypothesis of mutual correlated agreement in the formal soundness theorem of the wallet proof. That theorem concludes that a valid witness exists when a transcript is accepted with no bad challenge, for a well-formed relation and a first commitment whose points and rows, the mask row aside, lie in a subfield that the relation reads as bits. Its model has product and dot-product constraints and shortened messages, and no extractor. For each of the parameter sets, `CorrAgreeCount.shape_sound_zk`, or `shape_sound_plain` without hiding, in [the wallet proof's folder](../../lean/short-proofs/blake3-leaf-proof) shows that the model's rounds have the errors that were checked, for a well-formed relation of the prototype's sizes. At the main one, `CorrAgreeCount.sound9` adds them up: if the first commitment holds 64-bit words, as its format ensures, and its list holds no valid witness, every prover is accepted with probability at most $62\cdot 2^{-128}$. This is in the interactive game, where the verifier draws the grinding bits and the prover has one nonce in each query round. The theorem has no instance at P2.

## K. Where each step comes from

The plan of the proof is due to [Ben-Sasson et al. (2020)](https://eprint.iacr.org/2020/654), who proved correlated agreement up to the Johnson bound with test polynomials, resultants and double counting. [Haböck](https://eprint.iacr.org/2025/2110) extended it to mutual correlated agreement for lines, and [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) to all combinations whose coefficients are linearly independent polynomials in the challenges (their Theorem 9.2). [Ben-Sasson et al. (2025)](https://eprint.iacr.org/2025/2055) gave the interpolant that we use, and the fifth-power bound.

Two savings turn the fifth power into a cube. One is to stop the Taylor expansion at the degree of the message, and the other is to bound the degrees in $Z$ and $Y$ separately. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) credit these to BitWonka and jieyilong respectively, whose submissions to the Proximity Prize treated one code in large characteristic. As they describe it, jieyilong's argument is that of Sections D to F for separable factors. For the counting of agreements they also credit an unpublished manuscript in Kai Zhe Zheng's repository (their Sections 5.3 and 5.7), and for Taylor reconstruction [Kopparty](https://doi.org/10.4086/toc.2015.v011a005) (their Section 1.2). Dao, Kominers and Thaler proved the bound for every code and characteristic, as their Lemma 5.3 and, with the closed form for lines, their Theorem 5.12.

| Step here | Earlier source | In Dao, Kominers and Thaler |
|---|---|---|
| Interpolation (Lemmas 2 and 8) | Ben-Sasson et al. (2025), Lemma 3.1 | Proposition B.1, for lines. For curves, Lemma 3.12 and Proposition 5.10, whose integer test (63) is essentially ours when no derivative is used |
| Elimination (Lemma 3) | Ben-Sasson et al. (2020), Lemma A.1, by a resultant | |
| Values of a root (Lemmas 4 and 5) | The Hensel lift of Ben-Sasson et al. (2020), Appendix A.4 | Lemma 5.3 and equation (47): expanding around a variable, stopping at order $sD$, the exponent $2sD-1$ and both degree bounds |
| One factor (Lemma 6) | Ben-Sasson et al. (2020), Section 5 | Equations (38), (45) and (49): the terms of the count, for curves of any degree |
| Inseparable factors (Lemma 7) | Ben-Sasson et al. (2020), Appendix C | Lemma 5.3 |
| The constant $8/3$ (Lemma 9) | | Section B.2, for lines |
| Interleaving without loss (Lemma 10) | [Jo](https://eprint.iacr.org/2026/891), over finite fields | Lemma 7.6 and Corollary 7.7, over finite fields. Lemma 7.4 packs rows into a larger field as we do, for lists |
