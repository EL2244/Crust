# A self-verifying proof from correlated agreement, at three decoding radii

Our [recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. In one variant these are [self-verifying proofs of 81 kB](../recursion/self-verifying-proof-format.md), each able to verify two of its own kind. They are that short partly because they end with a test of our own, the polynomial-multiplier test, which combines the committed codewords with random polynomials rather than random numbers (Theorem 1 of [testing rows with polynomial multipliers](reed-solomon-polynomial-multipliers.md)). By that theorem, their last spot checks have a soundness error of at most $2^{-132}$, or 132 bits. The published bound for unique decoding of Reed–Solomon codes guarantees the same checks only 31 to 43 bits. What would the proofs cost if they relied on standard facts about codes instead?

We replace the test by the usual ending, in which the prover sends its last polynomial in the clear. Soundness then needs just one substantial fact about codes, *mutual correlated agreement*: if a random combination of two vectors matches a codeword on a large set of positions, then almost always both vectors match codewords on that same set. The smaller the sets for which we use this fact, the fewer positions the verifier has to check. We built [the proof system](../../code/shared/recursive-proof) for three such thresholds, each named by its *decoding radius*.

| Variant | Mergeable proof | Block proof | Its size rests on |
|---|--:|--:|---|
| The 81 kB variant | 81 kB | 60 kB | the polynomial-multiplier test |
| Johnson radius | 104 kB | 66 kB | either of two published bounds, or our adaptation of one |
| Cube-root radius | 128 kB | 107 kB | the cube-root bound, Lemma 4(i) |
| Unique decoding | 270 kB | 212 kB | Lemma 5 |

A *mergeable proof* can be merged again, and a *block proof* is the final one that goes on chain. In all four variants, both have 132 bits in every round, by proved bounds. The inner proofs that the circuits verify are counted apart, and at the Johnson radius one of the two published bounds gives them only about 130 bits (section 3). The 128 kB variant is the smallest of the four whose coding bound has a proof of a few lines.

## 1. The idea

The prover lays its witness out as a table, encodes each row with a Reed–Solomon code, and commits to the columns in a Merkle tree. The verifier's challenges then *fold* the table. A challenge $z$ replaces each pair of rows $u,v$ by the single row $u+zv$, halving their number. When one row is left, the prover says which polynomial it is. The verifier opens a few columns, folds them in the same way, and compares.

A cheater may commit to rows that are not codewords. To deal with that, the analysis picks a fraction $\alpha$ and considers two cases. If the prover's polynomial matches the folded row at less than a fraction $\alpha$ of the positions, then $t$ random columns all pass with probability below $\alpha^t$. Otherwise we want to *unfold*: to conclude that the original rows match codewords at those same positions, and to read a witness from them by interpolation.

Unfolding can fail. Suppose that $u$ and $v$ are codewords except at one position, where they are off by $e$ and $e'\ne0$. The challenge $z=-e/e'$ cancels the two errors. The folded row then matches a codeword everywhere, although $v$ does not. We call such a challenge *bad*, and mutual correlated agreement says that there are few of them. Each challenge picks a point on one line, $u+zv$, so we need the fact only for lines.

We would like $\alpha$ to be small, since each column gives $\log_2(1/\alpha)$ bits. How small it can be depends on the code's rate $\rho$ and on the bound that we use, whose *radius* is $1-\alpha$. Take the first code of the 128 kB proof, which has rate about $1/39$. Of its 132 bits, 21 come from *grinding*, in which the verifier insists that 21 bits of the challenge be zero. The columns have to supply the other 111.

| Radius | $\alpha$ must exceed | At this rate | Bits per column | Columns, at least |
|---|---|--:|--:|--:|
| Johnson | $\rho^{1/2}$ | 16% | 2.65 | 42 |
| Cube root | $\rho^{1/3}$ | 29% | 1.76 | 63 |
| Unique decoding | $(1+\rho)/2$ | 51% | 0.96 | 116 |

The columns and their Merkle paths make up most of a proof, so the radius largely sets its size. The number of bad challenges matters much less. Our challenges come from a field of $2^{192}$ elements, and about $2^{60}$ of them can be bad before a round falls below 132 bits. Even a crude count will do, which is why a short argument suffices at the cube-root radius.

Theorem A makes this reasoning precise for all three radii at once. Given a count of bad challenges, it bounds the error of every round. An accepted proof with no bad challenge yields a witness, provided that two claims which the verifier leaves to the recursion are true. This is a statement about one interactive proof with uniform challenges. The rest of the system keeps [the analysis of the 81 kB variant](../recursion/self-verifying-proof-format.md), which treats classical attackers and an ideal hash, and assumes extraction through the recursion. Proposition B carries its hiding theorem over to all three radii.

## 2. Fact M and its sources

Fix a finite field $F$, $n$ distinct points in it and a dimension $k$, and put $D=k-1$. A *word* with $s$ rows assigns an element of $F^s$ to each point. The code $\mathcal{C}$ consists of the words whose rows are polynomials of degree at most $D$, so two distinct codewords agree on at most $D$ points. A codeword *fits* a word on a set if the two are equal at every point of the set.

Fix an integer threshold $\mathsf{a}>D$, which plays the part of $\alpha n$, and let $u$ and $v$ be words. A challenge $z\in F$ is *bad* if some $P_z\in\mathcal{C}$ fits $u+zv$ on a set $S_z$ of $\mathsf{a}$ or more points, while no pair of codewords fits $(u,v)$ on $S_z$. For each bad $z$ we fix one such $P_z$ and $S_z$. Mutual correlated agreement on a line is the following statement, which may or may not hold for given $\mathsf{a}$ and $E$.

**Fact M$`(\mathsf{a},E)`$.** For all words $u$ and $v$, at most $E$ challenges are bad.

### Three small lemmas

In the example of section 1, an error at one position made one challenge bad. If the codewords $P_z$ lie on a line, that is all that can happen.

**Lemma 1 (a line).** For any $f,g\in\mathcal{C}$, at most $n$ bad challenges $z$ have $P_z=f+zg$.

*Proof.* Since $z$ is bad, $S_z$ contains a point $x$ at which $(u,v)\ne(f,g)$ and yet $u+zv=f+zg$. This forces $v(x)\ne g(x)$, and then the equation at $x$ determines $z$. So each of the $n$ points accounts for at most one challenge. ∎

Published counts are usually for a single row, while a fold acts on many rows at once.

**Lemma 2 (rows).** If M$`(\mathsf{a},E)`$ holds for one row, then M$`(\mathsf{a},sE)`$ holds for $s$ rows. If it holds for one row over every finite extension of $F$, with the same $E$, then M$`(\mathsf{a},E)`$ holds for $s$ rows.

*Proof.* A challenge that is bad for $s$ rows is bad for one of them. For the second claim, read the $s$ rows as the coordinates of one row over the extension of degree $s$. The points and the challenges lie in $F$, so this preserves codewords, fits and lines. ∎

The extensions can be avoided, as [Jo](https://eprint.iacr.org/2026/891) and [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (Lemma 7.6) show. A vector $\mu\in F^s$ combines the rows of $u$ and $v$ into single rows $\mu u$ and $\mu v$. For a bad $z$, the $\mu$ for which a pair of codewords fits $(\mu u,\mu v)$ on $S_z$ form a proper subspace. At most $|F|$ proper subspaces cover at most $`1+|F|(|F|^{s-1}-1)<|F|^s`$ points, so some $\mu$ avoids them all. Since $\mu P_z$ fits $\mu u+z\mu v$ on $S_z$, every bad $z$ stays bad for that one row. So M$`(\mathsf{a},E)`$ for one row over $F$ gives it for $s$ rows.

Several codewords may fit one word, each on its own set, and the analysis has to allow for all of them. The Johnson bound limits this *list*.

**Lemma 3 (lists).** If $\mathsf{a}^2>nD$, then the number of codewords that each fit a given word on $\mathsf{a}$ points is at most

```math
\mathcal{J}=\left\lfloor\frac{n(\mathsf{a}-D)}{\mathsf{a}^2-nD}\right\rfloor.
```

If $2\mathsf{a}>n+D$, there is at most one, and we take $\mathcal{J}=1$.

*Proof.* A list of $L$ codewords gives $L$ sets of size $\mathsf{a}$, any two of which share at most $D$ points. By Cauchy–Schwarz, $(L\mathsf{a})^2/n\le L\mathsf{a}+L(L-1)D$. For the second claim, any two of the sets share at least $2\mathsf{a}-n$ points. ∎

### The cube-root radius

Two bad challenges determine a line of codewords. If the set of a third meets both of their sets in more than $D$ common points, then its codeword is forced onto that line, and by Lemma 1 only $n$ challenges can be there. So if there are very many bad challenges, nearly all triples of their sets share at most $D$ points.

But three sets drawn from any family of sets of density $\alpha$ share, on average, at least a fraction $\alpha^3$ of the points. The two statements conflict once $\alpha^3$ exceeds $D/n$, and that is where the cube root comes from. This way of counting is due to [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336).

**Lemma 4(i) (the cube-root bound).** If $\eta=(\mathsf{a}/n)^3-D/n>0$, then M$`(\mathsf{a},E)`$ holds with $E=(n+1)/\eta$, for any number of rows.

*Proof.* Suppose that $N\ge1$ challenges are bad, and let $p(x)$ be the fraction of them with $x\in S_z$, so that $\sum_xp(x)\ge\mathsf{a}$. Draw bad challenges $z_1,z_2,z_3$ uniformly and independently. By convexity, the mean size of $`S_{z_1}\cap S_{z_2}\cap S_{z_3}`$ is

```math
\sum_xp(x)^3\ge\frac{\mathsf{a}^3}{n^2}=D+\eta n.
```

The size never exceeds $n$, so it exceeds $D$ with probability at least $\eta$.

Now fix $z_1\ne z_2$, and let $f+Zg$ be the line of codewords through $`P_{z_1}`$ and $`P_{z_2}`$. On $`S_{z_1}\cap S_{z_2}`$ it agrees with $u+Zv$ at two values of $Z$, and hence at all. If the three sets share more than $D$ points, then $`P_{z_3}=f+z_3g`$ on those points, and therefore everywhere. Lemma 1 leaves at most $n$ such $z_3$. Adding the case $z_1=z_2$, we get $\eta\le n/N+1/N$. ∎

The count is small enough as soon as the threshold passes the cube root by a little. The first code of the 128 kB proof has $n=1{,}032{,}192$ and $D=26{,}367$. The least integer with $\eta>0$ is $\mathsf{a}=303{,}991$, and there $E$ is already about $2^{45}$, against the $2^{60}$ that we can afford.

The proof uses only that the code is linear and that distinct codewords share at most $D$ points. Lemma 4(ii), in Appendix B, extends it to combinations of more than two words.

### Unique decoding

A word has at most one codeword within half the code's distance. If $u+zv$ has one for more than $n$ challenges, then these codewords all lie on a single line. [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) prove this in their Theorem 4.1, by running the Berlekamp–Welch decoder with the challenge as a formal variable. We can afford a much larger count than theirs, and for that the argument is short enough to give here.

**Lemma 5 (unique decoding).** If $2\mathsf{a}\ge n+D+1$, then M$`(\mathsf{a},E)`$ holds for $s$ rows with $E=sn$ by that theorem, and with $E=sn^2$ by a direct argument.

*Proof.* By Lemma 2 we may take $s=1$. Call $z$ *close* if some codeword $P_z$ fits $u+zv$ on $\mathsf{a}$ points. Every bad challenge is close. The theorem says that if more than $n$ challenges are close, then some pair of codewords $(f,g)$ fits $(u,v)$ on $\mathsf{a}$ points. In that case $P_z$ and $f+zg$ agree on at least $2\mathsf{a}-n>D$ points, so they are equal, and Lemma 1 gives the count.

For the direct argument, we find such a pair when more than $n^2$ challenges are close. We may take $n\ge3$, since otherwise $\mathsf{a}=n$ and at most one challenge is bad. Put $e=n-\mathsf{a}$, and seek $\alpha,\beta\in F[X,Z]$, of $X$-degrees at most $e$ and $D+e$, with $\beta=\alpha\cdot(u+Zv)$ at all $n$ points.

This is a linear system over $F(Z)$, in which only the $e+1$ columns of $\alpha$ involve $Z$. At a close $z$, the error-locator polynomial gives a nonzero solution. So any minor that uses all the columns has more roots than its degree, and the columns are dependent. Cramer's rule gives a nonzero solution of $Z$-degree at most $e+1$, and $\alpha\ne0$ because $`\deg_X\beta<n`$.

At a close $z$, the polynomial $\beta-\alpha P_z$ has degree below $\mathsf{a}$ and $\mathsf{a}$ roots, so it is zero. To pass to the formal $Z$, let $c$ be the leading coefficient of $\alpha$ in $X$, and pseudo-divide: $c^r\beta=Q\alpha+R$ with $r\le D+e+1\le\mathsf{a}$. The coefficients of $R$, and those of $Q$ above $X^D$, have $Z$-degree at most $(r+1)(e+1)$. They vanish at every close $z$ with $c(z)\ne0$. Since $(\mathsf{a}+2)(e+1)\le n^2$, they are zero.

So $\beta=\alpha P$, where $P=Q/c^r$ has $X$-degree at most $D$. Apart from at most $e$ points at which $\alpha$ vanishes, $P(x)=u(x)+Zv(x)$. Interpolating through $D+1$ of the others shows that $P=f+Zg$ for codewords $f$ and $g$, and this is the pair. ∎

Our figures keep the factor $s$, though Lemma 2 could remove it.

### The Johnson radius

Near $\mathsf{a}=\sqrt{nD}$ the proofs are longer, and we quote four counts. The published ones have an integer parameter $m\ge3$, which grows as the threshold approaches that limit, and we name them by their power of $m$. Put $\bar{m}=m+1/2$ and $\rho=k/n$.

**Source (a).** [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) give a count that is cubic in $m$ (Theorem 5.12). Over any field, let $1\le D\le n-2$, take $\eta>0$ with $\mathsf{a}=\lceil n(\sqrt{D/n}+\eta)\rceil\le n$, and put $m=\max(\lceil\sqrt{D/n}/(2\eta)\rceil,3)$. Their equation (68) gives

```math
E=(2B-1)H+\frac{n-D}{\mathsf{a}-D}(B+H\psi)+(n-D-1)B,
```

where $B=\lfloor\bar{m}\sqrt{n/D}\rfloor$, $H=\lfloor\bar{m}^2n/(3D)\rfloor$ and $\psi=1+(2D-1)(2B-1)+2\max(B-2D-1,0)$. Their equation (66) takes $B$ and $H$ one less when the quantity rounded is an integer, which only lowers $E$. They also give the closed bound $\frac{8}{3}\bar{m}^3n^2/D$. Parts 2 and 3 of the theorem in [our short proof of their result](johnson-correlated-agreement.md) have that bound for any number of rows.

**Source (b).** Lemma 5 of [the analysis of folded openings](folded-tower-openings.md) proves a slightly looser form of the count in Dao, Kominers and Thaler's Lemma 5.3. It depends on the degrees of an interpolating polynomial, which we find by search. This count is the number $N_l$ in section 4 of [the 81 kB format](../recursion/self-verifying-proof-format.md), which uses it before the last level, and here we use it at every level. At our parameters and equal degrees, it is within 0.1 bit of (a).

**Source (c).** [Ben-Sasson et al.](https://eprint.iacr.org/2025/2055) give the *exponent-5 count* (Theorem 4.6), which we take in the form stated by [Chojecki](https://eprint.iacr.org/2026/1463) (Theorem 1.3). With $\mathsf{a}$ as in (a) and $m=\max(\lceil\sqrt{D/n}/\eta\rceil,3)$, one row has $E\approx\frac{2}{3}\bar{m}^5n(n/D)^{1.5}$. We compute with this leading term only, so the figures for (c) are estimates.

**Source (d).** [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) give the *exponent-7 count* (Theorem 9.2): $E=\bar{m}^7n^2/(3\rho^{1.5})$ whenever $\mathsf{a}\ge(1+\frac{1}{2m})n\sqrt{\rho}$. They build on [Haböck's proof for lines](https://eprint.iacr.org/2025/2110), which extends Theorem 5.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654)

For the first code of the 104 kB proof, at its threshold in Appendix A, [the four counts](../../code/short-proofs/self-verifying-proof-coding/shapes.out) are about $2^{32}$, $2^{32}$, $2^{44}$ and $2^{63}$. The last is more than we can afford, so (d) needs a slightly higher threshold.

## 3. Levels with a clear last row

The folded row of section 1 is too long to send. So the prover cuts it into shorter rows, commits to them and folds again, as in [Novakovic and Angeris's Ligerito](https://eprint.iacr.org/2025/1187). Each commitment is a *level*, and after two or three levels the row is short enough to send in the clear.

### The protocol

The notation is that of [the 81 kB format](../recursion/self-verifying-proof-format.md), which we call *the format page*, and to which the names of rounds refer. Our folds are its *row folds*. A witness is a table over $K=\mathrm{GF}(2^{64})$, with $2^b$ blocks of one hash call each, laid out in $R$ rows. Challenges lie in an extension $F$ of $q=2^{192}$ elements. The code reads a row $f$ as the polynomial $\hat{f}=\sum f_pX_p$, in a basis with $\deg X_p=p$, and evaluates it at points $\omega(x)\in K$. Sumcheck reads the same row as its multilinear extension $\tilde{f}$.

Level $l$, for $0\le l\le J$, has parameters $`(\kappa_l,d_l,t_l,\mathsf{g}_l)`$. Its commitment is an oracle $U_l$ that holds $2^{\kappa_l}$ rows of dimension $k_l$, on $n_l=t_l2^{d_l}$ points. The dimensions are $k_J=k$ and $`k_l=2^{\kappa_{l+1}}k_{l+1}`$, and at level 0 the rows after the first $R$ are zero. After the folds of level $l$, a row has $`m_l=b+8-\sum_{i\le l}\kappa_i`$ variables.

These numbers make up a *shape*. The design has sixteen circuits, which we call the *cycle*, in four shapes (Appendix A). Pool is the shape of mergeable proofs, and Seal is that of the block proof. The other two are *wide*: Big merges many proofs at once, and Mid shrinks a Big proof so that a Pool proof can verify it.

**The front.** The prover sends $U_0$. The first rounds, a zero check and a switch from bits to field elements, reduce the constraints to one linear claim about the table. Then $\kappa_0$ rounds of sumcheck, or *sum rounds*, fold the table into one row $f$. They leave a claim $c=\langle\mathsf{W},f\rangle$ with public weights $\mathsf{W}$. In Pool one more challenge, $\lambda_3$, folds in a random row $G$ for the sake of hiding.

**Test $l$.** The verifier draws $`\mathsf{g}_l`$ *ground bits*, which must all be zero, and a challenge $\gamma$. It also draws one point $\omega_j$ from each of $t_l$ *strata* of $2^{d_l}$ consecutive points. It opens those columns of $U_l$ and folds each to a value $V_j$, which should equal $\hat{f}(\omega_j)$.

**Step $`\mathbf{O}_l`$**, for $`l<J`$. The prover cuts $f$ into $`2^{\kappa_{l+1}}`$ rows and commits to them as $`U_{l+1}`$. It receives a random $\zeta\in F$ and sends the *sample* $\hat{f}(\zeta)$. Test $l$ follows. The sample and the $V_j$ are linear claims about $f$, and the verifier merges them into the running claim with the weights $\gamma,\gamma^2,\ldots$. Then $`\kappa_{l+1}`$ sum rounds fold the new rows into the next $f$.

All of this is on the format page, except that its $`\mathbf{O}_{J-1}`$ has the polynomial-multiplier test in place of the sample. One new step replaces its closing steps, P1 to P3.

**Step $\mathbf{P}$.** The prover sends the folded row $f\in F^k$ and a nonce for grinding. Test $J$ follows, and for each $`j<t_J`$ the verifier adds $\gamma^{j+1}V_j$ to $c$ and $`\gamma^{j+1}(X_p(\omega_j))_p`$ to $\mathsf{W}$. It runs $m_J$ sum rounds, and accepts if and only if $`\tilde{f}\,\tilde{\mathsf{W}}=c`$ at their challenges, with $f$ extended by zeros.

This verifier, $V^{\circ}$, never reads the circuit. It takes the two values that depend on the circuit as *hints*, and outputs *claims 1 and 2*, which say that the hints are right and which the recursion settles later. The first hint serves the front. The second, $v_2$, is used to evaluate $\tilde{\mathsf{W}}$, at the point $\mathsf{o}$ made of all $m_0$ challenges of the sum rounds after the front.

A shape must have $k\le2^{m_J}$, and $b\ge11$ if it is wide. In Pool each row starts with a *zone* of random masks, and most of the front's messages are masked with entries of $G$ called *pads*, whose positions now end at $212+2b$. The unique-decoding Pool enlarges the zone and moves the masks and pads within it, as in case (ii) of Proposition B. The first block after the zone, $`u_{*}`$, moves accordingly.

**Ground folds.** The Johnson Seal also grinds each of its 12 folds. The round's message ends in a nonce. In the hash state that follows, 16 bits of the first 64-bit word must be zero, and the next three words are the challenge. The number 16 is hashed into the digest that fixes the circuits and the verifier. No circuit verifies a Seal, so no circuit needs this round.

### Soundness

After each prefix of a transcript, the analysis calls some of the next challenges bad, as it did for folds. Their share of all challenges is the *density* of the bad set.

**Theorem A (levels with a clear last row).** Fix such a shape, any circuit and a public input $x$. Take thresholds $`\mathsf{a}_l`$ with $`\mathsf{a}_l^2>n_l(k_l-1)`$, and suppose that M$`(\mathsf{a}_l,E_l)`$ holds for the number of rows left by each fold of level $l$. Let $`\mathcal{J}_l`$ be the bound of Lemma 3, with $`\mathcal{J}_{J+1}=1`$, and let $\Lambda_l$ be the list of tables that fit $U_l$ on $`\mathsf{a}_l`$ points. Then each prefix has a bad set of at most the following density.

| Round | Density, times $q$ |
|---|---|
| The front, before its folds | $`\mathcal{J}_0`$ times the round's degree on the format page, or times $2^{3(b-5)}+2^{13}$ in round W0 of a wide shape |
| A fold at level $l$, or $\lambda_3$ at level 0 | $`E_l+2\mathcal{J}_l`$, divided by $2^{16}$ if the fold is ground |
| The sample in $`\mathbf{O}_l`$ | $`\binom{\mathcal{J}_{l+1}}{2}(k_l-1)`$ |
| Test $l$ and the merging of claims | $`2^{-\mathsf{g}_l}\big[q\big((\mathsf{a}_l-1)/n_l\big)^{t_l}+(t_l+1)\mathcal{J}_{l+1}\big]`$ |
| A sum round in $\mathbf{P}$ | $2$ |

Suppose that $V^{\circ}$ accepts a transcript, that claims 1 and 2 are true, and that no challenge is bad. Then interpolating back from the clear row gives a table in $\Lambda_0$ that satisfies the circuit at $x$.

*Proof.* We follow Theorem 1 of [the analysis of folded openings](folded-tower-openings.md). No challenge depends on a hint, so we define $c$ with the true first hint. Call a row of level $l$ *valid* if the checks so far hold, the row satisfies the claim left by that level's folds, and it fits the folded $U_l$ on $`\mathsf{a}_l`$ points. We show that validity passes back from each level to the one before, and that acceptance makes the clear row valid.

*Undoing folds.* A fold with challenge $r$ turns the two halves $U',U''$ of an oracle into $U'+r(U'+U'')$, a point on a line. Call $r$ bad if it is bad for Fact M. Otherwise, a table that fits the folded oracle on a set of $`\mathsf{a}_l`$ points is the fold of a table that fits the unfolded oracle there. That table is unique, and interpolation finds it, because $`\mathsf{a}_l\ge k_l`$.

At most $`\mathcal{J}_l`$ tables fit the unfolded oracle on $`\mathsf{a}_l`$ points. If one of them has a false claim, then the quadratic sent in the sum round differs from its true one. The at most two challenges where they agree are bad too. So if no challenge is bad, a valid row unfolds to a member of $\Lambda_l$ whose claim is true.

*Level 0.* Here the unfolded table also has the right form. Rows with values in $K$ interpolate in $K[X]$, and zero rows interpolate to zero. The row $G$ passes through the folds with slope 0, so it makes no challenge bad, and $\lambda_3$ folds the one-row line $f+\lambda_3G$. For the front, take the bad sets of Lemma 2 of the format page for each of the $`\mathcal{J}_0`$ tables. Outside them, a member of $\Lambda_0$ whose claim is true satisfies the circuit.

*From level $l+1$ to level $l$.* Read as rows of level $l$, the members of $`\Lambda_{l+1}`$ have degree below $k_l$. Call $\zeta$ bad if two of them agree there. Then at most one member, $g$, has the sample that was sent. If $g$ fits the folded $U_l$ only on a set $T$ of fewer than $`\mathsf{a}_l`$ points, call the test bad when all its points fall in $T$. With $B_j$ for the strata, the inequality of arithmetic and geometric means bounds the probability of that by

```math
\prod_{j<t_l}\frac{|T\cap B_j|}{2^{d_l}}\le\Big(\frac{\mathsf{a}_l-1}{n_l}\Big)^{t_l}.
```

Otherwise, each invalid member violates the running claim, the sample or an opened column. Its merged claim then errs by a nonzero polynomial of degree at most $t_l+1$ in $\gamma$, whose roots are bad. So a member of $`\Lambda_{l+1}`$ whose merged claim is true is a valid row of level $l$.

*The last level.* The clear row has exactly $k$ entries, and the same argument applies with it as the only member. The last sum rounds are on fixed tables, and if $v_2$ is true then the final check uses their true end value. So acceptance makes $f$ valid, and we go back level by level.

Finally, the verifier refuses nonzero ground bits, which are disjoint from the bits of the challenge. That gives the factors for grinding. ∎

These densities are round-by-round knowledge errors. The doomed prefixes are those of the format page, with test $J$ in the place of test $J-1$.

The other results of that page carry over. Its Lemma 2 uses the number of blocks, the zone and the pads only through the conditions above. Its Proposition 1, on the extractor's time, keeps only step (3), now at every level, and [gives](../../code/short-proofs/self-verifying-proof-coding/shapes.out) fewer than $2^{45}$ products in $K$ for every shape. Its Theorem 2, which accumulates three claims from each child proof, holds with two more index bits for each added bit of $b$. The fold then has 56 rounds at the Johnson radius and 54 at the other two. For the four circuits of the cache it has 44, or 46 with unique decoding. Its Theorem 3, which derives the challenges from an ideal hash, needs counters below 32, challenges in disjoint words and distinct hash keys. The first two follow from the shapes and the layout of the transcript, and [a count](../../code/recursion/self-verifying-proof-format/variants.out) finds the keys distinct in each variant. Its constant is $\mathsf{u}=3$ wherever $t_l>64$. Hypothesis (F) on correct circuits, Theorem 4 on graphs of proofs and the extraction assumption are unchanged.

### The inner proofs

The cycle's circuits verify just two other kinds of proof, since they check signatures by hashing directly. A *history proof* shows that a note was not spent in earlier epochs of the chain, and a *service proof* is its counterpart made by a *sync service*, a helper that holds no key. These [*inner proofs*](recursive-inner-proofs.md) already send their last row in the clear, and do not use the polynomial-multiplier test. Their points lie in $\mathrm{GF}(2^{32})$ and their folds are $U'+rU''$, so section 2 applies to them.

They have fronts of their own, so they need their own theorems. The Johnson variant leaves them unchanged, under Theorems 1 and 2 of their page. The other two variants resize them, and Theorem 1′ there covers the new sizes, by Lemmas 4(i) and 5. Inner proofs leave some layers of their computation uncommitted and are verified only inside circuits, so extraction from them is part of the design's assumption.

### The bits

The table gives the bits of the weakest round, grinding included, as computed by [rounds.py](../../code/short-proofs/self-verifying-proof-coding/rounds.py) at the best thresholds for each count. The row for (b) gives the whole bits that Lean checks. The second row for (c) pays the factor in the first half of Lemma 2, which the remark after that lemma removes.

| Shapes | Count | Cycle | History | Service |
|---|---|--:|--:|--:|
| Johnson | source (a) | 134.5 | 159.3 | 143.8 |
| Johnson | source (b) | 134 | 159 | 143 |
| Johnson | source (c) | 133.3 | 152.2 | 141.2 |
| Johnson | source (c), times the number of rows | 132.7 | 150.4 | 140.0 |
| Johnson | source (d), with the Seal's ground folds | 132.00 | 130.1 | 129.8 |
| Cube root | Lemma 4(i) | 132.00 | 160.5 | 140.0 |
| Unique decoding | Lemma 5, either count | 132.10 | 132.1 | 132.1 |

In the cycle, a much larger count usually costs only a few bits, because the field has room to spare and a slightly higher threshold lowers the count. The exception is the Seal under (d). Its codes are so long that no threshold brings that count down to $2^{60}$, and it keeps only [124.6 bits](../../code/short-proofs/self-verifying-proof-coding/shapes.out) unless its folds are ground.

A smaller radius costs far more. For the cycle's Johnson shapes, Lemma 4(i) guarantees only 95 bits and Lemma 5 only 40, which is why each radius needs its own shapes.

We sized the Johnson variant to (d), the largest of the four counts, so that (a), (b) and (d) each give the cycle 132 bits, and by its leading term so does (c). At equal proving time in [our cost model](../../code/short-proofs/self-verifying-proof-coding/search.out), this adds about 7% to Pool and 1% to Seal, and it is the only reason for the ground folds. Without them, the search finds no Seal sized to (d) below about 78 kB. Under (a) they gain just 0.04 bit, and the rows for (a) to (c) take no credit for them. The sizing leaves out the inner proofs. Under (d) they have only 130.1 and 129.8 bits, so they need one of the smaller counts to reach 132.

The history proof grinds its own folds and one round of its front by 8 bits, except in the unique-decoding variant. With better integer parameters in the count, its 159.3 bits become the 160 of Theorem 1 in [the analysis of the inner proofs](recursive-inner-proofs.md).

Summed over all the rounds of one proof of the cycle, the errors leave at least 132.9 bits under (a), 128.7 under (d), 130.4 at the cube root and 130.7 with unique decoding.

## 4. Hiding

Mergeable proofs are handed to strangers, so they must not give away their witnesses. [The analysis of hiding](../zero-knowledge/proof-cycle-node-hiding.md) proves that the 81 kB Pool proofs are witness indistinguishable, if the prover uses true randomness. The proof rests on the zone and the pads of section 3, and makes three assumptions.

- **(Z)** No constraint reads the zone.
- **(S)** The program of a recursive step has the structure described on that page.
- **(C)** A program whose assertions pass writes a satisfying table, and provers compute as specified.

That proof treats the masked row $f_1=f+\lambda_3G$ as if it were sent in full, so it hardly matters what later levels do with that row. What needs care is room. Each column opened at level 0 uses up one position of the zone, and so does each pad. The original zone has 256 positions, but those from 64 on are set aside for the pads and other masks. The Johnson and cube-root Pools open 55 and 63 columns, which fit below that. The unique-decoding Pool opens 145, and needs a larger zone.

The prover is that of the analysis of hiding, at the new shape. It draws $G$ uniformly on all $k_0$ positions and one salt for each of the $n_0$ columns. Its *tail*, the rounds after $\lambda_3$, now consists of the steps $`\mathbf{O}_l`$ and $\mathbf{P}$. The tail commits without salts and takes the least nonces. The prover's test T5 stops the attempt if one of the tail's $b+2$ sum rounds draws 0 or 1, or if one of the three searches for $\mathsf{g}$ zero bits fails $2^{\mathsf{g}+8}$ times.

**Proposition B (hiding).** Take a Pool shape with three levels, $R=52$, $\kappa_0=6$, $b\le21$, $k_0>512$ and no ground folds. Assume (Z), (S) and (C) for the variant in question, and uniform randomness. Suppose that either

- (i) $t_0\le64$, with the original zone; or
- (ii) $t_0\le320$, with a zone of 512 positions, (Z) on its 128 blocks, the masks of positions 64–96 moved to 320–352, and each pad moved from $p$ to $256+p$.

Then Lemmas 5 and 8, Theorem 6, Proposition 7(a) and Theorem 9 of the analysis of hiding hold, with $2b+116$ padded elements, $t_0$ opened columns and $n_0$ digests. In particular, an adversary who sees $Q$ attempts at a proof tells two witnesses apart with advantage at most $\sqrt{2Q(n_0+1)2^{-256}}$. For uniform challenges, T1 to T4 stop an attempt with probability below $81/q$, and T5 with probability below $2(b+2)/q+3\exp(-256)$.

*Proof.* Put $o=0$ in case (i) and $o=256$ in case (ii), so that the zone is the positions below $o+256$. We use that page's notation, and its Lemmas 1 to 4, which do not depend on the shape.

*Room.* Round N2 has $b+8$ eq rounds, so the padded elements number $63+2(b+8)+2+6+16+1+12=2b+116$. Those of N1 take the positions $o+128$ to $o+190$. The others take $o+97$ to $o+127$, and $o+191$ to $o+212+2b$, which lies in the zone because $b\le21$. So the zone holds four disjoint sets of positions: those below $t_0\le o+64$, those from $o+64$ to $o+95$, the position $o+96$, and the pads.

*Lemma 5.* The computation of $c$ uses the number of blocks only as the number of rounds in N2. On the zone, $\xi_u$ and $\mathsf{b}(u)$ are zero by definition. So is $\Gamma$, by (Z) and because the public words lie in block $`u_{*}`$. The weights $\mathsf{m}$ lie on the eight blocks from $16+o/4$, which are the positions $o+64$ to $o+95$. The extra word of L2 is word 168 of block $24+o/4$, in row 42 at position $o+96$. So on the zone $\mathsf{W}$ is zero outside $o+64$ to $o+96$, we have $`\mathsf{W}'[o+96]=\lambda_2\,\mathrm{eq}(\vartheta,42)`$, and $\mathsf{G}$ is zero outside the pads.

*Theorem 6.* Take the zone and $f_1$ as the independent variables, and apply Lemma 1 to the same five sets of values in the same order. Their masks are $f_1$, the positions $o+64$ to $o+95$, the rows below 16 at $o+96$, the rows below 16 at each pad, and the positions below $t_0$. Tests T3 and T4 concern the same challenges as before, and give the first four sets. For the last, the $t_0$ points are distinct, since they lie in different strata. A nonzero combination of $`X_0,\ldots,X_{t_0-1}`$ has degree below $t_0$, so the matrix $`(X_p(\omega_j))_{p,j<t_0}`$ is invertible. No value reads a later mask. The true values read the zone only at $o+64$ to $o+96$, apart from N3, which reads the pads of N4. A padded element adds only $f$ at its own position. So nothing before the last set reads a position below $t_0$.

The rest of the view comes from the tail. Each later oracle, sample, round polynomial and opened column, and the clear row, is computed from $f_1$, $`\mathsf{W}_1`$ and the challenges, and so adds nothing.

*Proposition 7.* Part (a) needs the same two facts: the new T5 depends only on $f_1$, the challenges and the strategy, and no search comes before $\lambda_3$, as the folds are not ground. The bad values for T1 to T4 are those counted there. They concern $z$, $\rho$, the $\lambda_i$, $\ell$, $`y_{8..10}`$ and the six entries of $\vartheta$, none of which depends on $b$. For T5, each sum round has two, and a search fails with probability at most $(1-2^{-\mathsf{g}})^{2^{\mathsf{g}+8}}<\exp(-256)$.

*Lemma 8 and Theorem 9.* Lemma 8 holds for any number of rounds in the fold, with one pad for each. A column still has 55 words, and position 0 is a mask in every row and in $G$. So each of the $n_0$ digests costs $2^{-256}$ in relative entropy, by Lemma 3, and the accumulator's point costs the same. The chain rule and Pinsker's inequality give the bound as before. ∎

Corollary 10 and Theorems 11 to 13 of that page use the shape only through these results, and so carry over under their own hypotheses. The Lean for hiding is written for the 81 kB shape, and Proposition B is argued on paper. The tests and the check of circuit files that support (Z), (S) and (C) on that page also cover the 81 kB circuits alone. At every radius, the program that lays out the circuits does refuse a constraint that reads the zone.

A recursive step makes at most $Q=8$ attempts. [The bound](../../code/short-proofs/self-verifying-proof-coding/shapes.out) is then about $2^{-116.6}$ at the Johnson radius, $2^{-116.0}$ at the cube root and $2^{-116.9}$ with unique decoding, against $2^{-116.7}$ for the 81 kB variant. Over $2^{40}$ steps each exponent rises by 20. These figures are for true randomness. An attempt draws 29.5, 66.8 and 20.5 MB of it, against 25.7 MB, nearly all in the salts of 64 bytes per column. A prover that expands a seed, as the one timed in section 5 does, hides computationally, under the hypotheses of Theorem 11 there. The terms for the seed in that theorem have no figure. If the prover's random strings repeat, it shows whether the input repeated too.

Two small things change. The 81 kB prover aborts with probability about $2^{-64}$ on one challenge of its last level, and that abort disappears. On the other hand, the Johnson Seal has 15 free nonces in place of two, which gives its maker more bits with which to mark it.

## 5. What each radius costs

In a self-verifying proof, extra columns cost twice. They lengthen the proof, and they add hash calls to the verifier. A merge circuit holds two verifiers, so it grows, and its proof lengthens again. The scripts [search.py](../../code/short-proofs/self-verifying-proof-coding/search.py) and [closing.py](../../code/short-proofs/self-verifying-proof-coding/closing.py) look for shapes at which this loop closes, and Appendix A lists the ones that we chose. [shapes.py](../../code/short-proofs/self-verifying-proof-coding/shapes.py) counts their bytes and calls, and the blocks that each table has left after its children's verifiers. [The inner proofs' sizes](../../code/short-proofs/recursive-inner-proofs/sizes.py) are counted in the same way. [Our prover](../../code/shared/recursive-proof) runs at each radius. All sixteen circuits [fit and prove](../../code/systems/build-timings), and the proofs' lengths and [the verifier's calls](../../code/recursion/self-verifying-proof-format/variants.out) are those of the table.

| Variant | Pool, kB | Seal, kB | Hash calls to verify Pool | Proofs in a wide merge | History, kB | Service, kB |
|---|--:|--:|--:|--:|--:|--:|
| 81 kB | 80.9 | 59.8 | 1,800 | 64 | 168 | 133 |
| Johnson | 104.2 | 65.6 | 2,487 | 64 | 168 | 133 |
| Cube root | 127.9 | 107.5 | 3,094 | 32 | 227 | 173 |
| Unique decoding | 269.7 | 212.1 | 6,255 | 16 | 354 | 297 |

The last row's inner proofs are sized for 132 bits. To give them the 160 and 140 bits of the row above takes 422 and 311 kB, and leaves the Pool proof as it is. The 160 bits need the smaller count of Lemma 5, $E=sn$.

### Time

A wallet proves a payment in two steps, one before the user approves it and one after. To *close* a block, the block prover rerandomizes the merged proof and then proves the Seal. [We timed](../../code/systems/build-timings) the four variants on one core of a Xeon Platinum 8488C, in a warm process, for a payment from new notes. The column for merging gives the time per payment to take 500 payments to a block proof through the wide circuits, and [a table](../../code/short-proofs/self-verifying-proof-coding/times.out) sets the variants side by side.

| Variant | Before approval, s | After approval, s | Merge, ms | Close, s | Verify, ms |
|---|--:|--:|--:|--:|--:|
| 81 kB | 0.33 | 0.33 | 23 | 0.60 | 9 |
| Johnson | 0.40 | 0.40 | 31 | 1.65 | 9 |
| Cube root | 0.76 | 0.76 | 44 | 1.12 | 10–11 |
| Unique decoding | 0.54 | 0.56 | 82 | 0.96 | 13–14 |

So a wallet takes about 1.2 times as long at the Johnson radius, 2.3 times at the cube root, and 1.65 times with unique decoding. Closing takes about 2.8, 1.9 and 1.6 times as long, and merging 1.3, 1.9 and 3.5 times.

The times leave out [signing and the assembly of lookups](../systems/build-timings.md). The column for merging also leaves out verifying each incoming proof, which adds 9, 9, 11 and 14 ms per payment, in the order of the table. The wallet's ratios are for new notes: a payment from two ten-year-old notes [takes](../../code/short-proofs/self-verifying-proof-coding/times.out) 1.2, 1.5, 2.2 and 1.4 s. A new process that makes one payment uses about 160, 200, 240 and 330 MB of memory, and merging 500 payments up to 1.9, 2.3, 1.7 and 2.1 GB.

### Trading bytes for time

A code of lower rate needs fewer columns, but takes longer to encode and hash. So each variant is one point on a curve, and the sizes should be read with the times.

The cube-root wallet is slower than the unique-decoding one for this reason. Its first code has a million points, compared with 0.3 million, in order to open no more columns than the original zone can hide. [The search](../../code/short-proofs/self-verifying-proof-coding/closing.out), using the larger zone of Proposition B, and Lemma 5 at levels where it applies, finds mergeable proofs of 143 to 157 kB. Their modeled times are 1.5 to 1.6 times that of the 81 kB proof, while the 128 kB shape is at 2.1.

Likewise, the Johnson block proof is only 10% longer than the 81 kB variant's, but it takes much longer to make. At equal modeled time [it has 78 kB](../../code/short-proofs/self-verifying-proof-coding/search.out), which is 31% longer. Sizing the variant to source (a) in place of (d) moves its curve a little. Mergeable and block proofs then have 97 and 75 kB, each at about 1.2 times the modeled time of the 81 kB variant.

### Effects on the rest of the design

[The design's specification](../systems/recursive-design-specification.md) caps what the network will relay. A mergeable proof may have 170,000 bytes for each unit of the transaction's size, and an ordinary payment is one unit. A stranger's merge of two or more payments may have 64,000 bytes per payment. Only unique decoding exceeds these caps. Its 270 kB proof of an ordinary payment would not be relayed, and a stranger's merge fits only from five payments with a Pool proof, or four with a Seal.

A block may carry 32 block proofs, in at most $2^{21}$ bytes. That space holds 31 of them at the Johnson radius, 19 at the cube root and 9 with unique decoding. A Johnson Seal of 63,984 bytes brings back the 32nd, at about 1.4 times the modeled proving time.

We have changed only the sixteen circuits and their inner proofs. Several options of the design still rest on the polynomial-multiplier test, or on its relative, the [projected-quotient test](projected-quotient-testing.md). They are [the signer's proofs that allow signing and proving in either order](../signing/signer-proof-payments.md), [the bounded-depth variant](graded-tower-seal.md), and the [short](recursive-backend-block-proof.md) and [commit-first](commit-first-block-proof.md) block proofs.

## 6. Tests, Lean and related work

**Tests.** At each radius, [a test chain](../../code/short-proofs/self-verifying-proof-coding/proofs.out) runs on real proofs, and altered blocks are refused. We also cut a check from three circuits, and let the prover follow the weakened tables. The verifier refuses the false steps, and the steps above them carry an accumulator that fails its check. At the cube root, Lean's executable validator [gives the same verdicts](../../code/systems/recursive-machine-checks/agree-cube-root.out) as ours. [A small program](../../code/short-proofs/self-verifying-proof-coding/cube_root_check.c) confirms the two inequalities in the proof of Lemma 4(i) on every line of seven tiny cases.

**Lean.** The [Lean folder](../../lean/short-proofs/self-verifying-proof-coding) and the libraries that it imports prove Lemmas 1 and 4(i) for any linear code (`Cube.line`, `Cube.cube`), the second half of Lemma 2 in characteristic 2 (`width`), and source (b) as Fact M for any number of rows (`mutual_agree_tuples`). With grinding counted, Lean checks the arithmetic of the cube-root folds and tests at 132, 160 and 140 bits (`Cube.rows_ok`), where each count is the one that Lemma 4(i) gives (`Cube.rows_count`), and of the Johnson levels under (b) (`rowsJohnson_hold`, `rowsHistory_hold`, `rowsService_hold`). With the counts of [the analysis of folded openings](folded-tower-openings.md), it also finds 132 bits at the levels of the other two variants (`rowsCube_hold`, `rowsUnique_hold`).

Theorem A is not in Lean in this form. For Lean's own model of the verifier, `JohnsonShapes.know` gives the four Johnson shapes of Appendix A 132 bits per round, with no assumption on the code, under three range conditions on the circuit's data. It follows the route through (d), at the thresholds that the check of shapes finds: the Seal needs all 16 of its ground bits (`seal_needs_16`), and at these shapes the count of [our short proof](johnson-correlated-agreement.md) implies (d). The general form, `know_K`, has the same range conditions, assumes that the check of shapes passes (`countK`), and takes (d) for one row over every finite extension as a hypothesis. The extractor in these theorems is a relation that names one table, with no running time. Where folds are ground, the model is not proved to be the Seal's verifier, and its completeness is not proved.

The design's ledger theorem, `rec_chainP`, holds at both the Johnson radius, with the count of our short proof (`CorrAgreeCount.bad_count`), and the cube-root radius. It assumes a mechanical check of the circuits, and extraction from every proof in the recursion, the inner proofs included, as events on one log of hash calls with no probability attached. From these it concludes that the ledger is safe, barring a forgery, a hash collision or a preimage of a public constant, on one chain of a test network from genesis with constant issuance (section 8 of [the format](../recursion/self-verifying-proof-format.md)). At the cube-root radius, a compiled test [meets its hypotheses](../../code/systems/recursive-machine-checks/instance-cube-root.out) on a chain from honest provers, with no device's run listed (`chain_met`).

`know_sound` and `child_know` hold for the inner proofs at both radii, with 160 and 140 bits, under the mechanical checks in section 7 of [the inner-proof page](recursive-inner-proofs.md). The second also takes BLAKE3's cipher as ideal. At the Johnson radius, they use the thresholds of Theorem 1 from that page, or slightly lower ones at the last two levels of the service proof, instead of those from the row for (b).

The parts of the check that read the circuit files, `recAll` and `svOk`, [pass on the circuits](../../code/shared/recursive-proof/checks.out) of both variants at [the test parameters](../systems/recursive-machine-checks.md). They run as compiled programs, outside the kernel. On both variants the check skips two tests, one of the shapes (`shOk`) and one of the verifier's constraints (`txOk`), which are written for proofs that end in the polynomial-multiplier test. The theorem does not need them, because the check has other tests of the shapes and of those constraints, which work for either ending. At the cube root, `Gt.cube` shows that the check forces the condition of Lemma 4(i) at every level of the cycle, and [the theorem on the recursive design](../systems/recursive-design-theorem.md) bounds the error of one step.

**Related work.** Mutual correlated agreement comes from WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), who also price one protocol at several radii. They prove it for unique decoding and conjecture it up to the Johnson radius, and their Lemmas 4.4 and 4.10 and Corollary 4.11 are close to our Lemmas 1, 2 and 5. [Gao, Kan and Li](https://eprint.iacr.org/2024/1810) and [Zeilberger](https://eprint.iacr.org/2024/1843) prove it for all linear codes at the cube-root radius, which is also called the one-and-a-half Johnson bound. [Diamond and Posen](https://eprint.iacr.org/2023/630) derive correlated agreement for repeated folds from the case of lines, and [Angeris, Evans and Roh](https://eprint.iacr.org/2024/1399) halve their error within a third of the distance. Corollary 7.8 of Dao, Kominers and Thaler is the mutual form, which the proof of Theorem A repeats under *Undoing folds*. [Diamond and Gruen](https://eprint.iacr.org/2024/1351) show that more rows cost nothing for ordinary correlated agreement within unique decoding, and [Jo](https://eprint.iacr.org/2026/891) treats the mutual form. [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) and [Skatharoudis](https://eprint.iacr.org/2026/1367) survey the area.

The protocol's other rounds are also borrowed. The front follows [Gruen's zero check](https://eprint.iacr.org/2024/108) and [Diamond and Posen's ring switch](https://eprint.iacr.org/2024/504). Interleaving sumcheck with the folds of a code comes from BaseFold, by [Zeilberger, Chen and Fisch](https://eprint.iacr.org/2023/1705). The sample goes back to DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), and we use it as in STIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). Claims are merged as in WHIR and by [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391). Grinding in any round is analyzed in [Ben-Sasson's ethSTARK documentation](https://eprint.iacr.org/2021/582) and by [Herold et al.](https://eprint.iacr.org/2026/016) (Lemma 14 and Corollary 3).

## Appendix A. Shapes

A level is written $(\kappa,d,t,\mathsf{g})$: it has $\kappa$ folds, $t$ strata of $2^d$ points, and $\mathsf{g}$ ground bits at its test. The Johnson thresholds are those at which Lean checks source (b), and at them (a) also gives 134.0 bits. Source (d) needs [higher ones](../../code/short-proofs/self-verifying-proof-coding/shapes.out): (108,276; 15,291; 4,935) in Pool, (208,377; 48,081; 10,926) in Seal, (566,869; 30,601; 4,077) in Big and (61,931; 5,456) in Mid. For unique decoding, $`\mathsf{a}_l=\lceil(n_l+k_l)/2\rceil`$.

| Radius | Shape | $b,R,k$ | Levels | Thresholds $`\mathsf{a}_l`$ |
|---|---|---|---|---|
| Johnson | Pool | 13, 52, 168 | (6,13,55,19), (4,12,35,19), (3,12,26,17) | 105,762; 14,701; 4,707 |
| | Seal | 12, 50, 167 | (6,17,27,22), (3,16,23,18), (3,15,19,22) | 199,599; 45,706; 10,465 |
| | Big | 18, 106, 640 | (7,12,204,18), (5,10,81,16), (4,9,46,16) | 563,400; 30,217; 3,980 |
| | Mid | 14, 106, 640 | (7,11,81,17), (5,10,40,16) | 60,953; 5,301 |
| Cube root | Pool | 13, 52, 206 | (6,14,63,21), (4,13,44,18), (3,13,33,18) | 303,991; 59,813; 24,653 |
| | Seal | 12, 50, 204 | (6,14,55,21), (3,12,49,19), (3,12,36,18) | 219,676; 40,352; 16,404 |
| | Big | 17, 106, 400 | (7,11,252,20), (4,13,64,18), (5,11,44,18) | 379,254; 152,092; 14,798 |
| | Mid | 14, 106, 640 | (7,10,128,18), (5,10,55,14) | 70,596; 12,656 |
| Unique decoding | Pool | 14, 52, 405 | (6,11,145,21), (4,9,122,19), (3,5,131,19) | |
| | Seal | 13, 50, 401 | (6,12,118,23), (3,9,119,22), (3,5,130,20) | |
| | Big | 17, 106, 424 | (7,11,239,20), (5,9,131,20), (4,5,132,19) | |
| | Mid | 14, 106, 384 | (7,10,148,17), (4,7,135,14), (2,4,151,14) | |

The inner proofs keep [their fronts](recursive-inner-proofs.md) at every radius, and that page gives their thresholds. Their levels are written $(d,t,\mathsf{g})$.

| Proof | Radius | Dimensions | Levels |
|---|---|---|---|
| History | Johnson | 106,496; 8,192; 512 | (16,56,19), (16,36,16), (16,25,17) |
| | Cube root | 106,496; 8,192; 512 | (16,76,20), (15,55,18), (13,46,15) |
| | Unique decoding | 106,496; 8,192; 1,024 | (13,132,18), (10,127,17), (8,121,17) |
| Service | Johnson | 30,720; 2,048; 128 | (15,45,20), (14,32,16), (13,24,18) |
| | Cube root | 30,720; 2,048; 128 | (15,61,19), (14,44,16), (13,34,15) |
| | Unique decoding | 30,720; 2,048 | (12,125,18), (7,137,17) |

## Appendix B. Lemma 4(ii): generators of any dimension

Lemma 4(i) combines two words and averages over three challenges. To combine $r$ words at once, we average over $r+1$. Treating separately the few tuples of codewords that have large agreement also lowers the leading term. The result is a theorem of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) (Theorem 6.1), which we prove here in our notation. Our supplements on [the flat ledger](../systems/flat-ledger-theorems-details.md) and on [quantum ledger reductions](../quantum-proofs/quantum-ledger-reductions-set.md) use its count for lines.

Letters are local to this appendix. Let $\Sigma$ be a vector space over a field $\mathbb{F}$, and $C\subseteq\Sigma^n$ an $\mathbb{F}$-linear code in which distinct codewords agree on at most $\varrho n$ positions, with $`0\le\varrho<1`$. An interleaved code is such a code, with the $\varrho$ of its rows. A word *fits* on $T\subseteq[n]$ if it agrees on $T$ with a codeword.

Let $S$ be a finite set of *seeds*, and let $r\ge2$. An *MDS generator of dimension $r$* is a map $G:S\to\mathbb{F}^r$ that takes any $r$ distinct seeds to linearly independent vectors. For $r=2$, the maps $y\mapsto(1,y)$ and $y\mapsto(1+y,y)$ are examples. For $U=(u_1,\ldots,u_r)\in(\Sigma^n)^r$, put $`G(x)U=\sum_jG(x)_ju_j`$. A seed $x$ is *bad at agreement* $\alpha$ if there is a set $T$ with $|T|\ge\alpha n$ on which $G(x)U$ fits and some $u_j$ does not.

**Lemma 4(ii) (MDS generators).** Let $G$ be such a generator, let $`0<\mathsf{h}<1-\varrho`$, and put $\varkappa=\varrho+\mathsf{h}$, $a=\varkappa^{1/(r+1)}$ and $b=\varkappa^{1/r}$. For every $U$ and every $\alpha\ge a$, the number of seeds that are bad at agreement $\alpha$ is at most

```math
\frac{(r-1)\,n\,(1-b)}{\mathsf{h}}+\frac{2(r-1)}{\mathsf{h}\,(a-b)}.
```

For $r=2$ this is $n(1-\sqrt{\varkappa})/\mathsf{h}+2/(\mathsf{h}(\varkappa^{1/3}-\sqrt{\varkappa}))$, up to radius $1-\varkappa^{1/3}$.

*Proof.* A seed that is bad at $\alpha$ is bad at $a$, so take $\alpha=a$. Since $`\varkappa<1`$ and $r\ge2$, we have $a>b$ and $b^2\ge\varkappa$. With $t=b/a$, we also have $(r+1)(a-b)=(r+1)t^r(1-t)\le1-t^{r+1}\le1$.

For each bad $x$, fix a set $T$ as in the definition and a codeword $c_x$ that agrees with $G(x)U$ on it. Let $T_x\supseteq T$ be the set of all positions where the two agree. Then $|T_x|\ge an$, and some $u_j$ does not fit on $T_x$.

Tuples of codewords now play the part of lines. For $V=(v_1,\ldots,v_r)\in C^r$, let $A(V)$ be the set of positions where $u_j$ and $v_j$ agree for all $j$. Say that a bad $x$ *belongs to* $V$ if $c_x=G(x)V$. Call $V$ *large* if $|A(V)|\ge bn$, and *small* otherwise.

*The seeds of one tuple.* Let $x$ belong to $V$. Then $A(V)\subseteq T_x$, and the inclusion is strict because every $u_j$ fits on $A(V)$. A position $i\notin A(V)$ lies in $T_x$ only if $G(x)$ maps the nonzero column $`(u_j[i]-v_j[i])_j\in\Sigma^r`$ to $0$. At most $r-1$ seeds do so, since $r$ distinct seeds give an invertible matrix over $\mathbb{F}$, which acts injectively on $\Sigma^r$. Hence

```math
\sum_{x\text{ belongs to }V}|T_x\setminus A(V)|\le(r-1)(n-|A(V)|).
```

If $V$ is large, each term is at least $1$, so at most $(r-1)n(1-b)$ seeds belong to $V$. If $V$ is small, each term exceeds $(a-b)n$, so at most $(r-1)/(a-b)$ seeds belong to $V$.

*There are few large tuples.* Take $m\ge1$ distinct large tuples, with sets $A_1,\ldots,A_m$, and let $d_i$ count the sets that contain position $i$. Two distinct tuples differ in some $v_j$, so $|A_k\cap A_l|\le\varrho n$ for $k\ne l$. By Cauchy–Schwarz,

```math
\frac{(mbn)^2}{n}\le\frac{1}{n}\Big(\sum_id_i\Big)^2\le\sum_id_i^2=\sum_{k,l}|A_k\cap A_l|\le mn+m^2\varrho n.
```

So $m\le1/(b^2-\varrho)\le1/\mathsf{h}$, and the lemma's first term bounds the seeds that belong to some large tuple.

*The other seeds.* Let $B$ be the set of bad seeds that belong to no large tuple. Suppose that $N=|B|$ exceeds the second term, which is at least $2(r-1)(r+1)/\mathsf{h}$. We will find a small tuple with too many seeds.

Draw $`x_1,\ldots,x_{r+1}`$ uniformly and independently from $B$, and put $`Z=|T_{x_1}\cap\ldots\cap T_{x_{r+1}}|/n\in[0,1]`$. The probabilities $p_i=\Pr_x[i\in T_x]$ have mean at least $a$, so convexity gives

```math
\mathbb{E}Z=\frac{1}{n}\sum_ip_i^{r+1}\ge a^{r+1}=\varrho+\mathsf{h}.
```

Also $\mathbb{E}Z\le\varrho+\Pr[Z>\varrho]$, so $\Pr[Z>\varrho]\ge\mathsf{h}$. The seeds $x_1,\ldots,x_r$ fail to be distinct with probability at most $`\binom{r}{2}/N<\mathsf{h}/2`$. So with probability above $\mathsf{h}/2$, they are distinct and $Z>\varrho$. We can therefore fix distinct $x_1,\ldots,x_r\in B$ such that, with $`I=T_{x_1}\cap\ldots\cap T_{x_r}`$, more than $\mathsf{h}N/2$ seeds $x\in B$ have $|I\cap T_x|>\varrho n$.

Let $M$ be the invertible matrix with rows $G(x_k)$, and put $`V=M^{-1}(c_{x_1},\ldots,c_{x_r})\in C^r`$. Then $x_1$ belongs to $V$, so $V$ is small. On $I$ we have $MU=MV$, so $I\subseteq A(V)$. For each of the seeds $x$ above, the codewords $c_x$ and $G(x)V$ both agree with $G(x)U$ on $I\cap T_x$, so they are equal and $x$ belongs to $V$. Thus more than $\mathsf{h}N/2>(r-1)/(a-b)$ seeds belong to a small tuple, which is a contradiction. ∎
