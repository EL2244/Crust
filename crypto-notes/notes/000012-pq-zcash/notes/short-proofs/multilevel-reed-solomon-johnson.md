# Beyond the Johnson radius by naming the response

This page continues [our multi-level proofs with one small-field row per level](multilevel-reed-solomon-rows.md), which we call the main page. There a proof is a *tower* of levels. Each level commits to a table whose rows are polynomials of degree below $k$, evaluated at $n$ points, and hands a smaller table down to the next. Most of the proof's bytes answer *queries*, in which the verifier opens a random column. If a cheating prover passes on fewer than $A$ columns, a query is worth $\log_2(n/A)$ bits. Above its last level, the main page gets $A$ down to about $\sqrt{kn}$, the Johnson radius. Can we go further?

The last level already does. It uses [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), in which the prover multiplies the rows by random polynomials and sends the sum, the *response*, in the clear. At the top of a tower, that response could fill a megabyte. We show that it is enough to send a *name* for it: a linear hash, which the next level checks (Theorem 6). Every level can then use the test, in any characteristic, and at the sizes that we price $A$ is only $1.25k$ to $2.5k$. The proofs cover classical attackers.

The gain in bytes is modest, and the verifier is no longer succinct. In a cost model, the proof that opens a commitment is 3 to 16% smaller than with the best of the main page's levels, and 1 to 11% smaller than the best of our towers with no named level. For one table of $2^{29.6}$ bits it falls from 92.7 to 82.1 kB, while the challenges that the verifier must expand grow from 0.02 to 15.7 MB. In the costliest case they reach 130 MB. The protocol is implemented at toy size.

## 1. The idea and the setting

The obvious way to avoid sending the response $g$ is to put it in the next table. But that table also carries the claim being proved, so it can be committed only after the challenges that examine the claim. The prover could then choose $g$ with those challenges in view.

That freedom matters. Suppose that a cheating prover fills four disjoint sets of $A$ columns from four different tables. Each table has a response that passes on its own set. If the prover may choose among them after seeing the challenges, it gets four tries at a false claim.

With four candidates the cure is easy. Before the claim is examined, ask for the value of $g$ at one random point of a large field. The four responses almost surely differ there, so the answer fits at most one. The answer is also a linear equation on the coefficients of $g$, and the next level is already proving linear equations about its table. It simply takes on one more.

Beyond the Johnson radius, our bound on the number of candidates is exponential in $k$. Our names therefore take several bits for each coefficient of $g$, against 32 for the coefficient itself. At [one of our levels](../../code/short-proofs/multilevel-reed-solomon-rows/prices/parameter_towers.out), with $k=5632$, the response takes 26.7 kB and its name takes 4.4 kB.

### The test

We use the main page's notation, except where a letter is defined afresh, and continue its numbering. Facts 1 to 3, Lemmas 1 to 4, Theorems 1 to 5 and Propositions 1 and 2 are found there. The committed rows $U_1,\ldots,U_w$ take values in a small field $B$, and are honestly the values of polynomials $f_i$. The large field $F$ has degree $c$ over $B$.

The test is a little more general here. The *multipliers* $z_i$ are polynomials of degree below $e$ over a field $K$, where $B\subseteq K\subseteq F$, and now $Q=|K|$. A response has degree below $N=k+e-1$, and the honest one is $z\cdot f=\sum z_if_i$. There are $s$ repetitions, with multipliers $z^{(a)}$ and responses $g^{(a)}$. We write $g$ for all $s$ together, and call that the response too. Then $S(g)$ is the set of points where every $g^{(a)}$ agrees with, or *fits*, $z^{(a)}\cdot U$. Subsets of an $S(g)$ are *consistent*. The *offset*, a fixed word that may be added to $z\cdot U$, is zero unless we say otherwise.

The test shows that the rows are fractions, rather than polynomials. A *denominator of excess* $\nu$ on $S$ is a nonzero $D\in B[X]$ of degree at most $\nu$ such that $DU_i=P_i$ on $S$, for polynomials $P_i$ of degree below $k+\nu$. The *rank* of $S$ is the number of independent linear conditions that its consistency imposes on one repetition's multipliers.

The largest excess that we tolerate is $r$, which need no longer be $e-1$. We assume throughout that $0\le r\le 2e-2$ and $A\ge k+e+r$, and put

```math
\rho=r+1,\qquad\mathsf{b}(d,\nu)=\binom{n}{d+\nu}\Big/\binom{A-\nu}{d},\qquad\mathsf{p}(\nu)=Q^{-s\nu}.
```

**Fact 4 (the test).** Let $z$ be uniform. There is a set of *bad* $z$, of probability at most

```math
\epsilon_1=\mathsf{b}(N,\rho)\,\mathsf{p}(\rho)+\sum_{i=0}^{r-e}\mathsf{b}(k+i,2i+1)\,\mathsf{p}(e+i),
```

outside which the following holds. Each consistent set of $A$ or more points has rank $\nu\le r$ and a denominator of excess $\nu$, and all its denominators of excess $r$ give the same fractions $P_i/D$. If $`r<e`$, any offset is allowed.

This refines Theorem 1G of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md), and comes from its proof with one group. Call $z$ bad if a consistent set of $A$ or more points has rank at least $\rho$ (Step 1 there), or has $`\ell_{e-1}=1`$ in the terms of Lemma 5 there (Step 3). For any other $z$, Lemma 5(iii) gives a denominator of excess $\nu$, and Step 2 gives uniqueness.

### How many candidates there are

Call a response *live* if $|S(g)|\ge A$. Two responses agree on fewer than $N$ points, so at most $\mathcal{J}(A,N)$ are live. Here the *list bound* $\mathcal{J}(a,a')$ is the largest number of sets of at least $a$ of the $n$ points, any two of which share fewer than $a'$, and is $\infty$ for $`a<a'`$. Our figures for it use the upper bound in Section 2 of the main page.

On average we can do better, because fractions that are not polynomials give a response only when their poles cancel. The *type* of a live response is the least excess of a denominator on $S(g)$. Lemma 2 bounds the expected number of live responses of type $\nu\le r$, counting none when $z$ is bad, by

```math
\bar{\mathcal{N}}_{\nu}=\mathsf{p}(\nu)\min\Big(\mathsf{b}(N,\nu),\ \sum_{d+j=\nu}\binom{n}{j}\mathcal{J}(A-j,k+2d)\Big).
```

Its proof carries over for zero offset, with $m=1$, $M=0$ and $\delta=0$. It uses Fact 1 and $A\ge N+r$, and Fact 4 supplies the uniqueness of the fractions, since $k+2r$ may exceed $A$.

At our sizes the first term, $`\bar{\mathcal{N}}_0\le\mathcal{J}(A,k)`$, is nearly the whole sum. We [compute](../../code/short-proofs/multilevel-reed-solomon-johnson/live_responses.cpp) the bounds at twelve of our levels, with $Q=2^{32}$, rates $k/n$ above $2^{-11}$, and $A$ from $1.25k$ to $2.5k$. The other terms add less than 0.05 bit, and $\mathcal{J}(A,k)$ has 14 to 33% fewer bits than $\mathcal{J}(A,N)$.

Fact 4 covers all live responses at once, so the name need only single out one of them.

## 2. A hash that names

Suppose that there are $\mathcal{M}$ candidates. A union bound over all pairs asks for a hash of about $2\log_2\mathcal{M}$ bits. We can nearly halve that by naming in two stages. The first hash may have collisions, as long as the candidates that collide lie in an affine space of small dimension. Such a space holds few live responses, and a few values at random points tell them apart.

The first hash has thousands of outputs, so it must also be much faster than a random matrix. Here is its simplest form. Evaluate $g$ at many points, multiply each value by a random field element, and output $\tau_1$ Reed–Solomon parity checks of the result. With enough points, a nonzero $g$ is nonzero at $\tau_1$ of them. Those products are uniform and independent, and they make the checks uniform too.

To treat $\beta$ independent polynomials at once, we add up $\beta$ such hashes, each of a differently scaled copy of $g$. Read the $s$ parts of $g$ as one polynomial of degree below $\bar{N}=sN$. Fix a basis $(X_i)$ of $K[X]$ with $\deg X_i=i$, and distinct $\varsigma_i\in K$ for $`i<\bar{N}`$. The scaling is the linear map $\Gamma X_i=\varsigma_iX_i$. For example, monomials and $\varsigma_i=\varsigma^i$, for a $\varsigma$ of order at least $\bar{N}$, give $\Gamma g=g(\varsigma X)$.

Fix integers $\beta,\tau_1\ge 1$ and a set $\mathcal{P}\subseteq K$ of at least $\bar{N}+\tau_1-1$ points, which needs $Q$ to be that large. A key $\mathcal{K}\in K^{\beta\times\mathcal{P}}$ defines the hash

```math
\mathcal{H}_{\mathcal{K}}(g)_j=\sum_{x\in\mathcal{P}}X_j(x)\sum_{i<\beta}\mathcal{K}_{i,x}\,(\Gamma^ig)(x),\qquad j<\tau_1.
```

It costs $\beta$ transforms from coefficients to values, and one transposed transform.

**Lemma 5 (a hash that keeps rank).** Let $`V_1,\ldots,V_{\beta}\in K[X]_{<\bar{N}}`$ be linearly independent. Under a uniform key, their hashes form a uniform element of $K^{\tau_1\times\beta}$.

*Proof.* The hashes are linear in the key, so it suffices that no nonzero functional kills them for every key. Write a functional as a tuple of polynomials $`P_a\in K[X]_{<\tau_1}`$, where the coefficient of $X_j$ in $P_a$ weighs output $j$ of $V_a$. It kills the hashes exactly when $\sum_aP_a\Gamma^iV_a$ vanishes on $\mathcal{P}$ for each $`i<\beta`$. These polynomials have degree below $|\mathcal{P}|$, so they then vanish identically.

It remains to show that $\det(\Gamma^iV_a)\ne 0$. Change the basis of their span so that the $V_a$ have distinct degrees $i_a$. The top coefficient of the determinant is then a nonzero multiple of the Vandermonde determinant $`\det(\varsigma_{i_a}^i)`$. ∎

**Lemma 6 (naming).** Fix $z$ and a set of at most $\mathcal{M}$ live responses.

- (i) Except with probability $\binom{\mathcal{M}}{\beta+1}Q^{-\tau_1\beta}$ over the key, the members that share any one hash value lie in an affine space of dimension below $\beta$.
- (ii) Such a space holds at most $`\mathcal{M}_2=\big\lfloor\big(\frac{n-N+1}{A-N+1}\big)^{\beta-1}\big\rfloor`$ live responses.
- (iii) For uniform $\chi\in F^{\tau_2}$, the values $g(\chi)$ tell these apart, except with probability $`\binom{\mathcal{M}_2}{2}(\bar{N}/|F|)^{\tau_2}`$.

*Proof.* (i) Otherwise some $\beta+1$ members give $\beta$ independent differences that all hash to zero. Apply Lemma 5 and a union bound.

(ii) We show that each dimension multiplies the bound by $(n-N+1)/(A-N+1)$. In a space of positive dimension, let $`j<N`$ be the number of points on which all members agree. A live member fits at least $A-j$ of the other $n-j$ points, and the members that fit any one of these lie in a smaller space. So the count is at most $(n-j)/(A-j)$ times the bound for one dimension less, and this ratio grows with $j$.

(iii) The difference of two responses has fewer than $\bar{N}$ roots. ∎

By (i), the hash needs about $(1+1/\beta)\log_2\mathcal{M}$ bits. A larger $\beta$ thus shortens it, at the cost of more transforms and a longer key. [Our priced levels](../../code/short-proofs/multilevel-reed-solomon-rows/prices/towers.txt) take $\beta$ from 1 to 32, and their names have [1.06 to 2.0 times](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) as many bits as the bound on $\mathcal{J}(A,k)$.

## 3. The named level

A named level hands down two rows. The response $g$ carries the test, and a second combination $G$ carries the claim. After the prover has committed to $U$, the level runs as follows.

1. The verifier draws $z$ and $\mathcal{K}$. The prover computes $g=z\cdot f$ and sends $`\pi_1=\mathcal{H}_{\mathcal{K}}(g)`$.
2. The verifier draws $\chi$, and the prover sends $\pi_2=g(\chi)$. The pair $(\pi_1,\pi_2)$ is the name.
3. As on the main page, a protocol $\Pi$ reduces the claim to one about a short polynomial $h$. The prover sends $h$, and the verifier draws a point $\zeta$ at which to check it. This fixes multipliers $M_i\in B[X]$, and turns the claim into one linear equation on $G=M\cdot f$. The main page's late challenge is not needed.
4. The next level commits to the coordinates over $B$ of $g$ and $G$, which are its *cells*. It proves that they meet the claim's equation and the *naming equations* $`\mathcal{H}_{\mathcal{K}}(g)=\pi_1`$ and $g(\chi)=\pi_2$. It also proves that $t$ random points $x$ *pass*, meaning that $x\in S(g)$ and $G(x)=M\cdot U(x)$.

The row $G$ has degree below $k_2=k+(c-1)\mu$, where $\mu$, the number of components into which $\Pi$ splits a row, is small beside $k$. With $K=B$ and $s=1$, our priced levels hand down [$2.15k$ to $2.56k$](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) cells. An ordinary *fold*, a random combination of the rows with coefficients in $F$, would take $ck=4k$.

Put $\Theta=\max(A,k_2+r)-1$. The cells *survive* if they meet the naming equations and more than $\Theta$ of the $n$ points pass. They are *valid* if they also meet the claim's equation.

Theorem 1 makes a tower round-by-round knowledge sound if the claim protocols are sound and each level has the *list property*. This says that, unless a challenge is bad, a list $\Lambda$ of at most $\mathcal{L}$ tuples of fractions is fixed before $\Pi$, and every survivor has $G=M\cdot\varphi$ for a $\varphi\in\Lambda$ that the extractor can find. The fractions' *height* $\bar{r}$ measures how far they are from polynomials of degree below $k$, and $`\epsilon_{\zeta}`$ is the property's own error at $\zeta$.

**Theorem 6 (a name leaves a list of one).** Let $z$, $\mathcal{K}$ and $\chi$ be uniform, and fix an integer $\mathcal{M}\ge 1$. The named level has the list property with $\mathcal{L}=1$, $\bar{r}=r$ and $`\epsilon_{\zeta}=0`$. The error at $(z,\mathcal{K})$ is

```math
\epsilon_1+\sum_{\nu\le r}\frac{\bar{\mathcal{N}}_{\nu}}{\mathcal{M}}+\binom{\mathcal{M}}{\beta+1}Q^{-\tau_1\beta},
```

and the error at $\chi$ is that of Lemma 6(iii). For $\mathcal{M}=\mathcal{J}(A,N)$ the middle term drops. With that choice and $`r<e`$, each repetition may have an offset $`U_0^{(a)}:\mathcal{D}\to K`$, committed with $U$, and $S(g)$ is then the set where $`g^{(a)}=U_0^{(a)}+z^{(a)}\cdot U`$ for all $a$.

*Proof.* Call $(z,\mathcal{K})$ bad if $z$ is bad, or more than $\mathcal{M}$ responses are live, or Lemma 6(i) fails for the live responses. These give the three terms, the second by Markov's inequality. Once $\pi_1$ is sent, call $\chi$ bad if it fails to tell apart the live responses with that hash.

Outside the bad sets, at most one live response $`g^{*}`$ has the name $(\pi_1,\pi_2)$. If there is one, let $\Lambda$ hold the fractions $\varphi=P/D$ that Fact 4 gives on $`S(g^{*})`$. A survivor's $g$ is live and has that name, so $`g=g^{*}`$, and solving the linear system $DU=P$ on $S(g)$ finds $\varphi$. The polynomial $DG-M\cdot P$ has degree below $k_2+r$ and vanishes at the passing points. So it is zero, and $G=M\cdot\varphi$. ∎

The name and the next table both depend on $g$, so a hiding proof has to mask it. For $K=B$ and $s=1$, Proposition 2 does this with two random rows, reading $e-1$ for the $r$ in its hypotheses. It reduces hiding from an honest verifier to hiding of the *plain view*, which shows an ordinary fold. Whether that view hides depends on the outer protocol and its masks, and is not settled here (Section 7 of the main page).

### Long names

At our levels, the bound on $\log_2\mathcal{J}(A,k)$ is [between $1.5k$ and $9.3k$](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out). At the top of a large tower, even the name is too long to send: in our example with $2^{29.6}$ bits it takes 147 kB.

So we name the name. The prover encodes $\pi_1$ as a small second table, commits to it, and sends only a hash of it. This table needs no proximity test of its own. Its correct contents are a linear function of the next level's cells, so each opened column just gives that level more equations to prove. In the example, all of this takes 9.6 kB.

Write a hash value as $\tilde{w}$ rows over $B$ of degree below $\tilde{k}$, with any spare coefficients zero. Its *oracle* $\tilde{U}$ holds these rows' values at $\tilde{n}$ points of $B$. Fix a threshold $\tilde{A}$ with $\tilde{k}\le\tilde{A}\le\tilde{n}$. Let $\tilde{\mathcal{H}}$ be a random $B$-linear map that sends any $\tilde{\beta}$ independent hash values all to zero with probability at most $\tilde{\eta}$.

Lemma 5 over $B$ supplies such a map with $\tilde{\tau}$ outputs and $`\tilde{\eta}=|B|^{-\tilde{\tau}\tilde{\beta}}`$, if $|B|\ge\tilde{w}\tilde{k}+\tilde{\tau}-1$. For $\tilde{\beta}=1$ there is also one with a shorter key, which works column by column. To get $\tilde{\tau}$ outputs, take $\tilde{k}+\tilde{\tau}-1$ points $x$, and weigh the value of row $i$ at $x$ by $\xi_x\alpha_x^{i-1}$, for uniform $\xi_x,\alpha_x\in F$. Sum each column, and take parity checks as before. A nonzero input is nonzero in $\tilde{\tau}$ columns, and the sum of each is uniform unless $\alpha_x$ is one of fewer than $\tilde{w}$ roots. So $\tilde{\eta}=(\tilde{w}/|F|)^{\tilde{\tau}}$.

In step 1 the prover now commits to $\tilde{U}$ instead of sending $\pi_1$. The verifier then draws $\tilde{\mathcal{H}}$, and the prover sends $\tilde{\pi}=\tilde{\mathcal{H}}(\pi_1)$, all before $\chi$. After the next level's commitment and naming, its claim protocol $\Pi^{+}$ draws $\tilde{t}$ independent uniform columns of $\tilde{U}$ along with the $t$ of $U$, and adds their equations. The number $l$ in the error of the merge now counts these and the equations of $\tilde{\pi}$. A survivor must pass as before and meet the equations of $\tilde{\pi}$ and $\pi_2$, and its $`\mathcal{H}_{\mathcal{K}}(g)`$ must fit $\tilde{U}$ on $\tilde{A}$ points.

**Proposition 3 (long names).** Theorems 1, 5 and 6 hold for this level, with three changes.

- The challenge $\tilde{\mathcal{H}}$ has error $\binom{\tilde{\mathcal{M}}}{\tilde{\beta}+1}\tilde{\eta}$, where $\tilde{\mathcal{M}}=\big\lfloor\binom{\tilde{n}}{\tilde{k}}/\binom{\tilde{A}}{\tilde{k}}\big\rfloor$.
- In the error at $\chi$, $`\mathcal{M}_2\big(\frac{\tilde{n}-\tilde{k}+1}{\tilde{A}-\tilde{k}+1}\big)^{\tilde{\beta}-1}`$ replaces $`\mathcal{M}_2`$.
- The error $q(\Theta)$ of the queries becomes $\max\big(q(\Theta),((\tilde{A}-1)/\tilde{n})^{\tilde{t}}\big)$.

*Proof.* Distinct hash values agree on fewer than $\tilde{k}$ columns. Counting sets of $\tilde{k}$ columns shows that at most $\tilde{\mathcal{M}}$ values fit $\tilde{U}$ on $\tilde{A}$ points. Apply the proof of Lemma 6(i) and (ii) to these values. Each that matches $\tilde{\pi}$ is the hash of at most $`\mathcal{M}_2`$ live responses, and $\chi$ must tell all of those apart. Finally, an invalid next table either fails an equation that involves no query, or passes on few points of one of the two oracles. For Theorem 5, the root of $\tilde{U}$ is the only root in its message, the bad sets from $\tilde{\mathcal{H}}$ on read $\tilde{U}$ at that query, and the maximum stands in for $q(\Theta)$. ∎

Some priced levels use a variant, in which a fresh key of Lemma 5 hashes $g$ itself in place of $\pi_1$. At most $`\mathcal{M}_2\tilde{\mathcal{M}}`$ live responses have a first hash that fits $\tilde{U}$ on $\tilde{A}$ points, and Lemma 6 applies to those. With the same $\beta$ and $\tau'$ outputs, the fresh key has error $`\binom{\mathcal{M}_2\tilde{\mathcal{M}}}{\beta+1}Q^{-\tau'\beta}`$, the error at $\chi$ is that of Lemma 6(iii), and the error of the queries is that of Proposition 3.

## 4. Product multipliers

To compute $z\cdot f$, the prover must transform each of the $w$ multipliers. These transforms have length about $k$, against $n$ for encoding the rows, so they matter at high rates. Arrange the rows in a $w_1\times w_2$ grid instead, and let each multiplier be a product of two factors, one for each index. Then only $w_1+w_2$ polynomials are drawn and transformed.

Products are far from uniform. But a nonzero polynomial splits into two factors of degree at most $r$ in at most $4^r$ ways, up to scalars, which is little beside $Q^r$. So each linear condition loses at most two bits of its worth. The other cost is that the multipliers have degree $2r$.

**Lemma 7 (product multipliers).** Let $w=w_1w_2$ and $e=2\rho-1$, so that our bound on $A$ reads $A\ge k+3r+1$. Let $`z_{ij}=z'_iz''_j`$, where the $`z'_i`$ and $`z''_j`$ are uniform of degree below $\rho$, and fresh in each repetition. Then Fact 4 holds for any offset, with $\epsilon_1=\mathsf{b}(N,\rho)(4/Q)^{s\rho}$ and with the $`\nu^{*}`$ of the proof in place of the rank. Lemma 2 holds with $(2/Q)^{s\nu}$ in place of $\mathsf{p}(\nu)$, for zero offset, and for the rows $mU$ and the offset $M\cdot U$ of the main page if $A\ge N_1+\delta+\rho$.

*Proof.* For nonzero $\lambda'\in K^{w_1}$ and $\lambda''\in K^{w_2}$, form the single row $`V=\sum\lambda'_i\lambda''_jU_{ij}`$. Let $`R_V(T)=\{P\in K[X]_{<e}:PV\in C_N(T)\}`$, where $C_N(T)$ holds the words on $T$ given by polynomials of degree below $N$. Let $`\nu^{*}(T)`$ be the largest codimension of any $R_V(T)$. We read polynomials as binary forms, so that a drop in degree is a root at infinity.

*Sets with large $`\nu^{*}`$ are rarely consistent.* Take one repetition and any $V$. Change bases so that $`V=U_{11}`$, and fix all factors but $`z'_1`$ and $`z''_1`$. A uniform vector meets an affine condition no more often than its homogeneous form. Applied to $`z'_1`$, this replaces consistency of $T$ by $`z'_1\sum_jz''_jU_{1j}\in C_N(T)`$. Applied next to $`z''_1`$, it leaves $`z'_1z''_1\in R_V(T)`$.

A nonzero form of degree $2r$ has at most $\binom{2r}{r}$ divisors of degree $r$, up to scalars. So if $R_V(T)$ has codimension at least $\rho$, then of the $Q^{2\rho}$ pairs at most $2Q^{\rho}+Q^r\binom{2r}{r}Q\le 4^{\rho}Q^{\rho}$ have their product in it. Call $z$ bad if some consistent $S$ has $|S|\ge A$ and $`\nu^{*}(S)\ge\rho`$. Fact 1 and Markov's inequality give $\epsilon_1$.

*The other sets have a denominator.* Let $|S|\ge A$ and $`\nu^{*}(S)\le r`$. By Fact 2 for one row over $K$, each $V$ has a fraction $\varphi_V$ on $S$. It is additive in $\lambda'$ and in $\lambda''$, because the cross difference of three fractions has degree below $k+3r$.

For a place $\mathfrak{p}$ of $K(X)$, let $`o_{\mathfrak{p}}(V)`$ be the order of the pole of $\varphi_V$ there, or of $X^{1-k}\varphi_V$ at infinity. Add 1 if $\mathfrak{p}$ is a point of $S$ that the reduced fraction does not fit. Then $R_V(S)$ is the set of multiples of the form $`\prod\mathfrak{p}^{o_{\mathfrak{p}}(V)}`$.

At any one place, $V$ has the largest $`o_{\mathfrak{p}}`$ unless a nonzero bilinear form in $(\lambda',\lambda'')$ vanishes. That form is a coordinate of the leading polar term, or the misfit if no $V$ has a pole there. Since $Q\ge n>\rho$, for any $\rho$ places some $V$ is largest at all of them. So at most $r$ places contribute to $`D^{*}=\prod\mathfrak{p}^{\max o_{\mathfrak{p}}}`$, some $V$ attains it, and its degree is $`\nu=\nu^{*}(S)`$. Its finite part is a denominator of least excess, which descends to $B$. The fractions are unique because $A\ge k+2r$.

*The count of live responses.* If $`D^{*}`$ divides $`z'_1z''_1`$, then $`D_1\mid z'_1`$ and $`D^{*}/D_1\mid z''_1`$ for one of at most $2^{\nu}$ divisors $D_1$. That has probability at most $(2/Q)^{\nu}$. In the proof of Lemma 2, fix with each $S$ a $V$ that attains $`D^{*}`$, and count only the subsets $T$ with $R_V(T)=R_V(S)$. ∎

Products therefore serve in Theorem 6, with this $\epsilon_1$ and with $`2^{s\nu}\bar{\mathcal{N}}_{\nu}`$ in place of $`\bar{\mathcal{N}}_{\nu}`$. They also serve in Theorem 2 of the main page, with $K=B$, $s=1$, $A\ge N_1+\delta+\rho$ and $\nu_0\le r$. The lemma's first claim holds for any rows and offset, so it applies to $mU$ and $M\cdot U$ with $k_1$ and $N_1=k_1+e-1$ in place of $k$ and $N$, since $A\ge N_1+\rho=k_1+3r+1$. There $`\epsilon_z=\mathsf{b}(N_1,\rho)(4/Q)^{\rho}+\sum_{\nu_0<\nu\le r}2^{\nu}\bar{\mathcal{N}}_{\nu}`$, in that page's notation for $`\bar{\mathcal{N}}_{\nu}`$.

## 5. The verifier, an alternative and an open question

### The verifier

Let $K=B$ and $s=1$; other cases repeat the work for each coordinate and repetition. The next level merges its equations with weights $\gamma_j$ that are products over the bits of $j$, and runs rounds over its rows and components. The verifier must then compute $\langle\bar{y},h^{+}\rangle$. This is the value of the merged equation at one vector of cells, whose entry in row $i$, component $u$ and place $j$ is $`y'_iy''_uh^{+}_j`$. The main page's succinct layout handles the equations that evaluate a polynomial, and Section 4 there defers the sums $z\cdot U(x)$. What is new is the hash.

Take the basis $(X_I)$ and a layout from the main page, let $2^L$ be $w^{+}\mu^{+}$ in the first layout and $\mu^{+}$ in the second, and start $g$ at a multiple of $2^L$. Let each $s_b$ be additive, as in the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458). Let $\mathcal{P}$ be a union of cosets of the roots of $s_L$, and let the $\varsigma_I$ be products over the bits of $I$. The merged naming equations take a polynomial $c$ to

```math
\sum_{x\in\mathcal{P}}P_{\gamma}(x)\sum_{i<\beta}\mathcal{K}_{i,x}\,(\Gamma^ic)(x),\qquad P_{\gamma}=\sum_{j<\tau_1}\gamma_jX_j.
```

For our vector, $\Gamma^ic$ is a polynomial in $s_L$ with about $N/2^L$ coefficients, times one factor $a_b+a'_bs_b$ for each bit $`b<L`$. The polynomial $`P_{\gamma}`$ has the same shape. Since $s_b$ takes only $|\mathcal{P}|/2^b$ values on $\mathcal{P}$, we evaluate the part in $s_L$ by one small transform and then multiply in the factors from the top bit down. The values $a'_bs_b(x)$ are sums of a few stored ones, so each of these $\beta+1$ polynomials takes fewer than $5|\mathcal{P}|$ products, counting those that cut it off at cell $N$ or at output $\tau_1$. With one product for each symbol of the key, the hash costs at most $6(\beta+1)|\mathcal{P}|$ products besides the small transforms. [A test](../../code/short-proofs/multilevel-reed-solomon-johnson/hash_weights.py) counts 3.4 to 5.0 in place of 6, and our model charges 4.

For a long name, the equations of $\tilde{U}$ and $\tilde{\pi}$ weigh $\pi_1$ by a vector that is not a product. So, after the merge, $\Pi^{+}$ first runs $\log_2\tilde{w}$ more sumcheck rounds, over the row index of $\tilde{U}$, in which the other terms are multiplied by the variables that they lack, as in Proposition 1(iii). The cells determine $\pi_1$, so for a fixed table each of these rounds has error $2/|F|$. Put output $i+\tilde{w}j$ of the hash in row $i$ as coefficient $j$, with $\tilde{w}$ a power of 2. After the rounds, $`P_{\gamma}`$ is a product of $\log_2\tilde{w}$ factors and a polynomial with $\tilde{k}$ coefficients. The opened columns contribute to those coefficients at $\tilde{k}$ products each, and $\tilde{\pi}$ by the transpose of the algorithm that evaluates $\tilde{\mathcal{H}}$, at the same cost.

The verifier must still read all of $z$, which has $we$ symbols if uniform. Since $e$ is a sizable fraction of $k$, this work is linear in the size of the table.

### A tree in place of a name

The prover can also fix $g$ by committing to it. Take the named level with no hash. In step 1 the prover lays the cells of $g$ out as rows of the next level's code, and sends their oracle $\hat{U}$ in a Merkle tree of its own. After $\zeta$ it commits to the cells of $G$ in a second tree on the same points. The next level's oracle is the pair, its table holds the rows of both, and each of its queries opens two paths. We mark its parameters with a plus sign, and use one of two forms.

- *Folds.* The next level uses Lemma 4 on the whole table, with plain hand-down. Step 2 draws $\tau_2$ independent uniform points with coordinates in $F$, and the prover sends the values there of the multilinear extension of the rows under $\hat{U}$. With their coefficients padded to $2^{\hat{l}}$ entries, it has $\hat{l}$ variables. These are the naming equations.
- *Clear response.* The next level is the last, and runs the polynomial-multiplier test on all its rows. In step 2 the parties first run that test on $\hat{U}$ alone, with the same $k^{+}$, $e^{+}$, $r^{+}$ and $A^{+}$, fresh multipliers and a response $\hat{g}$ in the clear. The last points must lie in $S(\hat{g})$ too.

**Proposition 4 (trees).** The tower is round-by-round knowledge sound as in Theorem 1(c), with no list factor from this level, and with height $r$ at $\zeta$. The error at $z$ is $\epsilon_1$. The error in step 2 is $`\binom{\mathcal{J}^{+}(A_1^{+},k^{+})}{2}(\hat{l}/|F|)^{\tau_2}`$ for folds, and $\epsilon_1^{+}$ for a clear response.

*Proof.* We show that step 2 fixes one array $`\hat{f}^{*}`$ such that the table extracted at the next level, if there is one, has $`\hat{f}^{*}`$ as its rows under $\hat{U}$.

For folds, the extracted table is the one alive at stage 0, which fits the pair of oracles on $A_1^{+}$ points. At most $\mathcal{J}^{+}(A_1^{+},k^{+})$ arrays fit $\hat{U}$ on that many points. Outside the bad set of step 2 at most one of them has the values sent, and a valid table has those values.

For a clear response, let the challenge of step 2 be good. If $|S(\hat{g})|\ge A^{+}$, Fact 4 gives fractions $\hat{\varphi}$ on $S(\hat{g})$, and we put $`\hat{f}^{*}=\mathrm{Rd}(\hat{\varphi})`$. The last level extracts only if at least $A^{+}$ points pass both tests. On the set of those points its fractions $\varphi^{+}$ have a denominator of excess $r^{+}$, which serves the rows of $\hat{U}$ in particular, and so does the denominator of $\hat{\varphi}$. That set is consistent for the test of step 2, so uniqueness in Fact 4 makes the two agree on those rows.

Let $`g^{*}`$ be the response read from $`\hat{f}^{*}`$. It is fixed before $\Pi$. If it is live, let $\Lambda$ hold the fractions of Fact 4 on $`S(g^{*})`$, and take the bad sets of Theorem 1(a) for this list of one. The next level extracts a valid table, whose $g$ is $`g^{*}`$, and the end of the proof of Theorem 6 gives $G=M\cdot\varphi$ and the solver. ∎

Theorem 5 holds for these towers too. Each root is the only one in its message, so the proof of Theorem 5 reads each tree at the query that holds its root. The bad sets that depend on $\hat{U}$ all come later, from step 2 on.

### How long must a name be?

Planting $n/A$ tables on disjoint sets of columns, as in Section 1, should force $\log_2(n/A)$ bits for this test. Some domains force more, by the count in the proof of Proposition 2(a) of [the page on carrying a polynomial between proofs](stored-polynomial-oracle.md).

Take the top level of case 6 in Section 6, with $k=233{,}472$, $A=298{,}025$ and $n=32\cdot 59{,}136$, and let $\mathcal{D}$ be the first $n$ subset sums of a Cantor basis, in binary order. Then $s_5$, the fifth iterate of $X^2+X$, maps $\mathcal{D}$ 32 to 1 onto 59,136 points of $\mathrm{GF}(2^{16})$. For a set $T$ of 9,314 of these, $Z_T=\prod_{y\in T}(Y-y)$ has 2,018 coefficients in that subfield between degree 7,296 and its top term. So [over $2^{4859}$](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) sets $T$ share the sum $\Psi$ of their terms of degree 7,296 and up. Each $(\Psi-Z_T)(s_5)$ has degree below $k$ and fits the row $\Psi(s_5)$ on $32\cdot 9{,}314\ge A$ points. If the other rows are honest and this row's multiplier is nonzero, each gives a live response. A name therefore needs over 4,859 bits on this domain, where $\log_2(n/A)=2.7$, and ours takes 147 kB.

A better count of sets cannot close that gap. Choosing sets greedily gives

```math
\mathcal{J}(A,k)\ge\binom{n}{A}\Big/\sum_{i\ge k}\binom{A}{i}\binom{n-A}{A-i},
```

and at our levels this has [0.51 to 0.79 times](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) as many bits as the upper bound. So counting could at most halve the name. Whether the code itself has a much better list bound in characteristic 2 is open.

## 6. Prices

We use the cost model and the nine cases of Section 8 of the main page. It has $|B|=2^{32}$, $|F|=2^{128}$, and an error of $2^{-132}$ per round after *grinding*, a proof of work before a challenge. A case fixes the table's size and the prover's time, and a search looks for the smallest opening proof of each kind, with noise of about 1.5%. Every tower in the first table ends in the polynomial-multiplier test, over $B$.

- *Folds* are ordinary folds at the Johnson radius, by Lemma 4 with plain hand-down.
- *One row* is the best of Theorems 2 to 4, the last with packing.
- *Trees* are Proposition 4, with two values in step 2 for folds.
- *Named* is Theorem 6, with long names and product multipliers where they help.

We [compute](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) the following sizes, in kB.

| Case | Table, bits | Prover, s | Folds | One row | Trees | Named |
| --- | --- | --: | --: | --: | --: | --: |
| 1 | $2^{23}$ | 0.1 | 34.7 | 33.2 | 31.0 | 28.2 |
| 2 | $2^{24}$ | 0.3 | 39.7 | 34.8 | 33.4 | 31.9 |
| 3 | $2^{24}$ | 3 | 33.0 | 29.4 | 28.8 | 28.2 |
| 4 | $2^{26.6}$ | 0.28 | 70.7 | 58.4 | 54.8 | 53.4 |
| 5 | $2^{29.6}$ | 0.4 | 186.1 | 155.9 | 147.1 | 130.2 |
| 6 | $2^{29.6}$ | 1.09 | 111.4 | 92.7 | 95.1 | 82.1 |
| 7 | $2^{29.6}$ | 4 | 83.9 | 70.1 | 74.7 | 65.2 |
| 8 | $2^{31.6}$ | 4 | 133.8 | 109.1 | 113.1 | 100.1 |
| 9 | $2^{31.6}$ | 16 | 98.1 | 79.7 | 86.0 | 77.5 |

Naming saves 3 to 16% against one row, and 2 to 11% against the better of one row and trees. Against folds it saves 15 to 26%, and 30% in case 5, whose figures are [sensitive](../../code/short-proofs/multilevel-reed-solomon-rows/prices/sizes.out) to the model's estimated time constants.

Now let every tower end in either the polynomial-multiplier test or [the projected-quotient test](projected-quotient-testing.md). The latter can also serve above the last level, where it too passes the Johnson radius (Section 9 of the main page). Towers with such a level [compare](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) with named towers as follows, in kB.

| Case | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| Quotients | 29.1 | 31.6 | 27.8 | 53.0 | 149.3 | 89.2 | 67.5 | 105.0 | 77.5 |
| Named | 27.3 | 31.1 | 27.4 | 50.7 | 129.0 | 81.4 | 64.4 | 98.5 | 76.1 |

Seven of the quotient towers put the test's long answer in an oracle of its own, like a long name, in a form that Proposition 3 does not cover. With either last level, naming saves 8 to 29% against folds, and 1 to 11% against the best of quotients, one row and trees. In cases 2, 3 and 9 that gain is under 2%, near the noise of the search.

The top level of [case 6](../../code/short-proofs/multilevel-reed-solomon-rows/prices/parameter_towers.out) shows both the gain and why it is modest. With a name it makes 42 queries worth 2.67 bits each, where Theorem 4 makes 74 worth 1.5 bits, with 20 and 21 bits of grinding. That takes the level from 57.5 to 39.4 kB, but the name's oracle, at 9.6 kB, takes back about half of the difference. Theorem 1(a) also charges $(H+r-1)/|F^{\circ}|$ at $\zeta$. Here $r=36{,}001$ makes that $2^{-112.9}$, which takes another 20 bits of grinding. Our named levels take [14 to 22 bits](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) there.

The verifier pays for the saving. It pays less if we name only below the top level. For case 6, we [estimate](../../code/short-proofs/multilevel-reed-solomon-rows/prices/parameter_towers.out) its work as follows, at the main page's unit costs.

| Tower | Proof, kB | Challenges, MB | Verifier's time, ms |
| --- | --: | --: | --: |
| One row (Theorem 4) | 92.7 | 0.02 | 0.3 |
| Theorem 4 above a named level | 88.8 | 1.1 | 2 |
| Named | 82.1 | 15.7 | 19 |

For the named towers of the first table, the verifier [expands](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) 0.8 to 130 MB of challenges and takes 1.4 to 151 ms. The largest figures are for case 9, where Theorem 4 takes 3% more bytes with 0.06 MB and 0.4 ms.

Names therefore suit a proof that is checked directly. A verifier inside a circuit must recompute every challenge, so there the search departs from Theorem 6. It expands the multipliers from the power or trace seeds of [the page on short agreement sets](small-field-agreement-sets.md), and makes the name of values at random points. Counting hash calls and arithmetic on a coarser grid, [it finds](../../code/short-proofs/multilevel-reed-solomon-rows/prices/sizes.out) no gain over folds.

## 7. Lean, tests and related work

**Lean.** The [main page's Lean folder](../../lean/short-proofs/multilevel-reed-solomon-rows) checks Lemma 2 in this setting (`few_live_mean`), Lemma 5 (`rank_hash`), Lemma 6 (`naming_rank`, `naming_count`, `naming_separate`) and Theorem 6 (`named_level_list`, with `named_list`, or `named_list_all` for the clause on offsets). It checks Lemma 7 with the excess $r$ in place of $`\nu^{*}`$ in Fact 4 (`products_test`, `products_counts`, `products_offsets`). For Proposition 3 it checks the errors of the interactive level and of the next level's claim protocol (`long_names_hashed`, `long_names_next`), without the compilation of Theorem 5. Theorem 6 is checked in these parts, with no instance at concrete parameters. Section 5 and the figures are outside it.

**Tests.** A [toy implementation](../../code/short-proofs/multilevel-reed-solomon-johnson) runs whole towers and their extractor over small binary fields. One of its cheating provers plants four tables, each of which meets one of four claims, and the verifier then picks a claim. Without names, this prover switches tables and hands down a valid one in 71 to 79% of runs, about the three quarters in which it needs to. With names, it never did.

**Related work.** The closest idea is the outer commitment in LaBRADOR, by [Beullens and Seiler](https://eprint.iacr.org/2022/1341) (Section 1.1). It too replaces a long message by a short linear hash that the next level proves. [Chen, Hong, Kalai and Xi](https://eprint.iacr.org/2026/1287) use checksums to single out one word in an exponentially large ball (Proposition 1). [Berman, Degwekar, Rothblum and Vasudevan](https://eprint.iacr.org/2017/489) hash in two stages, [Gurkan, Novakovic and Rothblum](https://eprint.iacr.org/2026/310) encode a linear sketch, and [Diamond and Posen](https://eprint.iacr.org/2023/630) test proximity with products of scalars.

The hash of Lemma 5 is a linear uniform output family, in the sense of [Brehm, Ishai and Resch](https://eprint.iacr.org/2026/1182) (Definition 3.7). Its proof uses a folded Wronskian, as [Li et al.](https://eprint.iacr.org/2026/2133) do (Lemma 4.17). Lemma 6(ii) appears as Lemma 5.1 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and Lemma 6(iii) as Lemma 4.5 of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). Two of these papers go beyond the Johnson radius and keep a succinct verifier: Dao, Kominers and Thaler in large characteristic, and Li et al. with folded Reed–Solomon and multiplicity codes. [Frolov, Thaler, Yogev and Zheng](https://eprint.iacr.org/2026/3053) also pass it, with a number of out-of-domain samples that grows as the logarithm of the list size.
