# The staggered test: an early projection shortens the answer

This supplement continues our main page on [the projected-quotient test](projected-quotient-testing.md), which lets a [hash-based proof](../../06-short-proofs.md) check a table of Reed–Solomon rows by opening very few columns. There the prover evaluates a random combination of its rows at a random point of a huge field. This *answer* has to single out one member of the list of things that the rows might encode, which may be exponentially long. To keep every two members apart, our bound asks for about twice as many bits as an index into that list. At the end, the prover backs up its answer by responding to random *projections*, often two.

We move one of the two projections to just after the answer, and let it help with the singling out. To survive together, two members must now satisfy the same equation between polynomials, where before they needed only the same value at one point. On 54 parameter sets we compute that the answer shrinks by 33 to 41%, or 0.3 to 0.8 kB, while the responses keep their total length. In [our short block proofs](recursive-backend-block-proof.md), each layer above the first proves the openings of the layer below it, and the final layers apply the test. For these proofs the saving comes to 2 to 4% of the total. In exchange there is one more round, and a false claim about the rows faces one projection rather than two.

The theorems concern interactive oracle proofs, and hold against provers with unlimited computation. We keep the notation of the main page, to which sections 1 to 10, Theorems 1, 1G and 2 to 4, and Lemmas 1 to 8 belong.

## S1. The idea

The prover commits to $w$ rows $U_i$ on $n$ points of a small field $B$, whose $Q$ elements we call *symbols*. Honest rows are polynomials $f_i$ of degree below $k$. The verifier draws the *sample*: a point $\xi$ that generates an extension $K$ of degree $e$, and coefficients $\psi_i\in K$. The answer $v=\sum\psi_if_i(\xi)$ takes $e$ symbols. An *inner protocol* $\Pi$, such as a sumcheck, then reduces the statement to a linear *final claim* about the $f_i$.

Answer and claim each say that a certain quotient has low degree. A projection is a random linear map that takes the quotients down to $B$, and the prover's *response* is the polynomial that results. The verifier compares the responses with a few columns, and is unlikely to accept unless they agree with the table on at least $A$ points.

The prover must be tied to one member of the list before $\Pi$ starts. In the unstaggered test the answer does this alone. In the staggered test, the first projection and its response also come before $\Pi$.

To see the gain, take two rows, and pretend that the list has $L$ members and that each is a pair of polynomials. Two members $f$ and $f'$ share an answer with probability about $Q^{-e}$, so the unstaggered test needs $Q^e>L^2$.

By Lemma 5, the first projection and its response amount to an equation between polynomials,

```math
z_1f_1+z_2f_2=z_0,
```

in which the verifier's challenges make $z_1,z_2$ uniform of degree below $e$, unless the projection is zero, and the prover supplies $z_0$. Write $f'-f=h\cdot(N_1,N_2)$ with $N_1,N_2$ coprime, and let $t$ be the larger of their degrees. If both members satisfy the equation, then $z_1N_1+z_2N_2=0$, so $(z_1,z_2)$ is a multiple of $(N_2,-N_1)$. For $t\le e$, only $Q^{e-t}$ of the $Q^{2e}$ choices are. The probability has fallen from $Q^{-e}$ to $Q^{-e-t}$.

A cheater would therefore like members whose difference has small $t$. But the event depends only on the direction $(N_1,N_2)$, and few directions of low degree lead from $f$ to another member. Wherever $f'$ matches the table and $f$ does not, the column $U(x)-f(x)$ reveals the ratio $N_1(x)/N_2(x)$. So $2t+1$ such columns fix the direction, whereas it takes $k$ columns to fix $f'$.

Our bounds on lists come from just such counts. Each column needed multiplies the bound by roughly $n/A$, so that $L\approx(n/A)^k$. Below $t=k/2$ we count directions, and above it we count partners $f'$. At our low rates $(n/A)^2$ exceeds $Q$, which puts the worst case at the crossing, and we need only

```math
Q^{e+k/2}>L^2.
```

So the answer can be about $k/2$ symbols shorter. For the parameter set with $k=390$ in S5, $L=\binom{n}{k}/\binom{A}{k}$ makes this sketch predict a fall from 467 symbols to 272. The full bounds give 478 and 289.

The real list holds *fractions* $P/D$, with a vector $P$ of $w$ polynomials over one denominator, and the part of the direction is played by the *plane* that two fractions span. Theorem 5 says that, barring a bad sample or first projection, the answer and the first response *name* at most one fraction. Barring a bad second projection as well, any $A$ points where both responses agree yield that fraction, and it satisfies the final claim. For this the claim must take well under $A-k$ symbols.

## S2. The test and the theorem

From sections 2 and 3 we recall $d=k-1$, $\bar{A}=A-d$, the cutoff $r\le A-k$ with $\rho=r+1$, and $\mathsf{b}(\nu)=\binom{n}{d+\nu}/\binom{A-\nu}{d}$. A vector $(D,P)$ has *norm* $\max(\deg D,\deg P-d)$, and its *defect* $\partial=\psi\cdot P-Dv$ is zero when it is consistent with the answer. A fraction has *type* $(p,m)$ if its norm is $p$ and it falls $m$ short of fitting the table at $A$ points. It is a *candidate* if $p+m\le r$, and at most $\mathsf{L}(p,m)$ candidates have each type.

A set of points passes one projection with probability $Q^{-\nu}$, where $\nu$ is its *cost*. Its *kernel* holds the vectors that explain the rows there and satisfy the claims. A set of $A$ points and cost at most $r$ is *whole* if its kernel holds only multiples of one fraction, and *split* otherwise.

### The test

We make three hypotheses.

- (H1) The point $\xi$ is uniform in a set $K^{\circ}$ of generators of $K$, where $[K:B]=e>\max(r,1)$. We identify $K$ with $B[X]/M$, for the minimal polynomial $M$ of $\xi$.
- (H2) The coefficients $\psi\in K^w$, an element $\gamma_0\in K$ and a linear map $`\gamma_{+}:K\oplus\mathcal{R}'\to B`$ are uniform and fresh. Here $\mathcal{R}'$ is the module in which the final claim lies.
- (H3) Messages are in the clear, without masks. As in section 5, the oracle is a set of at most $n$ columns $(x,U)$, where $n\ge 2A$. They may share abscissas $x$, and a *set of points* is a set of columns that do not. That section's condition $n\le Q^s$ is not needed.

After $v$, the verifier draws $\gamma_0$, which by Lemma 5 gives a uniform functional $`\gamma_{-}=\mathrm{top}(\gamma_0\,\cdot)`$ on $K$. The first response $`g_{-}\in B[X]_{<d}`$ *agrees* at $x$ if $`g_{-}(x)=\gamma_{-}\mathrm{qu}(x)`$, where $\mathrm{qu}(x)=(\sum\psi_iU_i(x)-v)/(x-\xi)$. Then a final claim is fixed, whose dimension $\dim\mathcal{R}'$ is at most a parameter $e'$. It has *gap* $c'$ (section 2), so that a fraction which fails it adds at least $c'$ to the cost of its whole sets (Lemma 4). The second projection $`\gamma_{+}`$ and its response $`g_{+}`$ are the $\gamma$ and $g$ of section 2, with $s=1$.

The first projection cannot see the final claim. So we write $\ker_0$, $`\mathrm{im}_0`$ and $`\mathrm{cost}_0`$ for the notions of Lemma 1 with the sample alone, and from now on *whole* and *split* refer to these. A *whole set of* $\varphi$ is a whole set $S$ with $\ker_0S\subseteq B[X]\varphi$.

Theorem 1 also allows the powers $\psi_i=\alpha^{i-1}$, but this proof does not. Take $w\ge 3$ and any polynomial $a$ of degree at most $d+\rho$. The vectors $(0;a,-1,0,\ldots)$, $(0;0,a,-1,\ldots)$ and $(1;f)$ collide whenever $\alpha=a(\xi)$, which has probability $Q^{-e}$, far above the bound of Lemma 10(iv). For $e\le d+\rho+1$ every $\alpha$ arises in this way, so refusing a few values does not help. The sample therefore takes $(w+1)e$ symbols of randomness. With powers the unstaggered test draws only two elements of its own field, and for $w\le Q$ its answer grows by at most one symbol.

### Planes

A *plane* $\mathcal{H}$ is the set of polynomial vectors $(D,P)$ in a two-dimensional $B(X)$-space that does not lie inside $D=0$. It has a basis $\pi_1,\pi_2$ over $B[X]$, whose $2\times 2$ minors are coprime. So at every $\theta$ the *fiber* $\mathcal{H}(\theta)$, spanned by $\pi_1(\theta)$ and $\pi_2(\theta)$, has dimension 2.

The wedge of several vectors lists their minors. To take its norm $\Vert\cdot\Vert$, subtract $d$ from the degree of each minor for each coordinate of $P$ that it uses, and keep the largest result. The norm of a wedge is at most the sum of the norms of its factors. The *degree* of the plane is $t=d+\Vert\pi_1\wedge\pi_2\Vert\ge 0$. In the example of S1 the plane has basis $(1,f)$ and $(0,N)$, and this is the same $t$.

A basis with the least sum of norms is *reduced*. Its leading vectors are independent, so nothing cancels: $\Vert\sum f_l\pi_l\Vert=\max(\deg f_l+\Vert\pi_l\Vert)$ and $\Vert\bigwedge\pi_l\Vert=\sum\Vert\pi_l\Vert$.

### Parameters

The bound has several parameters, all fixed before the sample. As in Theorem 1, reals $\epsilon',\epsilon''>0$ trade the error of one round against another's, and $r_0$ bounds the norm of the extracted fraction. Put

```math
\epsilon_{*}=\epsilon'\epsilon'',\qquad\bar{Q}=\frac{Q}{Q-1},\qquad\delta_2=\frac{d+2r}{|K^{\circ}|}+Q^{-e},\qquad\delta_3=\Big(\frac{2d+3\rho}{|K^{\circ}|}+Q^{-e}\Big)Q^{-e}.
```

The last two are for *collisions*, in which two or three vectors share an answer.

A candidate of type $(p,m)$ chooses $m$ points to miss, and pays a factor $Q^{-p-m}$ at each projection. So we measure its prospect of passing $\eta$ projections, and give it a capped weight, by

```math
\mathrm{ch}_{\eta}(p,m)=\binom{n}{m}Q^{-\eta(p+m)},\qquad\mathrm{wl}=\min(1,\mathrm{ch}_1/\epsilon').
```

Choose some candidate types with $k+2p+m\le A$ to be *low*, and call the other candidate types *high*. The low ones get the careful count of S1. A type can be left high once its candidates pass so rarely that a crude count of triples will do. That count cannot separate candidates with the same value at $\xi$, but over any one such class $`\mathrm{ch}_2`$ will total at most

```math
\mathrm{Cg}=\sum_{\mathrm{high}}\mathrm{ch}_2(p,m)\binom{n}{l}\Big/\binom{A-m}{l},\qquad l=\max(0,k+2p-e).
```

Last, put $\nu_0=\min(\rho,\max(0,\bar{A}-e'))$. The final claim adds at most $e'$ to the cost of a set, so it can wipe out the kernel of a whole set only if that set already costs $\nu_0$ or more. Choose cutoffs $\rho_1\le\rho$ and $\nu_0\le\rho_2\le\rho$. The proof changes its method at cost $\rho_1$ for split sets, and at cost $\rho_2$ for these whole sets.

### Cells

In S1 we chose between two counts according to $t$. The best count also depends on the two types, and on the number of *common points*, which both fractions fit. So we sort the pairs of low candidates into *cells*, and choose a count for each.

A cell fixes an order $(\varphi_1,\varphi_2)$, the degree $t$ of their plane, some low types of one norm $p_1$ for $\varphi_1$, some low types for $\varphi_2$ with largest entries $\bar{p},\bar{m}$, and a range $[a^{-},a^{+}]$ with $a^{-}\le k$ for the number of common points. The cells must cover, in one order or the other, every two low types, every $t$ that is at least both their norms $p_1,p_2$, and every number of common points up to $d+p_1+p_2-t$. Lemma 10 will show that no other pairs matter. Each pair goes in the first cell that covers it.

For a cell, put $j_1=\max(0,2t-p_1+1)$, the number of points that fix the plane once $\varphi_1$ is known. They are chosen among the points that $\varphi_2$ fits and $\varphi_1$ does not, of which there are at least $o=A-\bar{m}-a^{+}$. Another $j_2=\max(0,k+2\bar{p}-t-j_1)$ points fix $\varphi_2$ within the plane. The weighted number of choices for $\varphi_l$, when $a$ of its points are known, is at most

```math
\mathsf{F}_l(a)=\sum_{\text{types for }\varphi_l}\mathrm{wl}(p,m)\binom{n}{k+2p-a}\Big/\binom{A-m-a}{k+2p-a}.
```

With $\mathrm{wl}^{+}$ the largest weight of a type for $\varphi_2$, there are three counts.

| It counts | Count | It needs |
| --- | --- | --- |
| $\varphi_1$ and the plane | $`\mathrm{ct}_1=\mathsf{F}_1(0)\binom{n}{j_1}/\binom{o}{j_1}`$ | $j_1\le o$ |
| those, and then $\varphi_2$ | $`\mathrm{ct}_2=2\,\mathrm{ct}_1\,\mathrm{wl}^{+}\binom{n}{j_2}/\binom{A-\bar{m}-j_1}{j_2}`$ | also $j_1+j_2\le A-\bar{m}$ |
| both fractions, from $a$ common points | $`\mathrm{ct}_3=2\binom{n}{a}\mathsf{F}_1(a)\mathsf{F}_2(a)`$ | $`a\in\{0,a^{-}\}`$ |

The cell's *price* is its chosen count times $Q^{-e-\min(t,e)}$, and $\mathrm{Pl}$ is the sum of the prices. It takes the place of S1's $L^2Q^{-e-k/2}$.

### The theorems

**Theorem 5 (the staggered test).** Assume H1 to H3, and fix parameters and cells as above. Take $\mathsf{b}(\nu)=0$ for $\nu>\bar{A}$, let empty maxima be 0, and write $[\cdot]$ for an indicator. Put

```math
\begin{aligned}\epsilon_1={}&\frac{\bar{Q}^2}{\epsilon_{*}Q^e}\sum_{\nu<\rho_1}\mathsf{b}(\nu+2)+\frac{2\bar{Q}^3\delta_3}{\epsilon_{*}^2}\sum_{\rho_1\le\nu_1\le\nu_2\le r}\frac{\mathsf{b}(\nu_1+2)\mathsf{b}(\nu_2+2)}{Q^{\nu_2}}+\frac{\delta_3}{\epsilon_{*}^3}\Big(\sum_{\mathrm{high}}\mathsf{L}\,\mathrm{ch}_2\Big)^3\\&+\frac{\delta_2}{\epsilon_{*}^2}\Big(\binom{n}{A}\sum_{\nu_0\le\nu<\rho_2}\max\big(1,\frac{Q^{2\nu+2-\bar{A}}-1}{Q-1}\big)Q^{-\nu-\bar{A}}\Big)^2+\frac{\mathrm{Pl}}{\epsilon''},\end{aligned}
```

```math
\epsilon_{-}=Q^{-e}+\mathrm{ch}_1(0,\rho_1)+\mathrm{ch}_1(0,\nu_0)+\sum_m\max_{(p,m)\,\mathrm{high}}\mathrm{ch}_1+5\epsilon''+\frac{Q^{-2\rho}\mathsf{b}(\rho)+[\rho_2<\rho]\binom{n}{A}Q^{-\rho_2-\bar{A}}+\mathrm{Cg}}{\epsilon'},
```

```math
\epsilon_{+}=3\epsilon'+\max_{\mathrm{high}}\mathrm{ch}_1+Q^{-\min(r_0+1,c')}.
```

Except with probability $\epsilon_1$ over the sample, and then for each $v$ except with probability $`\epsilon_{-}`$ over $`\gamma_{-}`$, each $`g_{-}`$ names at most one candidate $`\varphi^{*}`$ with the following property. For every final claim of gap $c'$ with $\dim\mathcal{R}'\le e'$, except with probability $`\epsilon_{+}`$ over $`\gamma_{+}`$, the conclusion of Theorem 1 holds whenever $`g_{-}`$ and some $`g_{+}`$ both agree on a set $S$ of $A$ points. That is, $`\varphi^{*}`$ exists, has norm at most $r_0$, satisfies the final claim and fits all but at most $r$ points of $S$, and $\ker S$ is nonzero and consists of multiples of $`\varphi^{*}`$.

The last term of $`\epsilon_{+}`$ bounds the probability that the named fraction passes with a false claim or too large a norm, and it shows what we gave up. It is at best $Q^{-c'}$, where two late projections give about $Q^{-2c'}$. Reaching it takes $r_0\ge c'-1$, and the inner protocol then pays for denominators of that degree (section 4). No analysis can do better if $\mathcal{R}'$ has an element of order $c'$, the mildest error that the gap allows. A claim that is wrong by that element passes with probability $Q^{-c'}$ (section 8).

The term $`\mathrm{ch}_1(0,\nu_0)`$ is why the final claim must be small. For $e'\ge\bar{A}$ it equals 1, and the bound is vacuous.

The compiled interactive oracle proof (IOP) runs in this order: the oracle; the sample; $v$; $`\gamma_{-}`$; all of $`g_{-}`$, and the statement; $\Pi$; $`\gamma_{+}`$; $`g_{+}`$; and the query points. At each query point, both responses must agree on the same opened column.

**Theorem 6 (compiler).** Take the hypotheses and the errors of Theorem 5. Let $\Pi$ be sound for fractions, in the sense of section 4, and let its final claims have gap $c'$ and $\dim\mathcal{R}'\le e'$. Then this IOP is round-by-round knowledge sound with errors $`\epsilon_1,\epsilon_{-},\epsilon_2,\ldots,\epsilon_{+},q(A-1)`$. As in Theorem 2, $\epsilon_2,\ldots$ are the errors of $\Pi$ and $q(A-1)$ is that of the query points. The extractor is that of Theorem 2, run on $A$ points where both responses agree.

*Proof.* The first two bad sets hold the bad samples and the bad $`\gamma_{-}`$. Outside them $`\varphi^{*}`$ is fixed along with $`g_{-}`$, before $\Pi$ starts. So we go on as in Theorem 2, taking the bad sets of $\Pi$ for $`\varphi^{*}`$, then the bad $`\gamma_{+}`$, and last, if both responses agree at fewer than $A$ abscissas, all tuples of those. ∎

The extractor still has to wait for $`g_{+}`$. Sections 4 and 5 give the non-interactive form, for classical attackers. The block fold of Theorem 3 works unchanged, with $e'=\mu[F:B_0]$.

In the polynomial commitment of section 4, $`\gamma_{-}`$ and $`g_{-}`$ become part of committing, with the nonce of that round, and $`g_{-}`$ is checked at every opening. The theorem binds the prover only from $`g_{-}`$ on, so openings that each had their own first response might name different fractions. If $`\epsilon_{+}<1`$, an honest commitment on at least $A$ points names $(1,f)$ except with probability $`\epsilon_1+\epsilon_{-}`$. Indeed, for a true final claim some $`\gamma_{+}`$ is then not bad, the honest responses agree on a set $S$ of $A$ points, and $(1,f)$ lies in $\ker S$, which holds only multiples of $`\varphi^{*}`$.

## S3. Two lemmas

We first write the early projection as the equation of S1. With $`\{\cdot\}`$ for the representative of degree below $e$, put

```math
z_i=\{\gamma_0\psi_i\},\qquad z_0=g_{-}M+\{\gamma_0v\},\qquad\Lambda=\Big\{(D,P):\sum z_iP_i=Dz_0\Big\}.
```

If $f\varphi\in\Lambda$ for a polynomial $f\ne 0$, then $\varphi\in\Lambda$. So $\Lambda$ holds the fraction that a member reduces to, and the plane that two members span. Reducing the equation modulo $M$ shows that all members have $\partial=0$, provided that $\gamma_0\ne 0$.

**Lemma 9 (first projection).**

- (i) If $`g_{-}`$ agrees on $S$, then $\ker_0S\subseteq\Lambda$. If a fraction $\varphi$ lies in $\Lambda$, then $`g_{-}`$ agrees wherever $\varphi$ fits.
- (ii) Fix the sample, $v$, and a fraction or a plane. The $\gamma_0$ that put it in $\Lambda$ for some $`g_{-}`$ that agrees on $T$ form a $B$-subspace $\mathcal{G}(T)$ of $K$. Each point of $T$ adds at most 1 to its codimension.
- (iii) For $\nu\le\rho$, the union of the $\mathcal{G}(T)$ of codimension at least $\nu$ has probability at most $`\mathrm{ch}_1(0,\nu)`$.
- (iv) Say that $`z\in B[X]_{<e}^w`$ *meets* a plane $\mathcal{H}$ if $\mathcal{H}\subseteq\Lambda$ for some $`z_0\in B[X]_{<d+e}`$. A uniform $z$ meets a plane of degree $t$ with probability at most $Q^{-e-\min(t,e)}$.

*Proof.* (i) By Lemma 5, agreement at $x$ means that $\sum z_iU_i=z_0$ there. For $(D,P)\in\ker_0S$, the polynomial $\sum z_iP_i-Dz_0$ vanishes on $S$ and modulo $M$. Its degree is below $|S|+e$, so it is zero. For the second part, evaluate the equation at a fitted point and divide by $D(x)$.

(ii) A member with $D\ne 0$ determines $z_0$, so $`g_{-}`$ is unique and linear in $\gamma_0$. Agreement at a point is then one linear condition.

(iii) From each such $T$ keep $`\max(0,\nu-\mathrm{codim}\,\mathcal{G}(\emptyset))`$ points that each raise the codimension. The resulting space holds $\mathcal{G}(T)$ and still has codimension at least $\nu$. As $\nu\le n/2$, there are at most $\binom{n}{\nu}$ ways to choose the points.

(iv) The solutions $(z_0,z)$ of $\mathcal{H}\subseteq\Lambda$, of any degree, form a module of rank $w-1$, in which $z$ determines $z_0$. Complete $\pi_1,\pi_2$ to a unimodular matrix. Its inverse gives a basis of the solutions, and by Jacobi's identity the maximal minors of that basis are, up to constants, the minors of $\mathcal{H}$ on the complementary coordinates. So a basis that is reduced for the norm $\max(\deg z,\deg z_0-d)$ has norms $`l_{\iota}\ge 0`$ with sum $t$. The solutions of norm below $e$ therefore have dimension $`(w-1)e-\sum\min(l_{\iota},e)`$, out of $we$, and the sum is at least $\min(t,e)$. ∎

The second lemma says how many points fix a fraction within a plane, and how many fix a plane through a fraction. Its last part bounds the collisions of triples.

**Lemma 10 (points).** Let $\mathcal{H}$ be a plane of degree $t$.

- (i) Distinct fractions $\varphi_1,\varphi_2\in\mathcal{H}$, of norms $p_1,p_2$, have at most $d+p_1+p_2-t$ common points. The bound is $e$ lower if they are *congruent*, meaning that $\varphi_1(\xi)$ and $\varphi_2(\xi)$ are parallel.
- (ii) Take two distinct planes of degree $t$ through a fraction $\varphi$ of norm $p$. At most $2t-p$ abscissas $x$ carry a column $(x,U)$ that $\varphi$ does not fit and that has $(1,U)$ in both fibers.
- (iii) If $\partial=0$ on $\mathcal{H}$, and a fraction $\varphi\in\mathcal{H}$ of norm $p$ has a whole set, then $p\le t$.
- (iv) Fix three vectors of norm at most $\rho$ that are independent over $B(X)$. Say that they *collide* if the first two are independent at $\xi$ and some $v$ gives $\partial=0$ on all three. This has probability at most $\delta_3$ over the sample.

*Proof.* (i) We have $`\varphi_1\wedge\varphi_2=f\,\pi_1\wedge\pi_2`$ for a nonzero polynomial $f$ of degree at most $d+p_1+p_2-t$. It vanishes at the common points, and $M$ divides it if the two are congruent.

(ii) Take bases $(\varphi,\pi_1)$ and $(\varphi,\pi_2)$ of the two planes, and a coordinate $\iota$ where $\varphi$ attains its norm. In

```math
\varphi_{\iota}\,\varphi\wedge\pi_1\wedge\pi_2=(\varphi\wedge\pi_1)\wedge(\varphi_{\iota}\pi_2-\pi_{2,\iota}\varphi),
```

the last vector lists minors of $\varphi\wedge\pi_2$, so $\Vert\varphi\wedge\pi_1\wedge\pi_2\Vert\le 2(t-d)-p$. Some $3\times 3$ minor through $D$ is nonzero, and it has degree at most $2t-p$. It vanishes at each $x$ in question, since there $\varphi(x)$ and $(1,U)$ span both fibers.

(iii) Let $S_1$ be the part of the whole set that $\varphi$ fits. It has $d+j$ points, with $j>p$. By a reduced basis, the part of $\mathcal{H}$ of norm below $j$ has dimension at least $2j+d-t$. Asking $P=DU$ at a point of $S_1$ is one condition, because the fiber holds $(1,U)$. That leaves dimension at least $j-t$ inside $\ker_0S_1$, which lies in $`\varphi B[X]_{<j-p}`$ by Lemma 1(iii).

(iv) A combination of the values at $\xi$ with $D(\xi)=0$ must be killed by $\psi$, whatever $v$ is. If the three values are independent, or all three vectors have $D=0$, there are two independent such combinations, which costs $Q^{-2e}$. Otherwise $\xi$ is a root of a fixed nonzero minor through $D$, of degree at most $2d+3\rho$, and the first two values still give one. ∎

## S4. Proof of Theorem 5

We list the ways in which a set of $A$ points might pass, and weigh each by its probability of passing twice. After a good sample, all but a tiny weight of them fall into a few tidy families. After a good first projection, what survives of those families is one named fraction and a few that are unlikely to pass again. The second projection disposes of all but the named one.

**Items.** Fix $v$. An *item* has an event for $`\gamma_{-}`$ and, under every final claim, an event for $`\gamma_{+}`$. It *passes* a projection when that event occurs, and its two *odds* bound the two probabilities. A large bad set contains many small ones, so each of those counts only for a *share*. An item's *weight* is the product of its odds and its share.

| Kind | Stands for | Item | Odds | Share |
| --- | --- | --- | --- | --- |
| 1 | a costly set | $d+\rho$ points with $`\mathrm{cost}_0=\rho`$ | both $Q^{-\rho}$ | $1/\binom{A-\rho}{d}$ |
| 2 | a split set | $d+\nu+2\le A$ points with $`\mathrm{cost}_0=\nu\le r`$ and $\ker_0$ of rank 2 | both $Q^{-\nu}$ | $1/\binom{A-\nu-2}{d}$ |
| 3 | a kernel lost to the final claim | a whole set $S$ with $`\mathrm{cost}_0=\nu\ge\nu_0`$ | $Q^{-\nu}$, $Q^{-\bar{A}}$ | 1 |
| 4 | any other whole set | a candidate $\varphi$ of type $(p,m)$ with $\partial\varphi=0$, and $m$ points $E_0$ | both $Q^{-p-m}$ | 1 |

In kinds 1 to 3, the events are that $`\gamma_{-}`$ kills $`\mathrm{im}_0`$ and that $`\gamma_{+}`$ kills $\mathrm{im}$, which maps onto $`\mathrm{im}_0`$. In kind 3 the second event also asks that $\ker S=0$. Through $\ker_0$, an item of kind 2 has a plane and an item of kind 3 has a fraction.

In kind 4, the first event is the space $\mathcal{G}(E_0)$ for $\varphi$. The second is that some response $g$ agrees on $E_0$ and has $`GDg=\gamma_{+}\Gamma`$. Here $G$ and $\Gamma$ come from the proof of Lemma 4: $G$ annihilates the defects of $\varphi$, and the equation stands for agreement at the points that $\varphi$ fits. Both events are subspaces. If either has codimension below $p+m$, we *discard* it and put the empty event in its place.

**Load.** Given $z$, consider the pairs in cells whose plane $z$ meets. Where the cell uses $`\mathrm{ct}_1`$ we have not counted $\varphi_2$, so instead we *flag* $\varphi_1$, and it will never be named. The *load* $\mathrm{ld}(z)$ is the sum of $\mathrm{wl}$ over the flagged candidates, plus the sum of $`2\mathrm{wl}_1\mathrm{wl}_2`$ over the pairs from the other cells.

A fraction of norm $p$ is fixed by any $k+2p$ of its points, $a$ of which may be common. This gives $`\mathsf{F}_l`$ and $`\mathrm{ct}_3`$. Given $\varphi_1$, any $j_1$ of the $o$ points of $\varphi_2$ that it does not fit fix the plane, by Lemma 10(ii), and $j_2$ more fix $\varphi_2$, by Lemma 10(i). This gives $`\mathrm{ct}_1`$ and $`\mathrm{ct}_2`$. So by Lemma 9(iv), a uniform $z$ has $`\mathbb{E}\,\mathrm{ld}\le\mathrm{Pl}`$. And $z$ is uniform for each $\xi$ and each $\gamma_0\ne 0$, because $\psi$ is.

**Bad samples.** Call the sample bad if one of five events holds, where B2 to B4 need only hold for some $v$. Tuples are ordered, and weigh the product of their members' weights.

- B1. The sets in section 3's families $`\mathrm{Sp}_{\nu}`$, for $`\nu<\rho_1`$, weigh at least $`\epsilon_{*}`$ when weighed as items of kind 2.
- B2. The pairs of items of kind 2 with $\nu\ge\rho_1$ and different planes weigh at least $`\epsilon_{*}^2`$.
- B3. The triples of high candidates that collide, as in Lemma 10(iv), weigh at least $`\epsilon_{*}^3`$, each candidate weighing $`\mathrm{ch}_2`$.
- B4. The pairs of items of kind 3 with $`\nu<\rho_2`$ and different fractions weigh at least $`\epsilon_{*}^2`$.
- B5. Over $\gamma_0$, we have $\Pr[\gamma_0\ne 0\text{ and }\mathrm{ld}\ge 1]\ge\epsilon''$.

By Markov's inequality, the five terms of $\epsilon_1$ bound these in order. Two of the means need a word. For B2, fix sets $T_1,T_2$ of costs $\nu_1\le\nu_2$. We guess $\ker_0T_1$ among the at most $\bar{Q}^2Q^{2\nu_1}$ subspaces of dimension 2 in $`\mathcal{V}_{T_1}`$. Its basis is independent at $\xi$, since the $N$ of Lemma 3(iii) has degree below $e$. We then guess a line of $\ker_0T_2$ off that plane, among the at most $\bar{Q}Q^{\nu_2+1}$ lines of $`\mathcal{V}_{T_2}`$. At least $Q$ of these guesses are right, and Lemma 10(iv) applies to each. For B4, a whole set $S$ of $\varphi$, with missed points $E$, has $Z_E\varphi$ in the part of $`\mathcal{V}_S`$ of norm at most $\nu$. We count the fractions there as in Lemma 3(ii), and two of them collide with probability at most $\delta_2$.

Now fix a good sample and any $v$, and break all ties by a fixed order. As B2 fails, the argument of section 3 shows that all but weight $`\epsilon_{*}`$ of its items have the same plane, the heaviest. Likewise all but $`\epsilon_{*}`$ of the items in B4 have the heaviest fraction. Call the items with that plane or that fraction *main*.

By Lemma 10(i), a candidate is fixed among the congruent ones of its type by $l$ points, so a congruence class of high candidates weighs at most $\mathrm{Cg}$. It follows that all but weight $`\epsilon_{*}+\mathrm{Cg}`$ of the high candidates with $\partial\varphi=0$ lie in one plane $`\mathcal{H}^{*}`$. Otherwise we could pick $\varphi_1$, then $\varphi_2$ not congruent to it, then $\varphi_3$ off their plane, each from a weight above $`\epsilon_{*}`$, and B3 would hold.

The tidy families are the main items, and the items of kind 4 whose candidate is low or in $`\mathcal{H}^{*}`$. Call all other items the *rest*. They weigh at most $`4\epsilon_{*}`$, from B1 to B4, plus the last numerator in $`\epsilon_{-}`$. Its three terms are for kind 1, for kind 3 with $\nu\ge\rho_2$, and for the congruence class.

**Bad first projections.** Call $`\gamma_{-}`$ bad in four cases, whose probabilities add up to at most $`\epsilon_{-}`$.

- (a) $\gamma_0=0$ or $\mathrm{ld}\ge 1$. As B5 fails, this has probability at most $Q^{-e}+\epsilon''$.
- (b) A main item passes. Lemma 9(i) and (iii), applied to the one plane and the one fraction, give $`\mathrm{ch}_1(0,\rho_1)+\mathrm{ch}_1(0,\nu_0)`$.
- (c) A high member of $`\mathcal{H}^{*}`$ has an item $(\varphi,E_0)$ whose first event is not discarded, and $\gamma_0$ lies in the space $\mathcal{G}(E_0)$ for $`\mathcal{H}^{*}`$. That space lies inside the item's event and does not depend on $\varphi$, so a union over $E_0$ alone gives the sum of maxima.
- (d) Over the items of the rest that pass, second odds times share sum to $\epsilon'$ or more. By Markov's inequality, the probability is at most the weight of the rest divided by $\epsilon'$.

**Naming.** Fix a good $`\gamma_{-}`$ and any $`g_{-}`$. Call a candidate $\varphi$ *alive* if $`g_{-}`$ agrees on a whole set $S$ of it. Then $\varphi\in\Lambda$, and $\partial\varphi=0$. Let $E$ hold the points of $S$ that it misses. With $E$ in place of $E_0$, the events of kind 4 say that a response agrees on $S$, and by Lemma 4 they have codimension at least $p+|E|$. For the second event this holds when $\ker S\ne 0$, which is all that the proof of Lemma 4 needs. Each point dropped lowers the codimension by at most 1, so for any $m$ points $E_0$ of $E$ these events are not discarded.

Two alive candidates put their plane in $\Lambda$. So by (c), at most one high member of $`\mathcal{H}^{*}`$ is alive. And by Lemma 10(i) and (iii), any two alive low candidates form a pair in a cell, whose plane $z$ meets.

Let $`\varphi^{*}`$ be the candidate of largest $\mathrm{wl}$ among those that are alive, low and unflagged, if there are any. As the load is below 1, the flagged ones have $`\sum\mathrm{wl}<1`$. Each pair of unflagged ones adds $`2\mathrm{wl}_1\mathrm{wl}_2`$ to the load, so as in section 3, those other than $`\varphi^{*}`$ also have $`\sum\mathrm{wl}<1`$. None of these weights reaches its cap, so the alive low candidates other than $`\varphi^{*}`$ have $`\sum\mathrm{ch}_1<2\epsilon'`$.

**Bad second projections.** Fix a final claim. Call $`\gamma_{+}`$ bad in three cases, whose probabilities add up to at most $`\epsilon_{+}`$.

- (e) The items of the rest that pass twice have total share at least 1. By (d), this has probability at most $\epsilon'$.
- (f) An item of kind 4 passes whose candidate is alive, is low or in $`\mathcal{H}^{*}`$, and is not $`\varphi^{*}`$. This has probability at most $`2\epsilon'+\max_{\mathrm{high}}\mathrm{ch}_1`$.
- (g) Some $g$ has $`GDg=\gamma_{+}\Gamma`$ for $`\varphi^{*}`$, and the $`\gamma_{+}`$ for which this happens have codimension at least $\min(r_0+1,c')$. This gives the last term.

**The conclusion.** Suppose that no challenge is bad, and that both responses agree on a set $S$ of $A$ points.

If $S$ is not whole, then by section 3 it contains items of kind 1 or 2 of total share at least 1. They all pass twice, against (b) or (e). If $S$ is whole but $\ker S=0$, then $`\bar{A}=\mathrm{cost}\,S\le\mathrm{cost}_0S+e'`$. So $S$ is an item of kind 3 that passes twice, again against (b) or (e).

So $S$ is whole and $\ker S\ne 0$. Its fraction is alive and has an item of kind 4 that passes twice, and (e) and (f) leave only $`\varphi^{*}`$. The equation in (g) then holds, and dropping all of $E$ from Lemma 4 shows that its codimension is at least $p+\deg G$. Hence $`p+\deg G<\min(r_0+1,c')`$. So $p\le r_0$, and the gap forces $G=1$, which says that $`\varphi^{*}`$ satisfies the final claim. Finally $`|E|\le\mathrm{cost}_0S\le r`$, and $`\ker S\subseteq\ker_0S\subseteq B[X]\varphi^{*}`$. ∎

## S5. Parameter sets

Group 5 of section 9 has 54 staggered parameter sets, sized for 130 to 132 bits per round. Some of those bits come from *grinding*, a proof of work before a challenge: 17 at the sample and the first projection, 17 to 26 at the second and 20 to 30 at the query points. [We compute](../../code/short-proofs/projected-quotient-staggered/certificate.cpp) that $\epsilon_1$, $`\epsilon_{-}`$ and $`\epsilon_{+}`$ supply the others in every set.

Their $e$ is [59 to 67%](../../code/short-proofs/projected-quotient-staggered/saving.py) of the least that the unstaggered bound (Theorem 1G) allows with two projections, at the same $n,k,A$ and target. Holding $A$ fixed flatters us slightly. For 23 of the sets, group 1 has an unstaggered set with the same $n,k,Q$ and number of queries. Its $A$ is lower by 2 to 8%, which is worth 0.2 to 1.2 bits at the queries.

With one projection the unstaggered bound is vacuous on these sets, since the first term of $`\epsilon_{\gamma}`$ [exceeds 1 at every cutoff](../../code/short-proofs/projected-quotient-staggered/saving.out). Where one projection suffices, it can beat staggering: in the main page's running example, the answer and one response take 767 symbols, and two responses alone take 826.

The block proofs in Appendix A of [the page on terminals](recursive-backend-block-proof.md) use three of these sets for their last layers.

| Set | $n$ | $k$ | $A$ | $\log_2Q$ | $e$, unstaggered | $e$, staggered | Bytes saved | Whole proof, kB |
| --- | --- | --: | --: | --: | --: | --: | --: | --: |
| 1 | $2^{23}$ | 450 | 708 | 23 | 565 | 348 | 624 | 17.7 |
| 2 | $2^{23}$ | 390 | 609 | 24 | 478 | 289 | 567 | 18.4 |
| 3 | $2^{24}$ | 240 | 395 | 24 | 330 | 221 | 327 | 15.6 |

For these three [we compute the errors in rationals](../../code/short-proofs/projected-quotient-staggered/exact_rows.py), with $r_0=c'-1$ and $\epsilon''=2^{-119}$. The low types are those within the bounds shown that have $k+2p+m\le A$. Since $\xi$ is drawn from all of $K$, we take all generators for $K^{\circ}$ and add $2Q^{-e/2}$ to $\epsilon_1$. The table gives $-\log_2$ of $\epsilon'$, and the bits that both this program and Lean certify for each error, for uniform challenges. In set 3 the program finds more, 234.2 bits for $\epsilon_1$ and 116.6 for $`\epsilon_{-}`$. Other choices of the free parameters trade one error against another.

| Set | $e',c'$ | $\rho,\rho_1,\rho_2$ | Low types: $p,m$ at most | $\epsilon'$ | $\epsilon_1$ | $`\epsilon_{-}`$ | $`\epsilon_{+}`$ |
| --- | --- | --- | --- | --: | --: | --: | --: |
| 1 | 75, 5 | 220, 33, 212 | 91, 59 | 115 | 170.4 | 116.6 | 112.9 |
| 2 | 65, 5 | 184, 27, 176 | 84, 56 | 118 | 137.5 | 116.5 | 116.2 |
| 3 | 60, 5 | 134, 33, 131 | 46, 36 | 118 | 215.0 | 116.5 | 116.2 |

All three rounds attain 132 bits with 17 bits of grinding before each challenge (19.1 before $`\gamma_{+}`$ in set 1). The costliest cell has $t$ between $0.49k$ and $0.53k$, in keeping with S1.

Two of the proofs in Appendix A of the page on terminals also stagger a hidden layer, with $k=900$ and $k=1{,}134$. These layers, the last layers of the other three proofs in that page's Section 2, and the layers of the terminals for the recursive design are not among the 54. [That page's scripts](../../code/short-proofs/recursive-backend-block-proof/bounds) bound their errors.

### From the theorem to a proof

Section 9 says what else a layer must meet. Its inner protocol must be sound for fractions, and its later rounds must meet the conditions of section 4. The layers with sets 2 and 3 use Merkle trees that are sorted by hash value, and so need Hypothesis C of section 5, a cap on the number of columns that a cheater can open. The figures here leave out the errors of $\Pi$ and take the challenges to be uniform. [The page on terminals](recursive-backend-block-proof.md) counts the inner rounds and states the hash format, from which every challenge is drawn, long ones included. Its analysis uses the random-oracle heuristic once for each layer.

**Rebuilt responses.** The verifier can work out both responses at the query points $T$ from the opened columns, so the prover need only send the points, in the order drawn, and the shorter polynomials that come from dividing the responses by $Z_T$. The verifier must then rebuild all of $`g_{-}`$ and hash it before the first challenge of $\Pi$, do likewise with $`g_{+}`$ before the query points, and test that the points drawn are those sent. Hashing only what was sent would not do, since any polynomials of the allowed degree would then pass at the points drawn. For a verifier that hashes the whole responses, the Lemma (rebuilt messages) of section 4 carries the bound over at no cost.

### Lean

[The main page's Lean development](../../lean/short-proofs/projected-quotient-testing) checks forms of Lemmas 9 and 10, Theorem 5 (`staggered_test_form`) and Theorem 6 (`staggered_compiled`), with an instance at set 1 that takes the polynomial commitment of section 4 as inner protocol (`staggered_commitment`). It defines the degree of a plane by a reduced basis, and does not model the extractor's running time. It certifies the errors in the last table (`staggered_rows_hold`). For all 54 sets it certifies the bits that we ask of those three rounds before grinding, which it takes as inputs (`staggered_layers_hold`), and that the query round reaches its target with grinding (`staggered_points`). Rebuilt responses are outside it. The [code folder](../../code/short-proofs/projected-quotient-staggered) also runs the steps of the proof as an algorithm over small fields.
