# Release, then absorb: further tools for merging proofs

This page continues [Release, then absorb](../recursion/release-then-absorb.md), which we call the main page. There the holder of a secret *releases* a claim whose witness is public. Strangers then *absorb* it without the secret: they merge it with others, *cut* it out of a merge again, or close it in a final proof. An absorber owes three things. The *link* ties the released data to the commitments, and *provenance* shows that the challenges came after them. The *weights* are the coefficients of the check, which depend on each prover's own challenges.

The main page states several side results briefly. Here are their constructions and proofs, in eight Parts that can be read separately. The easiest to take elsewhere are the two lattice tests. Both need a large enough modulus. Theorem V gives a test that an extracted fraction of bounded norm, on up to 1,360 rows, is an integer vector. For 10 columns of 390 rows its challenge has about 3,600 bits, where a shortness test takes 61,600. Theorem J bounds the Euclidean norm of a vector of any length within a factor of about 310 at error $2^{-133}$, from weights of rank one.

| Part | Subject | On the main page |
|-|-|-|
| A | A hash-based proof with three or four challenges | Theorem 33 |
| B | Extraction from nested hash-based batches | Theorem 44 |
| C | An integrality test with a short challenge | Lemma 29, Theorem 30 |
| D | A shortness test in the Euclidean norm | Lemma 31 |
| E | Hidden queries with digests in place of messages | Theorem 13 |
| F | What weights cost, and how advice helps | Theorem 35 |
| G | How large a history a prover can exhibit | Theorems K4 and 38 |
| H | Turning, releasing and masking in a lattice merge with two challenges | Theorem 16 |

A few terms recur. Merges form a tree, whose leaves are wallet proofs. A *slot* is a child's position in a node. A *record* is what is kept of a proof, and its *body* is what merging drops. Soundness is mostly argued round by round: a false claim makes the transcript *doomed*, and it stays doomed unless a challenge falls in a small *bad* set.

A lattice merge ends in a fold $z=\sum_jc_jW_j$ of committed columns. Two answers whose challenges differ only in $c_j$ give the extractor a quotient of differences $\bar z/\bar c$, which we call a *view* of column $j$. Section A of [the extraction theorem for such folds](../recursion/release-then-fold-extraction.md) has six conditions, F0 to F5, of which we use three often. F1 says that two such answers give a view. F2 says that two different views of one column solve Module-SIS. F3 says that the views yield a witness unless some challenge was bad.

Results numbered above 10, and Theorem K4, belong to the main page unless another page is named. Where it states the same result, its hypotheses apply here too. Symbols are local to their Part. The proofs cover classical attackers unless a Part says otherwise, and figures in bits treat the hashes as ideal.

## Part A. A hash-based proof with three or four challenges

When validators derive a proof's challenges themselves, each challenge leaves a digest on chain, so it pays to have few. This Part gives the protocol behind Theorem 33. It is an interactive oracle proof (IOP) for repeated bit circuits, with one Merkle root and either four challenges (P4) or three (P3). We prove its round-by-round soundness and zero knowledge.

Two tricks replace the rounds of a sumcheck. The first evaluates committed polynomials in one message. Suppose that $U_1$ and $U_2$ have coefficients in a small field, and the verifier wants $\alpha_1U_1(P)+\alpha_2U_2(P)$ in the large field that $P$ generates. Write each $\alpha_i$ as $\mu_i(P)$, for a short polynomial $\mu_i$ over the small field, and let $\pi$ be the minimal polynomial of $P$. The prover sends $G=\mu_1U_1+\mu_2U_2+\pi\mathsf{R}$, where $\mathsf{R}$ is a committed mask. The verifier checks this identity at the opened columns, and $G(P)$ is the value that it wanted.

The second trick checks many products at once. The constant term of $`a(\zeta T)\,b(1/T)`$ is $\sum_j\zeta^ja_jb_j$. If the products $a_jb_j$ are committed too, this is a linear function of committed data. So the prover sends $`a(\zeta T)\,b(1/T)`$ without its constant term. The verifier fills in that term by the first trick, and tests the result at one random point. [Bootle et al.](https://eprint.iacr.org/2016/263) check arithmetic circuits through such a constant term.

### Rows and readings

Let $`K=\mathbb{F}_{2^s}`$, with a basis $b_u$ over $`\mathbb{F}_2`$ and the trace-dual basis $\beta_u$. Let $F$ be an extension of $K$ of degree $c$, put $f=sc$, and let $F^\circ$ be the set of elements of degree $f$ over $`\mathbb{F}_2`$. The prover commits to *rows* $U_i\in K[X]$ of degree below $k=ek_0$. A *column* lists their values at one of $n$ nonzero points of $K$, which have distinct $e$-th powers.

For $E$ dividing $k$, a row splits into $E$-*strands*, $`U_i=\sum_{z<E}X^zU_{iz}(X^E)`$. A polynomial over $K$ also splits into binary *slices*, $U=\sum_ub_uU^u$. The first trick reads strands and slices as well as whole rows.

A *family* $\phi$ of readings has a width $E$, a point $P$, weights $\alpha$ in $F$, and one of the three types below. The type names a base field. Let $\pi$ be the minimal polynomial of $P$ over it, of degree $d$, and let $[\alpha]$ be the polynomial over it of degree below $d$ with value $\alpha$ at $P$. The family's message is

```math
G_\phi=\sum_i\Big(\sum_{z<E}X^{E-1-z}\mu_{iz}(X^E)\Big)U_i+\pi(X^E)\,\mathsf{R}_\phi,
```

of degree below $k+Ed$, where $`\mathsf{R}_\phi`$ is a uniform row. The verifier takes strand $E-1$ of it, called $y$, and reads a value $`\mathrm{val}_\phi`$.

| Type | Base field; $d$ | Multiplier $`\mu_{iz}`$ | Value |
|-|-|-|-|
| K | $K$; $c$ | $`[\alpha_{iz}]`$ | $`y(P)=\sum\alpha_{iz}U_{iz}(P)`$ |
| 2 | $`\mathbb{F}_2`$; $f$ | $`[\alpha_{iz}]`$ | $`y^u(P)=\sum\alpha_{iz}U^u_{iz}(P)`$, for each $`u<s`$ |
| T | $`\mathbb{F}_2`$; $f$ | $`\sum_u\beta_u[\alpha_{izu}]`$ | $`\mathrm{Tr}(y)(P)=\sum\alpha_{izu}U^u_{iz}(P)`$ |

The trace is taken on coefficients. These identities hold because $X^{E-1-z}X^{z'}$ lies in strand $E-1$ only for $z=z'$, binary multipliers commute with slices, and the two bases are dual.

### The relation and its masks

Put $T=X^e$. An $e$-strand $w_v(T)$ is called a *virtual row*, and $w[v,j,u]$ is its bit at position $j$ in slice $u$. Think of the $k_0=Rg$ positions as $g$ hash calls of $R$ rounds each, with $j=Rj_1+j_0$ for round $j_0$ of call $j_1$. At width $E=eR$ a virtual row falls into $R$ *sub-strands* of length $g$, one for each round. The relation has three kinds of constraint.

- **Gates.** There are $m$ *lanes*, each an AND gate that repeats at every position and slice: $`(A_lw)[j,u]\cdot(B_lw)[j,u]=C_{l,j_0}[j_1,u]`$. Here $A_l,B_l$ are $`\mathbb{F}_2`$-linear in the virtual rows, with a public row for constants, and $`C_{l,j_0}`$ is $`\mathbb{F}_2`$-affine in the sub-strands. These maps act bit by bit, at one position and slice, with coefficients that are the same in every slice.
- **Links.** A *word row* $y_o$ gathers bits of one call from many virtual rows. For $o=(\mathrm{cl},j_1)$, with $\mathrm{cl}$ one of $`N_{\mathrm{cl}}`$ classes, $y_o[z,u]=w[v(\mathrm{cl},z),Rj_1+j_0(\mathrm{cl}),u]$.
- **Glue.** There are $N_g$ affine equations over $`\mathbb{F}_2`$ among the words $y_o[\cdot,u]$ and public words, which hold bitwise in $z$.

The lanes are combined by interpolation. Place them at points $h_l\in K$, with Lagrange basis $L_l(Y)$ and vanishing polynomial $Z(Y)$. Put $`a_j^u=\sum_lL_l\,(A_lw)[j,u]+Z\,m_a[j,u]`$, and define $b_j^u$ likewise, with uniform virtual rows $m_a,m_b$. With $`C_l[j]=\sum_ub_uC_{l,j_0}[j_1,u]`$, the gates hold exactly when there are virtual rows $q_i$ such that

```math
E_j=\sum_ub_u\,a_j^ub_j^u+\sum_lL_l\,C_l[j]+Z\sum_{i\le m}Y^iq_i[j]
```

is zero for every $j$. The prover commits to these *quotient rows*, and to the following masks.

- $`M=TM_++T^{-k_0}M_-`$ and two constants $\mathrm{pad},\mathrm{pad}'\in F$. Each of $`M_\pm`$ and the pads takes $c$ virtual rows, in a basis of $F$ over $K$.
- A second row $`\mathsf{R}'_\phi`$ for each of the five families below, read on strand $E-1$. For $\mathsf{a}$ and $\mathsf{b}$ that strand is $m_a$ or $m_b$, with multiplier $[Z(r)]$. For the others the multiplier is 1, and the strand is zero for $\mathsf{pl}$ and $\mathsf{lin}$ and uniform of trace 0 for $\mathsf{gl}$. The remaining strands are uniform.
- A row $U_0$ over an extension $B_2$ of $K$.
- A *tail* of at least $t$ uniform coefficients in every row but $U_0$, $`\mathsf{R}_\phi`$ and $`\mathsf{R}'_\phi`$. A tail lies in strands or sub-strands that hold nothing else. Only the degree terms below may read it, and nothing reads those of the rows that hold $M$ and the pads, which hold no other data.

### The protocol

A cheating prover's columns need not come from polynomials of low degree. So the prover first sends a random combination of the rows, with short polynomials as coefficients. If it fits the columns on enough points, then with high probability the rows agree there with fractions that share a denominator of low degree. This early answer, the *pin*, singles out that tuple of fractions. Step 2 below tests that the ones that matter are polynomials.

From seeds $`(y_j,x_j)_{j\le r_0}`$ in $B_2$, put $z_i=\sum_jy_jx_j^{i-1}X^j$. The pin is $G_0=U_0+\sum_iz_iU_i$, of degree below $k+r_0$.

Let there be $w$ rows, and let $A=k+2r_0+1$ and $`A^*\ge\max(A,k+3r_0)`$. By Theorem 1 of [the seeded pin](seeded-polynomial-pin.md), the seeds are good except with probability

```math
\varepsilon_0=\Big(\frac{w}{|B_2|}\Big)^{r_0+1}\binom{n}{A}\Big/\binom{A^*-r_0-1}{k+r_0}.
```

For good seeds, if $G_0$ fits the columns on a set $\mathcal{S}$ of at least $`A^*`$ points, then $DU_i=P_i$ on $\mathcal{S}$, for polynomials over $K$ with $D\ne0$, $\deg D\le r_0$ and $`\deg P_i<k+r_0`$. The fractions $\hat U_i=P_i/D$ depend only on the columns and $\mathcal{S}$.

**Step 1.** The prover commits to the columns, as the oracle $\Pi_1$. Challenge 0 is the pin's seeds, and challenge 1 is nine values $r,\zeta,\eta,\kappa,\kappa',\gamma,\gamma',\theta,\theta'\in F$. P4 sends $G_0$ between the two. P3 draws both at once, and sends $G_0$ in the next step.

**Step 2.** Let $V$ index the virtual rows of data, words and quotients, together with $m_a$ and $m_b$, and write $a^u(r,T)=\sum_ja_j^u(r)T^j$. The prover sends all but the constant term of

```math
S=\kappa\sum_ub_u\,a^u(r,\zeta T)\,b^u(r,1/T)+\mathrm{pad}+M+\sum_{v\in V}\big(\gamma^{v+1}T+\gamma'^{\,v+1}T^{-k_0}\big)w_v,
```

with exponents from $-k_0$ to $k_0$. The last sum holds the *degree terms*, which push each $w_v$ against both ends of that range. Challenge 2 is a point $p$.

**Step 3.** The prover sends the messages of five families. Challenge 3 divides the points into $t$ *strata* of $n/t$ and picks one from each, and the prover opens those columns.

| Family | $E$, $P$, type | What it reads |
|-|-|-|
| $\mathsf{a}$ | $e$, $\zeta p$, 2 | $a^u(r,\zeta p)$ for every $u$ |
| $\mathsf{b}$ | $e$, $1/p$, 2 | $b^u(r,1/p)$ for every $u$ |
| $\mathsf{pl}$ | $e$, $p$, K | $\mathrm{pad}$, $M$ and the degree terms |
| $\mathsf{lin}$ | $eR$, $\zeta^R$, K | $C_l$ and $q_i$ in round $j_0$, at weights $\kappa\zeta^{j_0}L_l(r)$ and $\kappa\zeta^{j_0}Z(r)r^i$; the linked sub-strands, at $`\kappa'\theta'^{\,\mathrm{cl}}\eta^z`$; $\mathrm{pad}+\mathrm{pad}'$ |
| $\mathsf{gl}$ | $e$, $\eta$, T | the glue equations, at $\theta,\ldots,\theta^{N_g}$; slice $u$ of $y_o$, at $`\kappa'\theta'^{\,\mathrm{cl}}\zeta^{Rj_1}b_u`$; $\mathrm{pad}'$ |

The verifier rejects the challenges unless $\zeta p,p,\eta\in F^\circ$, $\zeta^R$ has degree $c$ over $K$, and $Z(r)\ne0$. It checks the definitions of $G_0$ and each $`G_\phi`$ at the opened columns. Last, with $\mathrm{pub}$ for the public terms of the relation, it checks

```math
S(p)+\mathrm{val}_{\mathsf{lin}}+\mathrm{val}_{\mathsf{gl}}+\mathrm{pub}=\kappa\sum_ub_u\,\mathrm{val}_{\mathsf{a}}^u\,\mathrm{val}_{\mathsf{b}}^u+\mathrm{val}_{\mathsf{pl}}.\tag{V1}
```

For an honest prover the links, the glue and $\mathrm{pad}'$ cancel in $`\mathrm{val}_{\mathsf{lin}}+\mathrm{val}_{\mathsf{gl}}+\mathrm{pub}`$. What remains is the missing constant term of $S$.

### Soundness and zero knowledge

**Theorem A1 (round-by-round knowledge).** Suppose also that $`A^*\ge k+r_0+Ed`$ for every family. Put $\nu=(s+1)r_0$ and

```math
\varepsilon'=\frac{2m+|V|+2k_0+N_{\mathrm{cl}}+N_g+2+(R+1)\nu}{|F^\circ|},\qquad\varepsilon_2=\frac{2k_0+6\nu}{|F^\circ|},\qquad\varepsilon_3=\Big(\frac{A^*-1}{n}\Big)^t.
```

An extractor that reads only $\Pi_1$, the seeds and $G_0$ has round errors $\varepsilon_0,\varepsilon',\varepsilon_2,\varepsilon_3$ for P4. Put $k^+=k+2r_0-1$. If $`A^{*2}>nk^+`$, its errors for P3 are $\varepsilon_0+\Lambda\varepsilon',\varepsilon_2,\varepsilon_3$, for every $\Pi_1$, where $`\Lambda=n(A^*-k^+)/(A^{*2}-nk^+)`$.

*Proof.* If $`|\mathcal{S}|<A^*`$, all $t$ points must fall in $\mathcal{S}$, and the AM–GM inequality over the strata gives $\varepsilon_3$. Otherwise the extractor solves one linear system for $\hat U$ and outputs its bits.

Fractions have strands and slices too, since $K(X)$ is free over $K(X^E)$ on $1,\ldots,X^{E-1}$ and $`K(T)=K\otimes\mathbb{F}_2(T)`$. Strands have as denominator the norm $N$ of $D$, of degree at most $r_0$. Slices have its norm $N_2$ to $`\mathbb{F}_2`$, of degree at most $sr_0$. Call $\hat U$ *valid* if the $w_v$, $v\in V$, are polynomials of degree below $k_0$ whose bits satisfy the relation, and suppose that it is not.

*Challenge 1.* Evaluate the formula for $S$ on $\hat U$, counting every mask strand that (V1) reads, and call the result $`S^*`$. Let $`v^*`$ be $`\mathrm{val}_{\mathsf{lin}}+\mathrm{val}_{\mathsf{gl}}+\mathrm{pub}`$ on $\hat U$, after excluding the $(R+1)\nu$ values that put $\zeta^R$ or $\eta$ at a pole. Let $\mathcal{L}$ be the span of $T^{-k_0},\ldots,T^{k_0}$. The transcript is doomed if $`S+v^*+S^*\ne0`$ for every $S\in\mathcal{L}$ without constant term. There are two cases.

Suppose that some $w_v$, $v\in V$, is not a polynomial of degree below $k_0$. Both $Tw_v$ and $T^{-k_0}w_v$ lie in $\mathcal{L}$ only if the exponents of $w_v$ lie in $[-k_0-1,k_0-1]\cap[0,2k_0]$. So the class of $`S^*`$ modulo $\mathcal{L}$ is a nonconstant polynomial in $(\gamma,\gamma')$ of degree at most $|V|$. Off its zeros, $`S^*\notin\mathcal{L}`$.

Otherwise the product and the degree terms lie in $\mathcal{L}$, and the latter have no constant term. The rest of $`S^*`$ is $\mathrm{pad}+M$ plus the last strand of $`\mathsf{R}'_{\mathsf{pl}}`$. If that sum is outside $\mathcal{L}$, so is $`S^*`$. If it is in $\mathcal{L}$, the constant term of $`S^*+v^*`$ is

```math
\kappa\sum_j\zeta^jE_j(r)+\kappa'\sum\theta'^{\,\mathrm{cl}}\eta^z\zeta^{Rj_1}(\text{link defect})+\sum\theta^i\eta^z(\text{glue defect}),
```

plus mask terms free of $\kappa,\kappa',\theta$. Here $E_j$ has degree at most $2m$, and $E_j(h_l)=\sum_ub_u(\text{gate defect})$. Defects are bits and the monomials are distinct, so some coefficient is a nonzero polynomial in $(r,\zeta,\eta,\theta')$. Apply the Schwartz–Zippel lemma to it, and then to $(\kappa,\kappa',\theta)$, in which the degree is at most $N_g+1$.

*Challenge 2.* The nonzero fraction $`S+v^*+S^*`$ becomes a Laurent polynomial when multiplied by $N_2(\zeta T)N_2(1/T)N(T)$, with exponents from $-k_0-sr_0$ to $k_0+(s+1)r_0$. Exclude its nonzero roots, at most $2k_0+3\nu$, and the poles, at most $3\nu$.

*Challenge 3.* Let $`G^*_\phi`$ be the formula for $`G_\phi`$ on $\hat U$. If some $`G_\phi\ne G^*_\phi`$, then $`D(G_\phi+G^*_\phi)`$ is a nonzero polynomial of degree below $`A^*`$, and it vanishes wherever the check holds in $\mathcal{S}$. Otherwise all values are those of $\hat U$, as $\pi$ times the mask vanishes at $P$ off the poles. Then (V1) says that $`(S+v^*+S^*)(p)=0`$, which we excluded.

*Three challenges.* In P3 the prover chooses $\hat U$ after challenge 1, but from a short list. List the tuples of such fractions that agree with all the columns on at least $`A^*`$ points. For two different tuples, some $`P_iD'-P'_iD`$ is nonzero, has degree at most $k^+$ and vanishes on $\mathcal{S}\cap\mathcal{S}'$. Corrádi's bound on sets with small intersections, applied to subsets of exactly $`A^*`$ points, leaves at most $\Lambda$ tuples. The list is fixed by $\Pi_1$, and erased columns only shrink the domain. Call the joint challenge bad if the seeds are bad, or if the nine values are bad for some invalid tuple of the list. That has probability at most $\varepsilon_0+\Lambda\varepsilon'$. For good seeds the tuple that $G_0$ pins is on the list, and the argument goes on as before. ∎

Call the challenges *good* if the verifier accepts them and each tail has rank $t$ on the opened points. Anyone can test this, and the prover otherwise tries the next nonce. A tail that fills a whole $e$-strand always has rank $t$, since the points have distinct nonzero $e$-th powers.

**Theorem A2 (zero knowledge).** Let $e,c\ge2$, $k_0\ge f+t$, $g>c$ and $eR>t$, and let $U_0$ be uniform of degree below $k+r_0$. On good challenges the protocol has perfect special honest-verifier zero knowledge.

*Proof.* Fix the witness. Each line below pairs fresh masks with a part of what the verifier sees. No part reads a later mask, and once the earlier masks are fixed, the part is an $`\mathbb{F}_2`$-affine image of its own, onto a set that the earlier parts determine. So the parts are uniform in turn, and a simulator samples them in this order.

| Masks | What they make uniform |
|-|-|
| $m_a$, $m_b$ | $`\mathrm{val}_{\mathsf{a}}`$ and $`\mathrm{val}_{\mathsf{b}}`$, as the $Z(r)P^j$ span $F$. The quotient rows are now fixed |
| Tails of the data, word and quotient rows | The openings of those rows |
| $\mathrm{pad}'$, then $\mathrm{pad}$, then $M$ | $`\mathrm{val}_{\mathsf{gl}}`$, then $`\mathrm{val}_{\mathsf{lin}}`$, then $S$. Now (V1) fixes $`\mathrm{val}_{\mathsf{pl}}`$ |
| Tails of the rows of $M$ and the pads | The openings of those rows |
| The rest of $`\mathsf{R}'_\phi`$, for $\phi=\mathsf{a},\mathsf{b},\mathsf{gl},\mathsf{lin},\mathsf{pl}$ | Its own openings and the rest of $`G_\phi`$ modulo $\pi(X^E)$, as shown below |
| $`\mathsf{R}_\phi`$, then $U_0$ | The quotient of $`G_\phi`$ by $\pi(X^E)$, then $G_0$ |

Only the fifth line needs an argument. The ring $K[X]/\pi(X^E)$ is free over $K[Y]/\pi(Y)$, for $Y=X^E$, on $1,\ldots,X^{E-1}$. The value $`\mathrm{val}_\phi`$ fixes the last coordinate of $`G_\phi`$ for types K and 2, and its trace for type T. The row $`\mathsf{R}'_\phi`$ adds its strand $z$, times a unit, to coordinate $z$. Write each free strand as $c_z+\pi h_z$ with $`\deg c_z<d`$, which its length allows: $k_0\ge f+t$ at width $e$, and $g>c$ at width $eR$. The $c_z$ make the other coordinates uniform, and for $\mathsf{gl}$ the residue of the last strand is uniform of trace 0, because $\pi$ is binary. The $h_z$ change only the openings, by $\pi(x^E)\sum_zx^zh_z(x^E)$ at a point $x$. Here $\pi(x^E)\ne0$, as $c\ge2$ leaves $\pi$ no root in $K$. At width $e\ge2$, the polynomial $h_0$ has $t$ free coefficients and the $x^e$ are distinct. At width $eR$, the constant terms of $h_0,\ldots,h_{t-1}$ are free because $eR>t$, and the $x$ are distinct. Either way the openings are uniform. The order of the families matters only in that $`G_{\mathsf{pl}}`$ reads $`\mathsf{R}'_{\mathsf{a}}`$ and $`\mathsf{R}'_{\mathsf{b}}`$.

The column checks then fix the openings of $`\mathsf{R}_\phi`$ and $U_0$, which need not be sent. ∎

### Other shapes

Both theorems are about the *base shape* above. The main page prices shapes with some of the following changes, at [83 to 101 kB](../../code/recursion/release-then-absorb/few_challenges.out) for a spend of 288 hash calls. Its lemma on sharper round errors sketches their soundness when $k_0\ge64$, and their zero knowledge is open.

- **Merged messages.** Families with coprime moduli $\pi(X^E)$ share one message and one mask row. Each family's multipliers are scaled by the product of the other moduli, and its value is read modulo its own after dividing by that cofactor. The excess degrees $Ed$ add up. The verifier must reject moduli that are not coprime, and the cofactor's inverse must move into the multiplier before an absorber can share weights.
- **Lane groups.** Disjoint sets of lanes share one quotient. Each has its own $a$ and $b$, read at its own points and weighted by the inverse of its vanishing polynomial at $r$. A false gate then gives $E_j$ a pole.
- **Short rows.** A small $k_0$ needs several rows $m_a$, $m_b$ and $\mathsf{R}'$, at weights $Z(r)r^i$.

Theorem A2 is about the oracle proof. Under a Merkle root the leaves need salts, 32 bytes each in the sizes above, and hiding also rests on the hash. In every shape, two answers from the same randomness leak. So a prover that can be reset must derive its randomness from a secret seed and its whole input, including a tag that fixes the prover's build and the hashes, and always take the least valid nonce. As in Proposition 7 of [another proof with three challenges](three-coin-bit-iop.md), this adds the advantage against the PRF that expands the seed, once for each seed.

## Part B. Rewinding nested hash-based proofs

Theorem 44 extracts the wallets' witnesses from a *tower* of hash-based batch proofs without cuts, each of which proves the checks of those below it. Circuits compute the Merkle hash, so the extractor cannot watch its queries and has to rewind. The proof must then show that the reruns mostly agree with one fixed string, or else yield a collision.

This Part recalls that theorem's model, and supplies its instances and the bound on missed symbols. The theorem has only a proof sketch, and what rests on it inherits that.

### The model

The random oracle $G$ appears in no relation. Of the Merkle hash we assume collision resistance against expected-time algorithms, and nothing about multicollisions. One run holds the attacker, the honest parties, the simulator and the validators. It takes strict time $T$, makes $Q$ queries and can be rewound as a whole. At the top of the tower is a final proof, whose extractor needs no rewinding.

A node is a public-coin IOP, and its *stub* is what stays on chain. A message is either *clear*, in the stub, or *hidden*, with its digest in the stub, or a Merkle *tree* of symbols with a hidden root. The positions read depend only on the challenges $\rho_i$, which come from

```math
y_1=(\mathrm{id},\mathrm{level},\mathrm{instance},\mathrm{stub}_1),\qquad y_i=(\mathrm{tag}_{i-1},\mathrm{stub}_i),\qquad G(y_i)=(0^{b_i},\mathrm{tag}_i,\rho_i).
```

A leaf's instance is $G(x)$, for its statement $x$, with the public values $\mathrm{pub}$ that its check reads. An inner node's lists the type and the *name* $G(\mathrm{rec})$ of every slot. The record $\mathrm{rec}$ holds the level, $G(x)$ or $`\mathrm{tag}_1`$, the values $\mathrm{pub}$, the stub, the challenges and the last tag. The rest of verification is $\mathsf{Check}(\mathrm{rec},\mathrm{body})$, which makes no query.

Theorem 44 defines the *needed* nodes. The verifier rebuilds their records from the first query on, they are unsimulated, there is one for each $y_1$, and each has an assigned parent unless the final proof opens it. It also requires that the run be *proper*, meaning that the names, tags and values $G(x)$ that the verifier recomputes were answered before use and do not collide. Its term $4QT/2^{256}$ pays for this. If the run is not proper, or if the final proof's extractor fails on a node that the final proof opens, nothing is needed.

A *fork point* $s_i$ is the history up to the $b_i$ zero bits of an answer in round $i$. There are $`Q'_i=Q_i2^{-b_i}`$ of them in expectation, with $Q_i$ the number of queries for round $i$ of the level, and the sum of all the $Q_i$ is at most $Q$. A continuation of $s_i$ is *useful* when some needed node uses this query and the extractor finds, for that node, a body passing $\mathsf{Check}$ in the word read from the node's assigned parent, or in the output of the final proof's extractor if that proof opens the node.

The analysis compares runs with references that are never computed. Let $\tau_i$ be the tuple of all hidden messages and roots up to round $i$. It is *major* at $s_i$ if it has more than half of the useful mass. At each position of a tree, the reference $`\Pi^*(s_i)`$ holds the heaviest symbol among the useful continuations that have the major tuple and read there, or an erasure if none does. A useful run is *faithful* if its tuple is major in every round that is not clear and its reads agree with $`\Pi^*`$. In a faithful run the IOP verifier accepts messages that were fixed before their challenges.

Theorem 44 has two ways to read a node's committed word over reruns. *Reading (F)* gathers symbols of the node's first tree. *Reading (S)* gathers random linear combinations of the word, which the node shows in the clear.

Each node must meet the two hypotheses of Theorem 44.

- **One word.** The verifier rejects erasures. The transcript through some message $i_0$ determines a word $\omega$ or $\bot$, not necessarily efficiently. Each prefix determines a set $`\mathrm{Bad}_i`$ of density at most $\varepsilon_i$. Acceptance with no bad challenge implies that $\omega$ is a word that satisfies the node's relation, and that the combinations shown under reading (S) are true of it. At an inner node, the relation says that the part of $\omega$ for each slot not typed as empty passes $\mathsf{Check}$ on the named record.
- **Decoding.** A challenge $\rho_q$ with $q\ge i_0$ picks one position of the first tree from each of the $t$ strata of a fixed partition. If no earlier challenge is bad, then either acceptance needs a bad $\rho_i$ with $i\ge q$, or a set of *clean* positions is fixed before $\rho_q$. In the second case a decoder finds $\omega$ from $x$, $\tau_q$ and any $a_0+2e$ symbols, at most $e$ of them unclean. To accept after reading an unclean one needs some $\rho_i$, $i\ge q$, in a set of density at most $`\varepsilon'_i`$. We call those challenges the *tail*.

### Instances

Two instances name their word by a *pin*: an early message $g$ that singles out fractions $P_i/D$ for the committed rows $U_i$, with $\deg D\le r$ and $`\deg P_i<k+r`$, as in Part A. They are the row proof in Section D of [cross-prover batching](../recursion/cross-prover-batching.md) and the polynomial commitment PP of [the short block proof](short-block-proof.md). The proofs of Theorem D1 and Theorem PP on those pages give one word. The positions come last, and the clean ones are those where $g$ fits. The row proof has no tail. When PP hides its messages and columns in a further table, as in the third proof of Section G of [the short batch proof](short-batch-proof.md), its tail is the challenge that combines the column checks, of density $1/|K|$ over the challenge field $K$.

For decoding, the decoder solves $`D'U_i=P'_i`$ at the given points, with $D'\ne0$, $\deg D'\le r+e$ and $`\deg P'_i<k+r+e`$. If $\Lambda$ is the vanishing polynomial of the unclean points, $(\Lambda D,\Lambda P_i)$ is a solution. For any other, $`\Lambda(P'_iD-P_iD')`$ vanishes at all the points and has degree below $k+2r+2e$. So $a_0=k+2r$ suffices.

The third instance is the inner batch proof in Lemma 1 of the short block proof, under that page's Assumption (row form). Here $i_0=1$, the word comes from unique decoding, and $a_0=k$. Erased symbols count as 0, and a position is clean if it agrees with the codeword. Each folding round gains the bad event that an unclean column folds onto the codeword, which adds $n_0/(4|K|)$ for $n_0$ columns at rate $1/2$, or 0.3 bit. A next-level word other than the true fold is the first case of decoding. The tail is the batching challenge, the later rounds and the next level's queries.

### Collecting enough symbols

Reading (F) of Theorem 44 rewinds to $s_q$ and gathers symbols of the first tree, which has $l$ in all. Each rerun shows $t$ of them, but fewer are new as the table fills. So we fix in advance how many to keep from each: integers $j_1,\ldots,j_S\in[1,t]$. Before draw $n$ the table holds $`a_n=t+j_1+\cdots+j_{n-1}`$ symbols, and we require $`a_{S+1}=a_0+2e`$.

On a useful run with tuple $\tau$, the extractor first draws one useful continuation of $s_q$. If its tuple differs, the extractor has two tuples under the same digests, and stops. Otherwise it starts the table with the run's own $t$ symbols and draws $S$ useful continuations with tuple $\tau$. From draw $n$ it keeps exactly $j_n$ symbols at new positions, or *misses* if there are fewer. Then it decodes.

Let $e_n$ bound, for every set of $a_n$ positions, the probability that $\rho_q$ picks fewer than $j_n$ outside the set. The miss mass of Theorem 44 is $\kappa=\sum_ne_n$.

**Lemma (miss mass).** (a) At every fork point $s_q$, the probability that the run is useful and its reading misses is at most $\kappa$. (b) Let $\rho_q$ pick one uniform position from each of $t$ strata independently, and let their sizes be $\sigma_1\le\cdots\le\sigma_t$. With $u=t-j_n+1$, one can take

```math
e_n=\binom{t}{u}\frac{(a_n/t)^u}{\sigma_1\cdots\sigma_u},
```

which is $\binom{t}{u}(a_n/l)^u$ for equal strata.

*Proof.* (a) Let $`P_\tau`$ be the mass of useful continuations with tuple $\tau$, and $`P=\sum_\tau P_\tau`$. The draws are entered with $\tau$ with probability $`P_\tau^2/P`$. Draw $n$ is independent of the table before it, so it misses with probability at most $`e_n/P_\tau`$. Sum over $\tau$ and $n$.

(b) A miss puts at least $u$ positions in the table. Let the table have $x_i$ points in stratum $i$. The union bound over sets $I$ of $u$ strata is $`\sum_I\prod_{i\in I}x_i/\sigma_i`$. This is at most the $u$-th elementary symmetric sum of the $x_i$, divided by $\sigma_1\cdots\sigma_u$. Maclaurin's inequality bounds that sum by $\binom{t}{u}(a_n/t)^u$. ∎

With $u=t$, the formula bounds the probability that all $t$ positions fall in a given set of $a_n$. That is the error of the position challenge under unequal strata. Both bounds survive if the verifier rejects some draws, but a redraw or a biased map from oracle bits to positions multiplies them by the largest ratio of a tuple's probability to the uniform one.

## Part C. An integrality test with a short challenge

Rewinding a lattice fold gives a fraction, where we want a short integer vector. [The four-challenge merge](../recursion/four-coin-merge-node.md) closes that gap with a shortness test, whose challenge has about 61,600 bits for its 10 columns of 390 rows. But the merge also claims the norm of each column, and a claim that holds modulo $q$ is already true of the fractions. So it is enough to test that they are integers, and that takes about 3,600 bits. The price is a longer output, of 4,904 values against 1,412.

We follow Sections E and F of that page, with $\Theta$ for its $\Omega$. The ring is $R=\mathbb{Z}[X]/(X^{128}+1)$, with conjugation $`*`$, constant term $\mathrm{ct}$, all-ones element $\mathsf{J}$ and $Y=X^{16}$. The field $K\subset R_q$ has $q^4$ elements and is fixed by $`*`$. There are $k$ columns $s_j\in R^n$, of $N=128n$ *cells* (coefficients) each, with commitments $U_j=As_j$. Each block of rows comes with a norm claim $`h=\sum ss^*`$. Fold challenges are ternary of weight 36, with operator norm at most $\Theta=14$, and the response has norm at most $\beta$. That page's inequalities (W1) to (W3) keep various integers below $q$.

### The test

Modulo 101, the fraction $1/2$ is $-50$. This is typical: a fraction with a small numerator and denominator is either an integer or huge modulo $q$.

A view $s=\bar z/\bar c$ has $\Vert\bar z\Vert_2\le2\beta$ and $\Vert\bar c\Vert_1\le\gamma=72$. We read it in the fraction field of $R$, where F2 makes it unique, and write $\tilde s$ for its class modulo $q$. Its *real norm* is that of its rational coefficients. The next two results are Lemma 29 and Theorem 30.

**Lemma G (gap).** (a) If $`h+h^*=2\sum\tilde s\tilde s^*`$ modulo $q$ on a block, $h$ passes the merge's norm check and (W2) holds, then $`\mathrm{ct}\,h=\Vert s\Vert_2^2`$ over $\mathbb{Q}$. For a block of bits, read $2s-\mathsf{J}$ for $s$. (b) If $\bar cu\in R$ and $`\Vert\bar cu\Vert_\infty\le\nu`$, then either $u$ is the centered lift of $\tilde u$, or $`\Vert\tilde u\Vert_\infty\ge B^*=(q-\nu)/\gamma`$.

*Proof.* (a) By (W2), the congruence $`\bar c\bar c^*(h+h^*)=2\sum\bar z\bar z^*`$ holds in $R$. Divide, and take constant terms. (b) The element $\bar c\cdot\mathrm{lift}(\tilde u)-\bar cu$ is zero modulo $q$, so if it is below $q$ it is zero. ∎

If a column has a fractional entry, a random subset sum of it is fractional at least half of the time. We need 134 such sums, but the subsets need not be independent: shifts of one bit string will do. By Lemma G a fractional sum is huge, and two layers of random polynomials compress the sums while keeping it visible.

The test, T3, has layers of lengths $(D_0,D_1,D_2)=(134, 213, 134)$. Its signs $\sigma_t$ are the public Rudin–Shapiro sequence, whose prefixes are polynomials of small modulus on the unit circle. The challenge consists of bits $`x_0,\ldots,x_{n+D_0-2}`$, eight polynomials $`a'_e=\sum_{t<D_1}\sigma_t(\mathrm{bit}_{et}-\epsilon_e)T^t`$ with one more bit $\epsilon_e$ each, and for each column a polynomial $a_j$ of the same form with $D_2$ terms. Write $u[e]\in\mathbb{Z}[Y]$ for the coordinates of $`u=\sum_{e<16}X^eu[e]`$. With $i$ running over the tested rows, put

```math
u_{jt}=\sum_i\sigma_{i+t}x_{i+t}s_{ji},\qquad w_{je}=\sum_{t<D_0}T^{2t}\big(u_{jt}[2e]+T\,u_{jt}[2e+1]\big),
```

```math
y=m+\sum_{j,e}a_ja'_ew_{je}.
```

Nothing is reduced in $T$, and the verifier checks that $`\Vert y\Vert_\infty\le\eta`$ modulo $q$. The offset $m$ is 0 in the merge, and leaves room for a mask. The output $y$ has $8\times613$ values.

**Theorem V (integrality).** Fix the views, and any $m$ modulo $q$. Let column $`j^*`$ have a tested entry outside $R$, and real norm at most $S$ on its tested rows. Nothing is asked of the other columns. Take $\tau=2^{16.7}S$ if $n\le1100$, or $\tau=2^{17.2}S$ if $n\le1360$, and suppose that

```math
12\gamma(\eta+\tau)+2\beta\sqrt n<q.\tag{W1′}
```

Then $`\Vert y\Vert_\infty\le\eta`$ has probability at most $2^{-D_0}+2^{-D_2}+\frac12(3/2)^{D_2}2^{-D_1}+2^{-140}$, which is below $2^{-132.7}$.

*Proof.* (1) *Some sum is fractional.* Let $P$ be a prime at which column $`j^*`$ has a pole, $\pi$ a uniformizer, $J$ the largest order of a pole there, and $`i^*`$ the last row of that order. Fix all bits but $`x_{i^*+b}`$, $`b<D_0`$. The matrix $`(\pm\pi^Js_{j^*,i^*+b-t})_{t,b}`$ lies in $P$ above the diagonal and has units on it. So two strings that make every $`u_{j^*t}`$ integral differ by a ternary vector in $P^J$, which is zero. This gives the term $2^{-D_0}$.

(2) *The output shows it.* Fix $x$, and let $t_0$ be least with $`u_{j^*t_0}\notin R`$. By Lemma G(b) with $\nu=2\beta\sqrt n$, some pair $`e^*`$ of its coordinates has a coefficient of size at least $`B^*`$. Write $`w=w_{j^*e^*}=w_{\mathrm{lo}}+T^{2t_0}w_{\mathrm{hi}}`$, where $`w_{\mathrm{lo}}`$ is integral. Fix the whole challenge but the $D_2$ bits of $`a=a_{j^*}`$ and the $D_1$ bits of $`a'=a'_{e^*}`$, so that $y=aa'w+av+a'v'+v''$. Say that a pair $(a,a')$ *counts* if it passes and $`\Vert aa'w_{\mathrm{lo}}\Vert_\infty\le\tau`$.

For fixed $a'$, subtract the least counting $a$ from each of the others. This gives distinct ternary $\delta$ whose first nonzero coefficient has a prescribed sign, with $`\Vert\delta(a'w+v)\Vert_\infty\le2\eta`$ and $`\Vert\delta a'w_{\mathrm{lo}}\Vert_\infty\le2\tau`$. If one $\delta$ served two values of $a'$, with difference $\delta'$, then $`\Vert\delta\delta'w_{\mathrm{hi}}\Vert_\infty\le4(\eta+\tau)`$. Lemma 1 of the four-challenge merge would then bound the two lowest coefficients of $`w_{\mathrm{hi}}`$ by $`12(\eta+\tau)<B^*`$. So at most $2^{D_1}+3^{D_2}/2$ pairs count, which gives the next two terms.

(3) *The low part is small.* Centered bits are subgaussian with variance $1/4$. By the tail bound of [Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842) for quadratic forms, a linear map of Frobenius norm $F$ sends them to a vector of norm at most $Ff(t)/2$, except with probability $\exp(-t)$, where $f(t)^2=1+2\sqrt t+2t$. The map from $x$ to the $`u_{j^*t}`$ has $`F\le\sqrt{D_0}\,S`$, and the map from $a'$ to $`a'w_{\mathrm{lo}}`$ has $`F=\sqrt{D_1}\Vert w_{\mathrm{lo}}\Vert_2`$. So, except with probabilities $\exp(-t_1)$ and $\exp(-t_2)$,

```math
\Vert w_{\mathrm{lo}}\Vert_2\le\big(c_1+5.8f(t_1)\big)S,\qquad\Vert a'w_{\mathrm{lo}}\Vert_2\le\big(c_2+7.3f(t_2)\big)\Vert w_{\mathrm{lo}}\Vert_2.
```

Here $c_1$ and $c_2$ account for the means of the bits, and bound half the operator norms of the two matrices of signs. [By computation](../../code/short-proofs/release-absorb-proofs/part_c.py), 31 and 13 serve for $n\le1100$. Shapiro's bound $\sqrt{2^{i+1}}$ for a dyadic block of length $2^i$, summed over the blocks of a prefix, gives 54 and 18.7 for $n\le1360$. Last, $\Vert a\Vert_2\le11.6$. The product of the three bounds is at most $\tau$ for all integers $t_1\ge1$ and $t_2\ge0$ with sum 103.

Let $t_1\ge1$ be the least integer for which the first bound holds. It reaches a value $i$ with probability at most $\exp(1-i)$. The bits of $a'$ are independent of $x$, which alone fixes $t_0$ and $`e^*`$. So if $t_1\le103$, the second bound then fails at $t_2=103-t_1$ with probability at most $\exp(-t_2)$. These 103 cases and the case $t_1>103$ sum to at most $`104\exp(-102)<2^{-140}`$. ∎

Only $c_1$ and the last term of (W1′) depend on $n$. By induction on the largest block, Shapiro's bounds sum to at most $(2+\sqrt2)\sqrt L$ for a prefix of length $L$, so $c_1=1.71\sqrt{n+133}$ serves for every $n$. The theorem thus holds on more rows with [a larger $\tau$](../../code/short-proofs/release-absorb-proofs/part_c.out), such as $2^{17.7}S$ for $n\le4096$ and $2^{19.4}S$ for $n\le2^{16}$.

### The merge with this test

At a point $\theta\in K$, an entry's weight in $y(\theta)$ is the product of $a_j(\theta)$, a weight for its coordinate, and the row weight $`\sum_t\sigma_{i+t}x_{i+t}\theta^{2t}`$. The two $K$-coordinates of $y$ are joined by a factor $\theta^{620}$, into one polynomial of degree at most 1,232. These weights have rank one, so the merge's check (P), which ties $y(\theta)$ to the columns, works as before. All rows are tested, and the bound $\eta$ of check (N) now applies to the coefficients of $y$.

**Theorem W′ (the merge with T3).** Let $n\le1360$, and take $\tau$ as in Theorem V. Replace the shortness test by T3. Replace (W1) by (W1′), where $S^2$ is the largest sum over one column of the $S_f^2$ of its digit blocks and the $N_f$ of its bit blocks. Then Theorem 5 of the four-challenge merge holds, its densities taken at tuples $W$ of views, with $\varepsilon_1=\max(2^{-132.7},E/q^4)$ and $\varepsilon_3=\max(1232,3n_2)/q^4$. Its Lemma 10, on closure, holds with $\eta\ge\sum_i\mathsf{B}^iS^{(i)}$.

*Proof.* Parts (a) and (b) do not depend on the test, beyond the rank of its weights. In (c), let the first bad set be given by the first of these cases that applies. If some $\delta_f$ is nonzero, take the zero set of the batched check, as there. If the $h_f$ pass (N) and some view lies outside $R$, take the event of Theorem V. It applies because Lemma G(a) bounds the real norm on each digit block by $S_f$, and on each bit block by $\sqrt{N_f}$, as $\Vert2s-\mathsf{J}\Vert_2=\Vert\mathsf{J}\Vert_2=\sqrt{N_f}$ there. The remaining cases are unchanged. The case can be decided from $\tilde s$: a view is integral exactly if the centered lift of $\tilde s$ has norm at most $S$. An integral view has norm at most $S$, below $q/2$, and so equals that lift. Conversely $`\bar c\cdot\mathrm{lift}(\tilde s)-\bar z`$ is zero modulo $q$ and has norm at most $2\Theta S+2\beta$, which is below $q$ by (W1′).

Suppose that no challenge is bad. As in that proof, $y$ is the true output and every value of $\psi_1$ is true. The first check then rules out the first case, and $`\Vert y\Vert_\infty\le\eta`$ rules out the second. So all views are integral and equal their centered forms, all clauses hold modulo $q$, and Lemma G(a) gives the norms. On a bit block, $N_f$ odd integers whose squares sum to $N_f$ are all $\pm1$.

For closure, store $y$ as 39 ring elements, each with 16 of its coefficients in $T$. The coordinates $u[e]$ are $K$-linear, so (P) is still a clause of type (L). A coefficient of $y$ is at most the norm of the element that holds it. ∎

The longer output needs more rows. [We compute](../../code/short-proofs/release-absorb-proofs/part_c.py) a layout like that of Section F there, on a grid of $16\times27$ rows with four slices for the top planes. For the worst columns, the mean of $\Vert y\Vert_2^2$ is at most $2^{22.1}$ times their squared norm, since each layer adds a quarter of its length and the squared operator norm of its mean. We allow 2.5 times that, so Markov's inequality gives completeness as in Lemma 11 there. At $q=2^{40}+141$ the left sides of (W1′), (W2) and (W3) are $2^{38.1}$, $2^{39.8}$ and $2^{30.2}$. The radius $8\Theta\beta$ is $2^{22.5}$, where rank 6 has block size 638, that of ML-DSA-65. A body at its caps takes 136 kB, against 120.

So the test trades about 16 kB of body for 58,000 bits of challenge. In this merge no parent carries those bits. Under the shortness test they are at most a ninth of what a node draws from the oracle, which also gives 435,000 bits of masks and 31,000 of block weights. The test matters more where a parent must carry its children's challenges.

## Part D. A shortness test in the Euclidean norm

A shortness test compresses a long vector to a few hundred values, which are unlikely to be small unless the vector is. The usual test multiplies by a dense random matrix. That of [the four-challenge merge](../recursion/four-coin-merge-node.md) needs far less randomness. It lays the $N$ entries out as a grid $`s_{ij}`$ and returns $`\sum a_i(T)b_j(T)s_{ij}`$, with one random polynomial for each row and each column. But it bounds only the largest entry, for scalars by four times the cap on the outputs (Theorem 1 there). With layers of 213 and 134 terms, a middle output has deviation $\sqrt{134/4}=5.8$ times the honest Euclidean norm. A cap near three deviations is 17 times that norm, so in it the test loses a factor of about $2^6\sqrt N$.

Theorem J, which builds on Lemma 31, bounds the Euclidean norm directly. At error $2^{-133}$ and a large enough modulus, its factor is about 310, whatever $N$ is. The price is longer polynomials: for $2^{18}$ scalar entries the challenge grows from 22 kB to 75 kB, and the output from 346 values to 584. A dense matrix of 256 rows has a factor of only 2.6, but takes 17 MB.

The idea is that one random polynomial acts like many projections. The product $(b_0+b_1T+b_2T^2)(x_0+x_1T)$ begins with the coefficients $b_0x_0$, $b_1x_0+b_0x_1$ and $b_2x_0+b_1x_1$. Each is a fresh random multiple of $x_0$, plus a term that is already fixed. So we look for a tail bound that no fixed offset can spoil.

### 1. One layer

A *trit* is 0 with probability $1/2$, and $\pm1$ with probability $1/4$ each. The coefficients of the challenge polynomials are independent trits, and products are never reduced in $T$. A polynomial with coefficients in $\mathbb{R}^m$ has $m$ parallel *lanes*. Norms in this Part are Euclidean, and *energy* means squared norm. For a standard normal $g$, put

```math
F(\alpha,\tau)=\mathbb{E}\,\big|\cos(\tau g/\sqrt\alpha)\big|^{2\alpha},\qquad\Phi(\tau)=\sup_{\alpha\ge1}F(\alpha,\tau),\qquad A_D(w)=\min\big(1,\ \min_\tau\exp(2\tau^2w)\,\Phi(\tau)^D\big).
```

As $\Phi(\tau)\ge F(1,\tau)\ge1/2$, we have $A_D(w)\ge2^{-D}$. The *Mahler measure* $M(f)$ of a polynomial is the geometric mean of $|f|$ on the unit circle. It is multiplicative, at most $\Vert f\Vert$, and at least the size of the lowest or the highest nonzero coefficient.

**Fact (offsets do not help).** $`\mathbb{E}\,|\cos(o+ag)|^{2\alpha}`$ is largest at $o=0$, and there it is nonincreasing in $a\ge0$.

*Proof.* Both $|\cos|^{2\alpha}$ and, by Jacobi's triple product, the Gaussian density wrapped modulo $\pi$ are even and nonincreasing on $[0,\pi/2]$. Such functions are mixtures of indicators of centered arcs, and two arcs overlap most when their centers agree. Raising $a$ only adds an independent offset. ∎

**Lemma O (one layer).** Fix $x_j\in\mathbb{R}^m[T]$ of any degree, not all zero, and an offset $o$. Let $u=o+\sum_jb_jx_j$, where each $b_j$ has $D$ trits. Put $`\mu_j^2=\sum_lM(x_{jl})^2`$ over the lanes $l$, and $\mu^2=\sum_j\mu_j^2$. Then $\Pr[\Vert u\Vert^2\le w\mu^2]\le A_D(w)$.

*Proof.* For a standard normal vector $g$, we have $`\exp(-\lambda\Vert u\Vert^2)=\mathbb{E}_g\exp(i\sqrt{2\lambda}\langle g,u\rangle)`$. Average over the trits. The offset contributes only a phase, so

```math
\mathbb{E}\exp(-\lambda\Vert u\Vert^2)\le\mathbb{E}_g\prod_j\prod_{r<D}\cos^2\big(\sqrt{\lambda/2}\,G_{jr}\big),\qquad G_{jr}=\langle g,T^rx_j\rangle.
```

Separate the nonzero $x_j$ by Hölder's inequality, with exponents $\alpha_j=\mu^2/\mu_j^2$. Given $`G_{j0},\ldots,G_{j,r-1}`$, the variable $`G_{jr}`$ is normal. Its variance is the least value of $`\sum_l\Vert Px_{jl}\Vert^2`$ over monic $P$ of degree $r$, which is at least $`\sum_lM(P)^2M(x_{jl})^2\ge\mu_j^2`$. Integrate from $r=D-1$ downward. By the fact on offsets, each step costs at most $F(\alpha_j,\tau)$, where $\tau^2=\lambda\mu^2/2$. Markov's inequality ends the proof. ∎

If the $x_j$ are constants, then $\mu=\Vert x\Vert$ and the test is a dense matrix of $D$ rows. That case is due to [Osadnik](https://eprint.iacr.org/2026/1809), who proves it by the same Fourier argument, also modulo $q$, and arrives at the two end cases below. The Mahler measure extends it to polynomial entries. The tail is the same for any number of lanes, with no union bound over them.

The bound is nearly sharp. The ends $\alpha=1$ and $\alpha\to\infty$ give $F=(1+\exp(-2\tau^2))/2$ and $F=(1+2\tau^2)^{-1/2}$, and at the $\tau$ that we use, $\Phi$ exceeds the larger by at most 0.00006, and we allow 0.00019. [We compute](../../code/short-proofs/release-absorb-proofs/parts_d_e.py) these thresholds for error $2^{-133}$, where the mean of $\Vert u-o\Vert^2/\Vert x\Vert^2$ is $D/2$.

| $D$ | 144 | 160 | 192 | 256 | 320 |
|-|-|-|-|-|-|
| $w$ from Lemma O | 1.33 | 3.99 | 10.5 | 26.4 | 42.9 |
| Exact limit for a vector with one nonzero entry | 2 | 5 | 12 | 28 | 47 |

Lemma O is part (a) of Lemma 31. Parts (b) and (c) there carry the dense case over to $`\mathbb{Z}_q`$, and to Osadnik's stacked projections.

### 2. Two layers with rank-one weights

For two layers we need Lemma O modulo $q$, where there is no Mahler measure. The end coefficients take its place. Entries of $`\mathbb{Z}_q`$ are read as centered residues, and $n_o$ is the number of output entries. For $e,w>0$, put $P=we$, $\omega=\sqrt{m(e+4P)}/q$ and

```math
A_D^L(w,e)=\min\Big(1,\ \inf_{\tau^2\ge6\omega}\exp\big(2\tau^2w+3n_o\exp(-2\tau^2/\omega^2)\big)\,\big(\Phi(\tau)+2.3\,\omega\big)^D\Big).
```

This is again at least $2^{-D}$, and it tends to $A_D(w)$ as $q$ grows.

**Lemma (long entries).** Fix $`x_j\in\mathbb{Z}_q^m[T]`$ and $o$, and for each $j$ a side, low or high. The *end* of a nonzero lane $`x_{jl}`$ is its lowest or highest nonzero coefficient, according to that side. Let $u=o+\sum_jb_jx_j$ modulo $q$, where each $b_j$ has $D$ trits. If the ends have energy above $e$, then $\Pr[\Vert u\Vert^2\le P]\le A_D^L(w,e)$.

*Proof.* We treat low sides; for a high side, reverse the order of the powers. Let the end of $`x_{jl}`$ sit at degree $`d_{jl}`$. We may assume that $`\Phi+2.3\omega<1`$ for some admissible $\tau$, since otherwise $A_D^L=1$. Then $`\omega<0.22`$, and so $`2\sqrt P<q/2`$.

Suppose first that the end $x$ of some $`x_{jl}`$ has $|x|>2\sqrt P$. Fix the other polynomials, and reveal $`b_{j0},b_{j1},\ldots`$ in order. The output at $`(d_{jl}+r,l)`$ is $`b_{jr}x`$ plus a term already fixed. Two residues of size at most $\sqrt P$ cannot differ by $\pm x$ modulo $q$, so the trits 0 and $\pm1$ do not both pass. Each step thus passes with probability at most $1/2$.

Otherwise choose a set $X$ of ends with $`e<\Vert X\Vert^2\le e+4P`$, and let $X_j$ be those from $x_j$. Fix $\tau^2\ge6\omega$ with $`\Phi+2.3\omega<1`$, and put

```math
\lambda=\frac{2\tau^2}{\Vert X\Vert^2},\qquad\sigma=\frac{q\tau}{\pi\Vert X\Vert},\qquad\omega'=\frac{\sqrt m\,\Vert X\Vert}{q}\le\omega.
```

A discrete Gaussian $h\in\mathbb{Z}$, of mass proportional to $\exp(-h^2/2\sigma^2)$, replaces the normal variable of Lemma O. For one entry $u$, Poisson summation gives

```math
\exp(-\lambda u^2)\le\theta(u)=\sum_n\exp\big(-\lambda(u+nq)^2\big)=\theta(0)\,\mathbb{E}_h\exp(2\pi ihu/q).
```

As $\lambda q^2\ge2\tau^2/\omega^2>1$, we have $\theta(0)\le1+3\exp(-2\tau^2/\omega^2)$. Take an independent $h$ for each output entry, and average over the trits:

```math
\mathbb{E}\exp(-\lambda\Vert u\Vert^2)\le\theta(0)^{n_o}\,\mathbb{E}_h\prod_{j,r}\cos^2\big(\pi\langle h,T^rx_j\rangle/q\big).
```

Drop the $j$ with $X_j=0$, and apply Hölder's inequality with exponents $\alpha=\Vert X\Vert^2/\Vert X_j\Vert^2$. For one $j$, the variables $h$ at $`(d_{jl}+r,l)`$, over the chosen lanes $l$, enter only the factors $r'\le r$. Integrate them for $r=0,1,\ldots$ in turn. With $f=|\cos|^{2\alpha}$, each step costs at most $\sup_c\mathbb{E}f(c+\pi\langle h,X_j\rangle/q)$.

It remains to compare $h$ with a rounded normal $g$ of deviation $\sigma$ and density $\varphi$. The mass of $h$ is at most $\varphi(h)$ by Poisson summation, and $\Pr[\lfloor g\rceil=h]\ge\varphi(h)\exp(-1/24\sigma^2)$ by Jensen's inequality. The phase $\pi\langle g,X_j\rangle/q$ has deviation $\tau/\sqrt\alpha$. Rounding moves it by at most $\pi\sqrt m\Vert X_j\Vert/2q$, and $|f'|\le\sqrt{2\alpha}$. So by the fact on offsets a step costs at most $\exp(m/24\sigma^2)(\Phi+\pi\omega'/\sqrt2)$. Here $`m/24\sigma^2\le0.0686\,\omega'<0.03`$ and the bracket is below 1, so the cost is at most $\Phi+(2.222+0.070)\omega'$. Markov's inequality adds the factor $\exp(\lambda P)\le\exp(2\tau^2w)$. ∎

Now fix an offset $o$ and entries $`s_{ij}\in\mathbb{Z}_q^m`$, and write $`s_{i\cdot}`$ for row $i$. The challenge is polynomials $a_i$ of $D_2$ trits and $b_j$ of $D_1$ trits, and the test is

```math
\Vert y\Vert\le\eta,\qquad y=o+\sum_{i,j}a_i(T)\,b_j(T)\,s_{ij}\bmod q.
```

The *block* form of the theorem bounds each row, and the *full* form bounds the whole grid.

**Theorem J (the Euclidean test).** Let $w>0$ and $G\le D_2$. Put $E=4\eta^2/w$, $`p_1=A_{D_1}^L(w,E)`$ with $n_o=m(D_1+D_2-1)$, and $\varepsilon=2^{-G}+(3/2)^Gp_1/2$.

- **Block.** If some row has energy above $E$, the test passes with probability at most $\varepsilon$.
- **Full.** Let $K\ge1$ and $16(K+1)E\le q^2$. If $\Vert s\Vert^2>KE$, the test passes with probability at most $\varepsilon+(1-\gamma/2)^{D_2}$, with $\gamma$ as below.
- **One bit.** The block bound also holds if $a_i$ has coefficients $`\epsilon_if_{it}`$, for uniform bits $`f_{it}`$ and one uniform sign $\epsilon_i$.

For both distributions of $a_i$, the sum $y-o$ taken over $\mathbb{Z}$ has mean energy $D_1D_2\Vert s\Vert^2/4$. The constant $\gamma$ is given by

```math
1-\gamma=\min\Big(1,\ \inf_{v>0}\frac{\exp(v/2K)}{\sqrt{1+v}}\sum_{k\in\mathbb{Z}}\exp\Big(-\frac{Kk^2\pi^2}{2(1+v)}\Big)+2\exp\Big(-\frac{q^2}{8(K+1)E}\Big)\Big).
```

*Proof.* The plan is to subtract two passing choices of the $a_i$. What is left is a single layer with a heavy end, which the lemma says is rarely short.

If a row $i$ has energy above $E$, take $`I=\{i\}`$, which serves the full form too. Otherwise take a set $I$ of nonzero rows with total energy $V\in(KE,(K+1)E]$. On $I$, write $`a_{it}=\epsilon_{it}(\beta_{it}-f_t)`$ for independent uniform signs $`\epsilon_{it}`$ and bits $`\beta_{it},f_t`$. For every $f$ these are independent trits. Put $`z_t=\sum_{i\in I}\epsilon_{it}s_{i\cdot}`$, and call $t$ *good* if $z_t$ modulo $q$ has energy above $E$. This depends only on the signs, independently for each $t$, and it is certain if $I$ is one heavy row.

*Many powers are good.* Over $\mathbb{Z}$ we have $`\mathbb{E}\exp(-\lambda\Vert z_t\Vert^2)=\mathbb{E}_g\prod_i\cos(\sqrt{2\lambda}\langle g,s_{i\cdot}\rangle)`$. Apply Hölder's inequality with exponents $`\alpha=V/\Vert s_{i\cdot}\Vert^2\ge K`$, and use $|\cos\vartheta|^\alpha\le\sum_k\exp(-\alpha(\vartheta-k\pi)^2/2)$. With $v=2\lambda V$ the phase has variance $v/\alpha$, so term $k$ has mean $(1+v)^{-1/2}\exp(-\alpha k^2\pi^2/(2+2v))$. Markov's inequality costs $\exp(\lambda E)\le\exp(v/2K)$.

Reduction modulo $q$ changes nothing unless an entry of $z_t$ reaches $q/2$. If its terms have energy $e$, Hoeffding's inequality bounds that by $2\exp(-q^2/8e)$. This function is convex on $[0,q^2/16]$ and vanishes at 0, so its sum over the entries is at most its value at $V$. Hence $t$ is good with probability at least $\gamma$.

*Counting.* Fix the signs, the $`\beta_{it}`$, the $a_i$ off $I$, and $f$ off the first $`G'=\min(G,\#\text{good})`$ good powers. Then $`y=y_0(b)-\sum_tf_tT^t\sum_jb_jz_{tj}`$, summed over those powers. Call a nonzero ternary vector $\Delta$ on them *short* if $`\sum_jb_j\sum_t\Delta_tT^tz_{tj}`$ has norm at most $2\eta$ modulo $q$. At the least $t$ with $\Delta_t\ne0$, the nonzero entries of $\pm z_t$ are low ends. So by the lemma, with $e=E$ and $P=4\eta^2$, each $\Delta$ is short with probability at most $p_1$.

Fix $b$ and one passing $f^0$. Every other passing $f$ gives a short $\Delta=f-f^0$. These are distinct even up to sign, as $f^0$ fixes the sign of each coordinate, and there are fewer than $3^{G'}/2$ classes $\pm\Delta$. So the test passes with probability at most $2^{-G'}+(3/2)^Gp_1/2$. For one heavy row $G'=G$, and in general $`\mathbb{E}\,2^{-G'}\le2^{-G}+(1-\gamma/2)^{D_2}`$.

For the one-bit form, count with $`f_t=f_{it}`$ and $`z_t=-\epsilon_is_{i\cdot}`$. For the mean, the terms $`a_{it}b_{jr}s_{ij}`$ of one output coefficient are uncorrelated, and $`\mathbb{E}a_{it}^2=\mathbb{E}b_{jr}^2=1/2`$. ∎

#### What the test costs

Let honest vectors have energy at most $S$, and take $o=0$ and $`\eta^2=1.4\,D_1D_2S/4`$. By Markov's inequality an honest vector passes each try with probability at least $2/7$. The *loss*, the guaranteed energy over $S$, is then $`1.4\,D_1D_2/w`$ in the block form and $K$ times that in the full form. We compute it for error $2^{-133}$ and $q\ge2^{14.4}\eta\sqrt m$. The full form takes $K=16$, where $1-\gamma=0.404$.

| Form | $D_1$, $D_2$, $G$ | Outputs per lane | Loss in energy |
|-|-|-|-|
| Block | 320, 135, 135 | 454 | $2^{11.6}$ |
| Block | 384, 135, 135 | 518 | $2^{11.0}$ |
| Full | 320, 265, 137 | 584 | $2^{16.6}$, or 310 in norm |
| Full | 384, 265, 137 | 648 | $2^{16.0}$ |

By Lemma O, a dense matrix of 256 rows loses $1.4\cdot128/26.4=6.8$ in energy, in the limit of a large modulus. Our gain over it is in randomness. For $N$ pairs $(i,j)$ in a grid of the best shape, the challenge has $4\sqrt{D_1D_2N}$ bits, at two per trit. The one-bit form needs $2\sqrt{2D_1D_2N}$, and a sign for each row.

[Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) keep the Euclidean norm with a structured matrix, and commit to its long image. [Geng and Plançon](https://eprint.iacr.org/2026/2146) bound the same norm modulo $q$ with tensor trains, in their Theorem 3. When the number of layers and the internal rank both grow as $\log N$, their challenge is polylogarithmic in $N$ and their factor is of order $\sqrt\kappa$ at error $2^{-\kappa}$. Their modulus grows with $N$, and each output has its own weights. In our test one set of rank-one weights serves all outputs, and the condition on $q$ does not involve $N$.

The proof of Theorem J is loose because it uses only one end of $\Delta$, and then pays for a union over all $\Delta$. We conjecture that the $a_i$ leave a large Mahler measure: for a constant $c>0$ and $D_2$ of order $\kappa$, we have $`\sum_{j,l}M(\sum_ia_is_{ijl})^2\ge c\Vert s\Vert^2`$ except with probability $2^{-\kappa}$. Over the integers, Lemma O would then apply with no union. The conjecture holds for a vector with one nonzero entry, since a nonzero integer polynomial has $M\ge1$.

#### Exact norms

A loose bound on the energy is enough to make an exact claim about it hold over $\mathbb{Z}$. The following is part (d) of Lemma 31.

**Lemma N (parity doubles the room).** Let $q$ be odd, and let the verifier fix an integer $`0\le S'<q`$. Some entries of $x\in\mathbb{Z}^n$ are meant to be bits, among them $`c_0,\ldots,c_{p-1}`$. A sum $\sum_i$ runs over the entries other than the $c_k$. Suppose that $`\Vert x\Vert^2+\sqrt n\Vert x\Vert+2^{p+1}<2q`$. If $`\sum_{\text{bits}}x_i(x_i-1)=0`$ and $\sum_ix_i(x_i+1)+2\sum_k2^kc_k=2S'$ hold modulo $q$, they hold over $\mathbb{Z}$. So $\sum_i(x_i+1/2)^2\le2S'+n/4$.

*Proof.* In each congruence, taken in order, both sides are even and lie in $[0,2q)$. ∎

Since $\sum_i$ leaves out the $c_k$, the slack $\sum_k2^kc_k$ can take any value below $2^p$. Under the full form, the inequality in the lemma has to hold at energy $KE$. Scalar claims like these could replace the ring-valued norm claims of the four-challenge merge, at the price of a longer challenge.

With the block form both congruences are checked row by row, and the inequality is needed for each row at energy $E$. That is enough for bits. For a norm, each row also claims its share, half the sum of $x_i(x_i+1)$ over that row. The share is held in $p$ bits, which are committed before the challenge and covered by the test. The shares and one $p$-bit slack must add up to a total in $[0,q)$ that the verifier fixes. With $n_b$ rows, they do so over $\mathbb{Z}$ if $(n_b+1)2^p\le q$. As in the lemma, no share counts the bits of a share or of the slack.

## Part E. Hidden queries with digests in place of messages

Under Module-LWE, a uniform row looks like an encryption $s^\top A+e+f$ of any linear function $f$. Suppose that a reduction plants such a row in the oracle, and sees a commitment $AW$ along with the row's value on a short $W$. It subtracts $s^\top AW$ and learns $f(W)$, up to noise. So it can question a prover unseen, and need not rewind. [Our page on hidden queries](../recursion/hidden-queries-lattice-folds.md) builds a merge on this, which we call HQ. The price is that every oracle input spells out all earlier messages, tens of megabytes per merge, and the verifier reads them all.

Section 2 lets oracle inputs hold digests, provided that the hash is collapsing, that the reduction can recover the messages, and that the hidden questions do not depend on them. Section 3 gives a merge with such questions. With two children and error $2^{-150}$ per random choice, it can merge its own outputs only from $2^{43}$ rows on, so its interest is asymptotic. Finding a leaf with such questions is an open problem. Throughout this Part, attackers are quantum and may query the oracle in superposition.

### 1. The model

We recall the setting of Theorem 13. Rows and columns lie in $R_q^m$, for $R=\mathbb{Z}[X]/(X^d+1)$, and a column's entries are its *cells*. We write $|x|$ for the largest size of a centered coefficient of $x$, and $\Vert x\Vert$ for the $\ell_1$ norm. A row *asks* $f$ if it equals $s^\top A+e+f$ with $\Vert e\Vert\le\eta$. Its *reading* $\xi$ on a column is the prover's value minus $s^\top$ times the commitment. For a true column $z$ with $|z|\le\beta$, this is within $\eta'=\eta\beta$ of $f(z)$. Lemma 11 plants such rows at every oracle point at once: each is $f$ plus a subset sum of $\tilde m$ fixed Module-LWE rows, chosen by a private *selector*.

**The lazy game.** In each round the prover sends a message and declares columns, and the verifier sends a challenge $\rho$. A *tracker*, which plays the reduction's part, draws private randomness $\gamma$ and chooses $k$ questions. The unbounded prover sees them and gives any readings that it likes, so it need have no witness in mind. The last challenge folds the columns into a few linear combinations, and the prover shows what it claims these to be, as the columns $Z_j$ of a matrix with $|Z|\le\beta$. It is accepted if the protocol's visible check $\mathsf{Vis}$ holds, and each $f(Z_j)$ is within $\eta'$ of the same combination of the readings for $f$.

The game is *$`\varepsilon`$-lazily sound* for an event if some set of doomed transcripts has three properties. Every accepting play with the event enters the set. For every doomed transcript and next message, the probability over $(\rho,\gamma)$ that some readings lead out of the set is at most $\varepsilon$. And no $Z$ is accepted from a doomed transcript. Transcripts include the tracker's data, and all three properties must hold for every fixing of secrets, noise and selectors. A parent's first message, siblings included, counts as the next message after each child's transcript.

**The compiled protocol.** The oracle $G(y)$ returns $\rho$, a nonce $\nu$ and $k$ uniform rows, which the verifier recomputes. We write $G_1(y)=(\rho,\nu)$. The reduction takes $\gamma=H(y,\nu)$ for a private random function $H$. By Lemma 12, a nonce of $\log_2(1/\varepsilon)+64$ bits serves for points of up to $2^{60}$ bits, and we take that length unless we say otherwise. Points are ordered by *type*, meaning level and round, and depth and history are capped. A point $y$ holds the parameters, the program, the statement and all lower points of its history with their $(\rho,\nu)$, shared nodes once. There are three modes.

- **Mode A.** The point also holds all the messages.
- **Mode D.** It holds their cumulative digests under a hash $h$ instead.
- **Mode E.** It holds the messages, but the rows come early, from a reference string.

The rows are sorted into ordered *families*, and a family's questions may use the secrets of earlier families only. The first $n_0$, the *base* families, are planted without a guess, and $\Pr_0$ is probability in that game. The other $n_1$ may depend on a guessed target $g$, such as a false gate. We want to rule out an event $`\mathcal{E}_g`$ for each $g$, and we set aside an event $\mathrm{Break}$ to be bounded separately. These events are efficiently testable given the base secrets.

### 2. Compiling with digests, early rows or tags

#### The digest game

In mode A a point fixes its set of bad challenges, so hitting one is a plain quantum search. In mode D that set depends on a message, and the attacker might hold several preimages of the digest in superposition and choose late. So we assume that $h$ is *collapsing*, as defined by [Unruh](https://eprint.iacr.org/2015/361): given a classical digest and a register that holds only its preimages, no efficient machine can tell whether the register has been measured.

The proof builds a test that the attacker's winning state usually passes. A state with a definite message and a bad challenge often fails it. So if the attacker often won with a bad challenge, measuring its message would be noticed. [The clock test](../quantum-proofs/clock-test.md) treats one point, in its Theorem 1. Here we allow $r$ points, with tools from [the page on unreduced folds](../recursion/unreduced-lattice-folds.md).

The letters of this game are its own. The function $h$ is fixed, and $G_1$ is purified. Each point $y$ has a register $`\mathsf{H}_y`$ that starts in the uniform state $|+\rangle$, and the query gate $O$ adds $`\mathsf{H}_y`$ to the answer. A register $\mathsf{K}$ holds all secrets and private random functions, also purified. Once $\mathsf{K}$ is prepared, the attacker is a unitary with $Q$ query gates at fixed places, and uses $\mathsf{K}$ only as a control. Its final state is $\phi$. Let $`\mathcal{A}_i=U_{Q-1}O\cdots U_iO`$ be its part from query $i$ on, with $`\mathcal{A}_Q=1`$, and write $`Z^{(i)}=\mathcal{A}_iZ\mathcal{A}_i^\dagger`$.

The outputs name points $y_j\in Y_j$ for $j\le r$, where the sets $Y_j$ are disjoint. A point of $Y_j$ contains $J_j$ digests $`d_{j,i}`$, each with its own output register $`m_{j,i}`$, and $J=\sum_jJ_j$. The set $`\mathrm{Bad}_j`$ of answers has density at most $\varepsilon_j$. It is any function of $y_j$, the $`m_{j,i}`$, $\mathsf{K}$ and the oracle registers other than $`\mathsf{H}_{y_j}`$. An efficient predicate $\Pi$ of the outputs, $\mathsf{K}$ and the oracle registers implies that every $`h(m_{j,i})=d_{j,i}`$. Let $\gamma_0$ be the probability of $\Pi$ with no $`G_1(y_j)\in\mathrm{Bad}_j`$.

A *run* is one use of $`\sum_i|i\rangle\langle i|\otimes\mathcal{A}_i`$ or its inverse, with the preparation where needed and one evaluation of $\Pi$. It takes about the attacker's time, given [Zhandry's](https://eprint.iacr.org/2018/276) sparse encoding of random functions, quantum-addressable memory and exact rotations. Let $\mathrm{Adv}(t)$ bound the collapsing advantage of the machines in the proof, whenever they make at most $t$ runs.

**Theorem Dg (search through digests).** Let $Q\ge4$, $`0<b\le\Vert\Pi\phi\Vert^2`$, $\bar\varepsilon=\sum_j\varepsilon_j$ and

```math
t_b=\Big(4.5\sqrt{\ln(16\sqrt r)\,(Q+1)(Q+r)}+4.1\Big)\Big/\sqrt b.
```

If $J\cdot\mathrm{Adv}(t_b)\le1/8$, then $`b\le76(Q+1)(Q+r)\,\bar\varepsilon+2\gamma_0`$. If the $Y_j$ are not disjoint, the same holds with $r(Q+1)$ for $Q+r$.

*Proof.* Lemmas F.3 and F.4 are those of the page on unreduced folds. Put $v=\Pi\phi$, $b'=\Vert v\Vert^2\ge b$ and $a=4(Q+1)(Q+r)$, and write $\langle Z\rangle_u=\langle u|Z|u\rangle$. For $y\in Y_j$, let $\Pi_y$ be $\Pi$ with $y_j=y$, and let $P_y=|+\rangle\langle+|$ on $`\mathsf{H}_y`$. On the range of $\Pi$ define

```math
\Lambda_j=\sum_{y\in Y_j}\Pi_y\Big(\frac1{Q+1}\sum_{i\le Q}P_y^{(i)}\Big)\Pi_y.
```

This operator rewinds to a random query, and asks whether the output point's register is still uniform.

(1) *Forking.* Let $v$ have weight $`w_\lambda`$ on the eigenvalue $\lambda$ of $\Lambda_j$, and put $`a_j=\sum w_\lambda/\lambda`$. The proof of Lemma F.4(a), with no work bits, uses only that the range of $\Pi_y$ names $y$. It bounds the share of block $y$ by $`4(Q+1)\sum_{i\le Q}x_{y,i}^2`$. Here $`x_{y,i}^2`$ is the weight of "query $i$ is $y$" for $`i<Q`$, and of "$`y_j=y`$" for $i=Q$. Each query and each output point has total weight 1, so $\sum_ja_j\le a$. Without disjointness the queries count once for each $j$.

(2) *The test.* Lemma F.3 gives a fixed-point amplifier of odd length $L$, which fails on an eigenvalue $\lambda$ with probability $\varphi(\lambda)\le\exp(-\theta\lambda)+\iota$. Take $\iota=1/64r$, so that its parameter $\alpha$ has $`2.7<\alpha\le\ln(16\sqrt r)`$, and take the least $L$ with $\theta\ge4a/b$. As $\theta\le L^2$, we have $L\ge\max(21,\alpha)$. As $\theta(L)/\theta(L-2)\le(L/(L-2))^2$, we have $`\theta<4.9a/b`$, and $L^2\le\theta\alpha/\tanh\alpha$ gives the first term of $t_b$.

By the proof of Lemma F.4(b), a test of $L$ runs has the outcomes $F_j=\varphi(\Lambda_j)$, for failure, and $Z_j=\Pi-F_j\le\theta\Lambda_j$. Since $\exp(-x)\le1/\mathrm{e}x$,

```math
\sum_j\langle F_j\rangle_v\le\frac a{\mathrm{e}\theta}+r\iota b'\le\Big(\frac1{4\mathrm{e}}+\frac1{64}\Big)b'.
```

(3) *Sparsity.* Fix $j$, $y\in Y_j$ and values $m$ of the $`m_{j,i}`$. The projector $S$ on "$`\mathsf{H}_y\in\mathrm{Bad}_j`$" is diagonal in $\mathsf{K}$ and the oracle registers. So it commutes with every $`\mathcal{A}_i`$ and with $\Pi_y$, and $SP_yS\le\varepsilon_j$. Hence $SZ_j^2S\le SZ_jS\le\theta\varepsilon_j$ on block $y$. Splitting a vector $u$ of that block as $F_ju+Z_ju$ gives $\Vert Su\Vert^2\le2\langle F_j\rangle_u+2\theta\varepsilon_j\Vert u\Vert^2$. Take for $u$ the part $`v_{y,m}`$ of $v$ with these values, and sum:

```math
b'-\gamma_0\le2\sum_jf_j+2\theta\bar\varepsilon b',\qquad f_j=\sum_{y,m}\langle F_j\rangle_{v_{y,m}}.
```

(4) *Collapsing.* Apply Lemma F.3 to the projectors $|\phi\rangle\langle\phi|$ and $\Pi$, with $\iota=1/16$ and the least odd $L'\ge2.07/\sqrt b$. It prepares $v/\sqrt{b'}$ with probability at least $15/16$, in at most $4.1/\sqrt b$ runs. Machine $(j,i)$ does this, and on failure submits a classical pair and outputs 0. Otherwise it measures $y_j$ and $`m_{j,1},\ldots,m_{j,i-1}`$, submits $`d_{j,i}`$ with the register $`m_{j,i}`$, runs the test and outputs 1 on $F_j$. Measuring $y_j$ commutes with $F_j$, so summing over $i$ gives $`f_j\le\langle F_j\rangle_v+\frac{16}{15}J_j\,\mathrm{Adv}(t_b)\,b'`$.

(5) Combine these and divide by $b'$. Then $1\le1/2\mathrm{e}+1/32+4/15+(9.8a\bar\varepsilon+\gamma_0)/b$, so $`0.518\,b\le9.8a\bar\varepsilon+\gamma_0`$. ∎

Let $\delta_h(Q,T,\varepsilon)$ be the largest $\Vert\Pi\phi\Vert^2-2\gamma_0$ over attackers with $Q$ queries and time $T$, when every $\varepsilon_j\le\varepsilon$. It depends on $r$ and $J$, and on whether the $Y_j$ are disjoint. For $Q\ge2^{10}$ and up to 64 points of distinct types, the theorem gives

```math
\delta_h(Q,T,\varepsilon)\le\max(b,\,2^{12.5}Q^2\varepsilon)\qquad\text{whenever }J\cdot\mathrm{Adv}(11Q/\sqrt b)\le1/8.
```

#### The compiler

Mode D needs four conditions.

- **(Dg1)** A question depends on no message. It may read $y$, $G_1(y)$, $H(y,\nu)$, $H$ at the points listed in $y$, and the data of earlier families. Rows at lower points are computed from the $(\rho,\nu)$ listed in $y$.
- **(Dg2)** The messages can be recovered. On acceptance, $`\mathcal{E}_g`$, no $\mathrm{Break}$ and a valid extraction from the final proof, an efficient map $\mathrm{Msg}$ of the output, that extraction, $H$ and the base secrets gives a string for each message of the play, commitments and values included. These strings have the listed digests. With the extracted $Z$, they pass $\mathsf{Vis}$ and the checks on the folded commitments and values.
- **(Dg3)** Accepted points and the strings of $\mathrm{Msg}$ have total length at most $\mathrm{len}\ge\kappa$, and the nonce has at least $\log_2(1/\varepsilon)+\log_2\mathrm{len}+4$ bits.
- **(Dg4)** In the last hybrid, $H$ is a truly random function.

In mode E each family is $k$ rows of the reference string, and the tracker chooses all its questions before the first message. They depend only on $g$ and the data of earlier families, and there is no $\gamma$, $\nu$ or $H$. The string must be uniform, or be $G$ at a fixed tag, since whoever supplies the rows could hold their secrets.

**Theorem Cm (three modes).** For each $g$, let an efficient tracker respect the order of families, agree with $\Pr_0$ on the base families, and make the game $\varepsilon$-lazily sound for $`\mathcal{E}_g`$ without $\mathrm{Break}$. Let $\eta$ bound the noise of every row, and let $Q$ count the queries of honest parties and the verifier too. In mode D assume (Dg1) to (Dg4), and in mode E the conditions just given. Then an efficient event that needs no secret changes in probability by at most $n_0\Delta$ between the real game and $\Pr_0$, and

```math
\Pr{}_0[\text{accept and some }\mathcal{E}_g]\le\sum_g\big(\delta+n_1\Delta+2^{-\kappa}+\mathrm{Adv}_{\mathrm{QPRF}}+\kappa_{\mathrm{seal}}+\Pr[\mathrm{Break}]\big).
```

Here $\kappa$ is the statistical parameter of Lemma 11, QPRF is a quantum-secure PRF, $`\kappa_{\mathrm{seal}}`$ is the error of the final proof's straight-line extractor, and $\mathrm{Break}$ is measured with all families planted. All terms are taken at the reduction's time $T'$, with these values.

| Mode | $\delta$ | $\Delta$ |
|-|-|-|
| A | $16\varepsilon(2Q+1)^2$ | $`\tilde m\,\mathrm{Adv}_{\mathrm{MLWE}}+4Q\sqrt{k2^{-\kappa}}+2\,\mathrm{Adv}_{\mathrm{QPRF}}`$ |
| D | $\delta_h(2Q,T',2\varepsilon)+2^{-\kappa}$ | As in mode A |
| E | As in mode A | $`k\,\mathrm{Adv}_{\mathrm{MLWE}}`$ |

In mode D the digest game has one point if the sets $`\mathrm{Bad}_0`$ of the proof can be chosen decidable, at all points of a play, within time $T'$. Otherwise $r$ is the cap on the points of a play and the $Y_j$ need not be disjoint, so that the search term of Theorem Dg is $76r^2(Q+1)^2\varepsilon$.

*Proof.* Mode A is Theorem 13, which ends with the quantum search bound in the form given by [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916).

*Mode D.* By (Dg1), Lemma 11 switches the families in order, as in that theorem. In the last hybrid, let $\mathsf{K}$ hold $H$, $A$, the Module-LWE rows with their secrets and noise, the selectors and the rows of unplanted points. These are independent of $G_1$. The simulation runs the final proof's oracle and extractor itself.

Take a point $y$ and, as in the digest game, write $m$ for a list of strings for its digests. If that transcript is doomed, consider the pairs $(\rho,\gamma)$ after which some readings escape. Let $`\mathrm{Bad}_0(y,m)`$ be any set of probability at most $\varepsilon$ that contains them, is fixed by $(y,m,\mathsf{K})$ and reads $H$ only below $y$. Put $`\mathrm{Bad}(y,m)=\{(\rho,\nu):(\rho,H(y,\nu))\in\mathrm{Bad}_0(y,m)\}`$. Its density is a mean of independent terms, one for each nonce. By a Chernoff bound and a union over the strings $(y,m)$, as in Lemma 12, all these densities are at most $2\varepsilon$ except with probability $2^{-\kappa}$ over $H$. Make $\mathrm{Bad}$ empty for the exceptional $H$, and for strings longer than $\mathrm{len}$.

Let $\Pi$ be the event in (Dg2), with a test of the digests, which (Dg2) makes free. On $\Pi$, the strings of $\mathrm{Msg}$ and their readings form an accepting lazy play. It enters the doomed set and does not end there, so $`(\rho,H(y,\nu))\in\mathrm{Bad}_0(y,m)`$ at one of its points. The simulation outputs the first such point, or else all points, each with its own copy of $m$. Missing points and digests are padded with empty bad sets and a fixed pair $(m_0,h(m_0))$. An answer of $G$ takes two queries to $G_1$, so this is an attacker in the digest game with $\gamma_0\le2^{-\kappa}$. Hence $\Pr[\Pi]\le\delta_h(2Q,T',2\varepsilon)+2^{1-\kappa}$.

*Mode E.* Switch the rows one at a time, with a reduction that simulates $G$ exactly, so that $\Delta$ has no QPRF term. It uses the sparse encoding of the digest game, or a $2Q$-wise independent function, with which $T'$ grows as $Q^2$. No other row reads the secret or noise being switched, as later families are still uniform. In the last hybrid fix the reference string, the secrets and the noise. The bad set of each point is then fixed, and Lemma 5(a) of the page on hidden queries gives $(2Q+1)^2\varepsilon\le\delta$. ∎

So digests can cost only a constant factor in the search term. With $Q\ge2^{10}$, at most 64 points of distinct types and a hash that collapses well enough, it is at most $2^{15.5}Q^2\varepsilon$, against about $2^6Q^2\varepsilon$. Even if the bad sets are not decidable, it is enough to list the points of one path when doom follows a path that can be named efficiently.

The price moves to the hash. At $b=2^{15.5}Q^2\varepsilon$ it must collapse against machines of up to about $0.1/\sqrt\varepsilon$ runs, all but $4.1/\sqrt b$ of them after the digest is submitted. Take $\varepsilon=2^{-150}$ and $Q=2^{64}$, with $2^{64}$ calls of $h$ in each of these $2^{71.7}$ runs. For a random function, the two-stage bound of [the clock test](../quantum-proofs/clock-test.md#f-ideal-hashes) then [meets the hypothesis](../../code/short-proofs/release-absorb-proofs/parts_d_e.py) with digests of $278+\log_2J$ bits. With 256 bits and $J=1$, it rules out even odds only up to about $2^{60}$ queries, at as many calls of $h$ per run.

#### Tags

The time $T'$ is large, because the reduction answers each query by replaying the tracker over the whole history in it. It can instead have the attacker carry the tracker's state, encrypted. Let $G$ also return a *tag* $(\nu',\mathrm{pad})$, where $\nu'$ has $n'$ bits. The reduction plants $\mathrm{pad}=H'(\nu')+\mathrm{st}(y)$, for a private random function $H'$ and the tracker's state $\mathrm{st}(y)$, encoded at the fixed length of the pad. That state names rows by *seeds*, each a selector or the inner key of a two-stage QPRF that gives it.

- **(Tg1)** A family lies in one type, may have no rows, and has its own tag and $H'$. A point names its type, and holds the tags and the lower types of the points just below it. The verifier recomputes every tag and checks its type. Write $`\mathrm{st}_{\mathrm{in}}(y)`$ for the decryptions of these tags.
- **(Tg2)** A question is an efficient function of $y$, $G_1(y)$, $H(y,\nu)$ and data of earlier families: their part of $`\mathrm{st}_{\mathrm{in}}(y)`$, their Module-LWE rows, secrets and noise, and their seeds at $y$. The state $\mathrm{st}(y)$ may also read the same data of its own family. Neither reads a $\nu'$ of $y$, and for base families neither reads $g$.
- **(Tg3)** For every $y$ and every value of $`\mathrm{st}_{\mathrm{in}}`$, these and the secrets fix a set of pairs $(\rho,\gamma)$ of probability at most $\varepsilon$. In every history below $y$ whose tags are true, the questions and states are the tracker's, and this set contains the pairs that escape doom.
- **(Tg4)** The event that needs no secret reads no $H'$, and $`\mathcal{E}_g`$ reads those of base families only.

**Lemma Tg (tags).** Under these conditions, mode A of Theorem Cm holds for points that contain only the tags below them, the children's instances with their matrices in full, the commitments and the new message. Each family's tag adds $O(Q^3/2^{n'})$ to $\Delta$. The reduction expands only a query's own $k$ rows and those that its state names.

*Proof.* Family by family, switch first the rows and then the pads. For the rows use Lemma 11, computing the questions from lower tags. Seeds from a QPRF enter here, within $`2\,\mathrm{Adv}_{\mathrm{QPRF}}`$, while the family's pad is uniform.

Nothing but the pads reads this $H'$. So by adding $\mathrm{st}(y)$, we can simulate both hybrids from an oracle $y\mapsto(\nu',u)$, with $u$ uniform or $u=H'(\nu')$. In the second case, write $\nu'=\pi(i(y))$ and $u=H''(i(y))$, with $i(y)$ a uniform $n'$-bit index and $\pi$ a random permutation. By [Zhandry's](https://arxiv.org/abs/1312.1027) bound for quantum collision finding, replacing $\pi$ with a random function costs $O(Q^3/2^{n'})$. The result is [Zhandry's](https://eprint.iacr.org/2012/182) small-range oracle, which answers from $r=2^{n'}$ samples and is within $O(Q^3/r)$ of the first case.

In the last hybrid fix all but $G_1$. By (Tg3), Lemma 12 applies at every $y$. An accepted history has true tags, so by induction on types $`\mathrm{st}_{\mathrm{in}}`$ is the tracker's state, and we finish as in Theorem 13. ∎

### 3. A merge whose questions read no message

HQ corners a lie by bisection. It asks for the parts of a sum and follows the part with the largest discrepancy, which it finds by reading the prover's answers. Mode D forbids that. So the merge HQ′ follows every part, and keeps their number down by mixing. Call a coefficient *ternary* if it is 0 with probability $1/2$, and $\pm1$ with probability $1/4$ each. A ternary combination keeps half the size of any given term with probability at least $1/2$, so one of $t$ combinations keeps it except with probability $2^{-t}$. This is Lemma 2 of the page on hidden queries, and we call it the *halving lemma*.

**Instances and pointers.** An instance has $t'$ commitments $U_j$ and a *coupled* claim $\sum_jM^{(j)}Z_j=V$, where each matrix has $\bar m\ge m$ rows. Its witness is $t'$ columns, the *lanes* $Z_j$, with $AZ_j=U_j$ and $|Z|\le\beta$. A *pointer* is a secret test of the instance: vectors with

```math
\sigma^\top M^{(j)}=s_j^\top A+E_j,\qquad\sum_j\Vert E_j\Vert\le N.
```

Its *phase* is $\sigma^\top V-\sum_js_j^\top U_j$, which equals $\sum_j\langle E_j,Z_j\rangle$ if there is a witness. The tracker holds at most $p_0$ pointers for each instance, and the instance is *doomed* if one has a phase above $N\tilde\beta$. The ring is $\mathbb{Z}$, or that of Section 1.

**The merge.** From here on $f$ is the number of children, and $\ell=\lceil\log_2q\rceil$. The digit base $b$, the sum $\hat b=\sum_ib^i$ and the bounds $\beta$ and $`Y_{\max}`$ (there $Y$) are as in HQ. The prover sends the value of every drawn row on every column. We describe the hidden questions along with the steps.

0. The prover splits lane $j$ of child $c$ into digit columns $(c,j,i)$ and commits to them. The verifier checks that the commitments recompose to the child's $U_j$.
1. The tracker takes $t$ private ternary mixtures $(\sigma^{c,a},E_j^{c,a})$ of each child's pointers. Rows ask $2^e(\sigma^{c,a})^\top M_c^{(j)}$ for all $c,a,j$ and $`e<\ell`$. Under another secret, the same row asks $2^eE_j^{c,a}$.
2. The tracker sorts these into groups. A group is a list of rows, its *items*, and a set of vectors $v$ that stand for the questions $\langle v,\text{items}\rangle$. The *row group* $(c,j)$ has the rows of $M_c^{(j)}$ as items, and the $t\ell$ vectors $2^e\sigma^{c,a}$. The *cell group* $e$ has the rows of the identity, padded to $\bar m$, and the $ftt'$ vectors $2^eE_j^{c,a}$.
3. There are $\mu$ rounds. In each, the tracker mixes every group's vectors into $t$ private ternary combinations $u_a$, with the same coefficients for all row groups of one child. It cuts the items into blocks of $w$, so that $`u_a=\sum_{h<w}u_{ah}\otimes\mathbf{e}_h`$ for unit vectors $`\mathbf{e}_h`$, and asks all $`X_{ahh'}=\langle u_{ah}\otimes\mathbf{e}_{h'},\text{items}\rangle`$. A public ternary $t\times w$ matrix $\Psi_i$ then maps each block to $t$ new items. The new vectors are the $`u_{ah}\otimes\mathbf{e}_l`$ for $`l<t`$, whose readings are those of $`\sum_{h'}(\Psi_i)_{lh'}X_{ahh'}`$.
4. Let $\Pi_i$ be the product of the first $i$ projections, and let $`\Pi=\Pi_\mu`$ have $L$ rows. The prover sends the values $Y^{(0)}$ and $Y^{(c,j)}$ of the *kept rows* $\Pi$ and $\Pi M_c^{(j)}$. The verifier checks $`|Y^{(0)}|\le Y_{\max}`$ and $`\sum_{j,i}b^iY^{(c,j)}_{(c,j,i)}=\Pi V_c`$.
5. A ternary matrix $C$ folds the columns to $t$ lanes. The output has $`M^{(j)}=\mathbf{e}_j\otimes M^*`$, where $`M^*`$ lists the drawn and kept rows.

A *tie* is an identity among questions and kept rows. In each round, $`\sum_hX_{ahh}`$ is tied to the mixture $u_a$ of the earlier questions. At the end, each vector's question is tied to its combination of kept rows. Every tie, on every lane, is a pointer for the output. The parameters are

```math
B=t'\hat b,\qquad\alpha=w+w\max(t\ell,ftt',t^2w),\qquad N\ge\alpha\eta,\qquad p_0\ge t(ft'+\ell)(\mu t+t^2w),
```

```math
\tilde\beta=8B(4w)^\mu t^{2\mu-1}fp_0Y_{\max}\ge\beta,\qquad\Lambda=2N\tilde\beta,\qquad q\ge32B(4w)^\mu\Lambda.
```

There are $2\mu+2$ random choices: $\mu+1$ private mixings, the $\Psi_i$ and $C$. Each $\Psi_i$ but the last shares an oracle query with the next mixing, so a query makes at most two.

**Theorem H′ (doom passes to the parent).** Let all rows ask as above, with noise at most $\eta$. The questions and pointers depend only on the random choices, the rows, the secrets and noise of earlier families, and the children's pointers. A doomed instance has no witness with $|Z|\le\tilde\beta$. If a child is doomed and the checks pass, the output is doomed, unless one of the $2\mu+2$ choices lies in a set of probability at most $2^{-t}$. That set is decidable from the earlier messages and choices and the secrets.

*Proof.* A tie has integer weights of $\ell_1$ norm at most $\alpha$ on asked rows, and any weights on kept rows. The functions cancel and leave noise at most $N$, so it is indeed a pointer. Each use of the halving lemma below names one bad set. Suppose that no choice is bad, and that no tie has a phase above $\Lambda$ on any column.

*Start.* Some mixture $a$ of the doomed child $c$ has a phase $x$ with $|x|>N\tilde\beta/2$, and every mixture has $\sum_j\Vert E_j\Vert\le p_0N$. Take $`e<\ell`$ with $X=2^e|x|\in(q/4,q/2]$, so that $`2^eN<2X/\tilde\beta`$. Write $\xi(Z_j)=\sum_ib^i\xi(c,j,i)$ for a reading recomposed from the digits. Row $(c,a,j,e)$ has one reading $\xi$ in its row group, under a secret $s'$, and another $\xi'$ in its cell group, under $s'+2^es_j$. With $\Xi=\sum_j\xi(Z_j)-2^e\sigma^\top V$, the check on commitments gives $\sum_j\xi'(Z_j)=\Xi+2^ex$. So there are two cases.

- *A false row:* $|\Xi|>X/2$. The *score* of a vector $v$ in round $i$ is then $`\sum_j\xi^{(j)}(Z_j)-\langle v,\Pi_{i-1}V\rangle`$, where $\xi^{(j)}$ is its reading in row group $(c,j)$. Put $\Lambda'=B\Lambda$.
- *A long cell:* some vector of cell group $e$ reads at least $X/2B$ on a column $`c^*`$. The score is then the reading on $`c^*`$. Put $\Lambda'=\Lambda$.

*Rounds.* Scores are linear along $\Psi_i$, and move by at most $\Lambda'$ across a tie among asked rows. Let $D_i$ be the largest size of a score after round $i$. The mixing, the tie, the largest of $w$ diagonal terms and the projection leave $`D_i\ge(D_{i-1}/2-\Lambda')/2w`$. So $`D_\mu\ge D_0/(4w)^\mu-\Lambda'`$.

*End.* For a false row, step 4 makes the phases of a vector's last ties recompose to its score, so $`D_\mu\le B\Lambda`$. But $D_0>q/8$ gives $`D_\mu>3B\Lambda`$.

For a long cell, the vectors start with a total $\ell_1$ norm of at most $2^eftp_0N$ over $\mathbb{Z}$. Each $u_a$ is bounded by the total, which grows by at most $t^2$ per round. So a last vector has

```math
|\langle v,Y^{(0)}\rangle|\le2^et^{2\mu-1}fp_0NY_{\max}<\frac X{4B(4w)^\mu}.
```

But $`D_\mu\ge X/(2B(4w)^\mu)-\Lambda`$. So the vector with that score has a last tie with a phase above $X/(4B(4w)^\mu)-\Lambda>\Lambda$ on $`c^*`$.

Both cases are contradictions. Hence some tie exceeds $2N\tilde\beta$ on a column, and the fold leaves a lane above $N\tilde\beta$. ∎

The matrix $`M^*`$ has $`n_*=ftt'\ell+(ft'+\ell)\mu tw^2+(ft'+1)L`$ rows, and an output can be merged again if $t'=t$, $`tn_*\le\bar m`$ and the conditions of HQ on $b$ and $\beta$ hold. For fixed $\mu>2$, $\bar m=O(m)$ and $w=tm^{1/\mu}$, the modulus is polynomial and $`n_*`$ grows like $m^{2/\mu}$, so this holds for large $m$. But [at $t=150$ and $f=2$](../../code/short-proofs/release-absorb-proofs/parts_d_e.py) it needs $\bar m>2^{43}$, whatever $q$ is.

HQ′ meets (Dg1), and Theorem H′ gives the lazy soundness that mode D asks of a merge. Call a partial transcript of a node doomed if a check in its history has failed, or if a child is doomed and none of the node's choices so far is bad. A query makes at most two independent choices. The bad set of the first is fixed by data that precede the query, and that of the second is fixed once the first is made, so the error is $2^{1-t}$ per query. To carry Theorem 1 of HQ over to mode D, we would also need a leaf whose questions read no message. The leaf of HQ reads its prover's answers, and finding one that does not is an open problem.

## Part F. What weights cost, and how advice helps

A released wallet proof ends in a linear check $\langle u,f\rangle=0$. The weights $u$ come from a large public table, such as the circuit's wiring, combined with that proof's own challenges. Anyone can compute them, but they differ from proof to proof, so the direct way makes one pass over the table for each.

Theorem T limits what a linear batch test can save by itself: run backwards, at about four times its cost, it essentially computes all the weights. A little *advice* does better. Suppose that proof $i$ claims $y_i=a_i^\top Tb_i$ for a matrix $T$, and comes with the vector $H_i=Tb_i$. The absorber computes $r^\top T$ once, for a random $r$. Each proof then costs three inner products, to test $r^\top H_i=(r^\top T)b_i$ and $y_i=a_i^\top H_i$. Theorem AT, behind Theorem 35, does this inside a sumcheck.

### 1. Transposing a batch test

Take $N$ wallet proofs over a finite field $K$. A record $\mathrm{rec}$ holds a circuit identifier $\mathrm{id}$, a statement and digests. Its *challenge vector* $\kappa\in K^k$ is whatever the verifier computes from it and the oracle $G$ outside the circuit. $\mathsf{Link}$ fixes the proof's views $z$, and fixed maps, common to all proofs, turn the released data into *features* $f\in K^L$ with $f_0=1$. $\mathsf{Check}$ is $\mathsf{Link}$ together with $`\langle u_{\mathrm{id}}(\kappa),f\rangle=0`$. The weights have *table form* if

```math
u_s=\sum_cT_{\mathrm{id}}[c,s]\,e_c(\kappa),
```

where $c$ is a tuple of indices and $e_c$ is a product with one factor for each. Let $T$ have $S$ nonzero entries.

A *linear batch test* takes $\kappa_i$, $f_i$, a value $y_i$ and advice $H_i\in K^h$ for each proof. The true ones are $y_i=\langle u_i,f_i\rangle$ and $H_i=M(\kappa_i)f_i$, for a matrix $M(\kappa_i)$. The test draws randomness $\omega$, from one distribution for all $\kappa$, and accepts if a field element $g$ is zero. Think of a sumcheck absorber run on fresh challenges, final opening included, with the verifier's checks combined into one. We ask three things.

- **Linearity.** One program computes $g$, constants included, in $C$ field operations. It branches only on $(\kappa,\omega)$ and is defined at $(f,y,H)=0$. For fixed $(\kappa,\omega)$, $g$ is a formal linear form in free variables $(f,y,H)$.
- **Completeness.** For all feature vectors with true $y$ and $H$, $g=0$ for every $\omega$.
- **Soundness.** For every $\kappa$, all feature vectors, every $H$ and every $y$ with a false entry, $\Pr[g=0]\le\varepsilon$.

**Theorem T (transposition).** Let $\mathcal{D}$ be the span of the differences of feature vectors. A linear batch test gives a randomized program, with divisions and zero tests, of $(h+1)(4C+2NL)+O(Nh^3)$ operations. On every $\kappa$ it outputs vectors $`u'_i`$ that all agree with the $u_i$ on $\mathcal{D}$, except with probability $N(h+1)\varepsilon$.

*Proof.* Write $`g=\sum_i(\mathsf{a}_i\cdot f_i+\mathsf{b}_iy_i+\mathsf{c}_i\cdot H_i)`$. These coefficients are the gradient of $g$, which costs $4C$ by the theorem of [Baur and Strassen](https://doi.org/10.1016/0304-3975%2883%2990110-x). (Run the program, then go backward. A product or quotient costs two operations on the way back, and the contributions along at most $2C$ wires are summed in at most $C$ additions, since the first to reach each value is a copy.) Completeness at two values of $f_i$, with the other proofs equal, makes $`\mathsf{a}_i+\mathsf{b}_iu_i+\mathsf{c}_iM(\kappa_i)`$ vanish on $\mathcal{D}$. It remains to cancel the last term by combining several draws of $\omega$.

Fix $i$, and let $U$ be the span of the $`(\mathsf{b}_i,\mathsf{c}_i)`$ drawn so far. If $(1,0)\notin U$, some $(\delta,\eta)$ orthogonal to $U$ has $\delta\ne0$. Adding it to a true $(y_i,H_i)$ makes $y_i$ false, and gives $`g=\mathsf{b}_i\delta+\mathsf{c}_i\cdot\eta`$. So a fresh draw enlarges $U$ except with probability $\varepsilon$. After $h+1$ draws, elimination finds $\theta$ with $`\sum_j\theta_j(\mathsf{b}_i,\mathsf{c}_i)^{(j)}=(1,0)`$, and $`u'_i=-\sum_j\theta_j\mathsf{a}_i^{(j)}`$ costs $2L(h+1)$. Take a union bound over $i$. ∎

Without advice, then, $C\ge C_u/4-NL/2-O(N)$, where $C_u$ is the least cost of a randomized program of this kind, with this output and this error. The factor 4 matters, since the savings at stake are of that size. The weights $`u_{i,0}`$ are not recovered, because $f_0$ never varies. In table form the theorem says something only if $2(h+1)L$ is below the direct cost of one $u_i$, which is $2S$ plus that of $e$. Even then $C_u$ can lie below $N$ times that cost: for proofs of one identifier the weights are one matrix product, which fast matrix multiplication speeds up when the table is large and dense. The theorem does not cover Frobenius maps, bit slicing, merges that take features after folding, or programs that use a promise on $z$, such as that it holds bits.

### 2. The advice compiler

Take a merge whose first message holds the records of its slots, and that proves $\sum_i\alpha_i\langle u_i,f_i\rangle=0$ by sumcheck rounds over $s$ and $i$. We assume the conditions of Theorem 35. Each factor of $e$ is a tensor of affine forms in $\kappa$, the merge's challenges meet a term of $T$ only as one scalar per equation, and rounds run over the full cube of each index. The first two conditions depend on the wallet proof, which fixes $e$ and the terms of $T$, and are to be checked for each one.

The compiler runs the merge's rounds on other weights, so we say what the merge must give for arbitrary ones. Let round $a$ be its first sumcheck round. A *weight rule* gives a table $W=(W_{i,s})$ and a value $y$, as functions of the statement and of the messages and challenges before round $a$. The *open merge* for this rule runs the sumcheck on the claim $`\sum_{i,s}W_{i,s}f_{i,s}=y`$. Where the verifier would evaluate the multilinear extension of $W$, at the end point $(\sigma,\iota)$, it takes a value $w$ from the prover's next message. It reads $W$ nowhere else. An open merge may also have *inserted* rounds, before round $a$ or between $w$ and the last challenge. Their messages are hashed like the others and bind no item, and only the weight rule reads them or their challenges. We ask three things.

- **(Ad1) Features come first.** Each $f_i$ is a function of the record in slot $i$ and of views of items that are bound before the challenge $\alpha$, which precedes round $a$. The map $`\mathrm{Up}_i`$ returns $\bot$ if $\langle u_i,f_i\rangle\ne0$, and is otherwise a map $`\mathrm{Up}_i^0`$. If some $\langle u_i,f_i\rangle$ is nonzero, then so is the sum over $i$, unless $\alpha$ falls in a bad set of density at most $`\varepsilon_{\alpha}`$.
- **(Ad2) Opening reads no weight.** For every weight rule and any inserted rounds, the open merge meets F0, F1, F2, F4 and F5, with the same algorithms and certificates.
- **(Ad3) Soundness for any weights.** For every weight rule and any inserted rounds, there are bad sets as in F3, of the merge's own densities and empty in the inserted rounds. For an opening family of a valid pair, if no challenge is bad and $w$ is the true value, then the claim is true of the views and no $`\mathrm{Up}_i^0`$ returns $\bot$.

They say that the merge's proof of F3 is the usual one for a sumcheck, which follows a false claim to a false value at the end point whatever the summand's public factor, and that its other checks are on commitments and norms. The merge itself is the rule $W_{i,s}=\alpha_iu_{i,s}$, $y=0$, with $w$ checked directly.

Split the table index as $c=(b,c')$, so that $`e_c(\kappa_i)=e_i[b]\,e'_i[c']`$. The advice is

```math
H_i[b]=\sum_{c',s}T[b,c',s]\,e'_i[c']\,f_{i,s},
```

which anyone can compute after the wallet proof's last challenge. The absorber goes through four stages, in which a tilde marks a multilinear extension.

1. Rounds over $b$, on $\sum\alpha_ie_i[b]H_i[b]$, end at a point $\beta$.
2. It computes $T'=\tilde T[\beta,\cdot,\cdot]$, once for each identifier in use. The original rounds, on the weights $`W_i=\alpha_i\,\tilde e_i(\beta)\,T'e'_i`$, end at $(\sigma,\iota)$. It sends the value $w$ of the weights there.
3. Rounds over $c'$ on the claim $w$ remove the rest of the table.
4. What is left is a sum of terms $`\mathrm{eq}(\iota,i)\,\alpha_i\,\tau\prod_{j\le B}\ell_j(\kappa_i)`$, where the $\ell_j$ are affine and the verifier computes one scalar $\tau$ for each identifier and term.

Terms free of $T$ stay out of the advice. The prover sends their batched sum $y_0$, stage 1 starts from $-y_0$, and a fresh challenge $\lambda$ rejoins the two claims after $\beta$. Their weights $W^0$ then enter stage 2 as $\lambda W^0$. The verifier evaluates $\tilde W^0(\sigma,\iota)$ as the original merge does, and stage 3 starts from $w-\lambda\tilde W^0(\sigma,\iota)$.

Stage 4 has two forms. In the *direct* form, which is Theorem 35, the verifier evaluates the sum, at about $B$ products per proof and term. In the *open* form, rounds over $i$ of degree $B+1$ end at $\iota'$. The prover sends the values $\tilde\kappa_j(\iota')$, and the verifier checks a combination of them with independent random coefficients, drawn after the values are sent, at about $k+5$ products per proof in all. In both forms the verifier also derives each $\kappa_i$, and makes one pass over the table per identifier to get the $\tau$. The rounds of stages 3 and 4 come before the challenge of the fold, which stays last.

**Theorem AT (advice).** Under (Ad1) to (Ad3), in the direct and open forms, the new merge meets F0 to F5. So Theorem 1 of [the extraction page](../recursion/release-then-fold-extraction.md) applies, given its other conditions. A new round has error at most its degree over $|K|$: the degree is 2 in binary rounds over $b$ and $c'$, $B+1$ in rounds over $i$, and 1 for batching. The wallet proof gains no challenge, on-chain byte or item to be read, and hiding gains no term.

*Proof.* Let $y'$ be the claim at the end of stage 1. The weights $W+\lambda W^0$ and the value $y'+\lambda y_0$ depend only on the statement, messages and challenges before round $a$, so they form a weight rule. The new merge is the open merge for this rule, with the rounds of stages 1, 3 and 4 inserted and with their checks added to $\mathrm{Vis}$. It keeps the same digests, claims, certificates and algorithms. Further checks only shrink the set of valid pairs, and F0, F2 and F5 do not mention it. So (Ad2) gives F0, F1, F2, F4 and F5.

For F3, define the true $H_i$ from the views and records. By (Ad1) they are fixed before $\alpha$, so a bad set of any new round may depend on them. The advice that was sent enters no equation of the verifier. In each new round, let the bad set be the roots of the sent polynomial less the true one, if that is nonzero. For a batching challenge, let it be the roots of the combination of the defects, all fixed earlier, if one is nonzero. Keep the bad sets of (Ad1), and of (Ad3) for this rule.

Take an opening family, and suppose that no challenge is bad. We go backward. The verifier evaluates the last form of stage 4 itself. In the open form it checks a random combination of the $\tilde\kappa_j(\iota')$, so these are true, and it computes the extension of $i\mapsto\mathrm{eq}(\iota,i)\alpha_i\tau$ at $\iota'$. So the claims of stages 4 and 3 are true in every round. The first claim of stage 3 is that $w-\lambda\tilde W^0(\sigma,\iota)$ equals $`\sum_{c'}\sum_i\mathrm{eq}(\iota,i)\,\alpha_i\tilde e_i(\beta)\,\tilde T[\beta,c',\sigma]\,e'_i[c']`$, with the table of slot $i$'s identifier, and this is the extension of $W$ at $(\sigma,\iota)$. At its end point $\gamma$, both $\tilde e_i(\beta)$ and $`\tilde e'_i(\gamma)`$ are products of affine forms in $\kappa_i$, one for each bit, because $e_i$ and $`e'_i`$ are tensors of such forms. That is the sum of stage 4.

Hence $w$ is the true value for the joined weights, and (Ad3) makes the joined claim true and every $`\mathrm{Up}_i^0`$ succeed. The challenge $\lambda$ is not bad, so $y_0$ is true and $`y'=\sum_i\langle W_i,f_i\rangle=\sum_i\alpha_i\tilde e_i(\beta)\tilde H_i(\beta)`$. That is the true value at the end of stage 1, so its first claim holds: $`\sum_{i,b}\alpha_ie_i[b]H_i[b]=-y_0`$. This is $\sum_i\alpha_i\langle u_i,f_i\rangle=0$, and by (Ad1) every $`\mathrm{Up}_i`$ succeeds.

The advice is a public function of record and body, so whoever can simulate those can simulate it. ∎

False advice only makes the batch proof fail. For the costs, let the support of $T$ have $h$ values of $b$, $n_1$ of $(c',s)$ and $n_2$ of $c'$. In the open form the absorber spends about $3h+n_1+n_2+B^2$ products per proof, and one pass over the table per identifier. If the indices fill their cubes, the batch proof grows by $2\log_2h+2\log_2n_2+(B+1)\log_2N+k+2$ elements.

## Part G. How much history can a prover exhibit?

Extracting one step of a recursive proof gives accepted children, and extracting again gives theirs. Why should this ever reach a base step? Theorem K4 gets termination from a trusted party's records. Theorem 38 instead leaves a term for the probability of a long backward walk, which the headers alone cannot bound if identity steps are allowed.

Suppose, though, that each proof commits to its children's commitments, and to the $v$ hash calls that gave each child its challenges. Whoever committed must already have made those calls, or else can open the commitment in two ways. So a prover who made $Q$ queries in $s$ adaptive rounds should be able to exhibit only $1+Q/v$ nodes later, and only $1+s/v$ along one path. Theorem X proves this, up to terms for breaking the commitment and for guessed or equal answers of the hash.

The hash $H$ here is a random oracle, outside every circuit. A recursive proof computes its hash in the circuit, so applying the bound there assumes that the concrete hash obeys it too. That is the usual random-oracle heuristic. No result of the main page uses the bound.

### Rungs

Let $H$ have answers of $\sigma$ bits, independent of the commitment key. The relation that opens a commitment $c$ to a message $\mu$ does not call $H$. Let $\mathrm{Bind}(t)$ bound the probability of opening one $c$ to two messages in time $t$.

A *rung* at $c$ is an opening whose $\mu$ lists, for each child that is present, a commitment $c_i$, messages $a_1,\ldots,a_v$ and the chain

```math
u_1=H(c_i,a_1),\qquad u_{l+1}=H(u_l,a_{l+1})\quad(l<v).
```

Inputs are tagged with their position. We call commitments *labels*, and $H(c_i,a_1)$ the *first call* of $c_i$.

The attacker has two stages, and no advice on the key or $H$. The first, $`\mathcal{A}_1`$, comprises every prover that runs once key and tags are fixed. In time $t_1$ it makes $Q\ge14$ distinct queries, its *log*, and outputs $c_0$. They come in $s$ rounds, the inputs of a round being fixed before its answers.

The second, $`\mathcal{A}_2`$, may query $H$ too, and in time $t_2$ it outputs rungs from $c_0$ down, in a canonical order. Either it follows the pointer $J$ of Theorem 38, which reads only the current $\mu$, or it searches depth first. In that case it visits each label once, opens it on that visit, bases included, and stops at a back edge. The time $t=t_1+t_2$ counts queries, and comparing the rungs with the log.

**Theorem X (exhibited walks).**

(a) Let $E_1$ be the event that some listed call is outside the log. Then $\Pr[E_1]^2\le\mathrm{Bind}(t_1+2t_2)+2^{1-\sigma}$.

(b) Let $E_2$ be the event that $E_1$ does not occur but the rungs contain a cycle. Then $`\Pr[E_2]^2\le Q\,(\mathrm{Bind}(2t)+2^{-\sigma})`$.

(c) Let $E_3$ be the event that $E_1$ does not occur, but a rung at some $c$ lists an answer from a round no earlier than that of $c$'s first call in a parent's rung. If $\mathrm{Bind}(T)\le T/W$ for every strict time $T$, then

```math
\Pr[E_3]\le2.4\sqrt{3Q^{1.5}t/W}+3Q^2/2^\sigma.
```

(d) If the commitment is statistically hiding, it hides a rung's message for every $H$.

Suppose also that no label is opened in two ways, that no two answers are equal, and that none equals the chain field of a query from the same or an earlier round, where each query of $`\mathcal{A}_2`$ counts as a later round of its own. This fails with probability at most $\mathrm{Bind}(t)+2t^2/2^\sigma$. Then without $E_1$ and $E_2$ the rungs have at most $1+Q/v$ labels, and without $E_1$ and $E_3$ a path has at most $1+s/v$.

*Proof of all but (c).* (a) Fix the final state of $`\mathcal{A}_1`$, and run $`\mathcal{A}_2`$ twice, with fresh answers outside the log. Both runs meet $E_1$ with probability at least $\Pr[E_1]^2$. They visit the same labels for as long as their messages agree, and a disagreement breaks binding. If they agree up to the first rung with an outside call, that rung is valid in both. One run fixes that call's input and listed answer, which the other's oracle matches with probability $2^{-\sigma}$, in either order.

(b) Let $c$ be the label at which the walk first closes a cycle, and let query $i$ be its first call in the rung that does so. Fork $`\mathcal{A}_1`$ there, with fresh answers from $i$ on. Both runs have a cycle with the same $i$ with probability at least $\Pr[E_2]^2/Q$, and input $i$, which names $c$, is the same in both. Follow both cycles from $c$, and suppose that no label has two different openings in the two runs.

Then the cycles do not part. Under the pointer $J$ the next label is a function of the message. In a depth-first search, suppose that they part at a label $x$, and say that the second run takes the later child. That run never finishes $x$, but it had finished the earlier child $a$, and every child of a finished node is finished. The first run's cycle leads from $a$ back to $x$ through the same messages, which would make $x$ finished too. Hence both runs hold the same rung that lists the answer to query $i$, and the two answers agree with probability $2^{-\sigma}$.

(d) Statistical hiding holds for every message, whatever answers it lists.

For the exceptional event, two openings of a label cost $\mathrm{Bind}(t)$, two equal answers at most $t^2/2^{\sigma+1}$, and an answer equal to a chain field fixed before it at most $t^2/2^\sigma$. Outside it, two chains that share a call share all earlier ones, so distinct labels have disjoint chains in the log. Every label but $c_0$ has one, which gives the count of labels. ∎

*Proof of (c).* We rewind to the late answer. The label $c$ was already one of at most $Q$ candidates then, so after about $2\sqrt Q$ successful reruns a label is likely to repeat, with another answer in its message.

Number the queries in round order. A run *succeeds at* $i$ if $E_3$ holds and $i$ is the least listed query that witnesses it. Let $(c,\mu)$ be the first rung that does so. Let $`\mathrm{st}_i`$ be the key, the randomness of $`\mathcal{A}_1`$ and the answers before $i$, and let $p_i$ be the probability of success at $i$ given $`\mathrm{st}_i`$. This state fixes all inputs through the round of $i$, and so fixes input $i$ and a set of at most $Q$ labels that contains $c$.

The solver simulates $H$ and runs once. On success at $i$ it reruns from $`\mathrm{st}_i`$, with fresh answers and fresh randomness for $`\mathcal{A}_2`$, until it has $m$ successes at $i$, where $m$ is least with $\binom m2\ge2Q$. Then $`m-2<2\sqrt Q`$, so for $Q\ge14$ we have $m\le3\sqrt Q$ and $\binom m2\le2Q+m-2\le2.59Q$. Given $`\mathrm{st}_i`$ the successes are independent and identically distributed. By Maclaurin's inequality, their labels all differ with probability at most $`\prod_{k<m}(1-k/Q)\le\exp(-2)`$.

Two equal labels break binding unless their messages are equal too. In that case the answers to query $i$ both equal the one that $\mu$ lists. Given success, that answer has point mass at most $2^{-\sigma}/p_i$, and the loop is entered with probability $p_i$, so this costs $`Q\binom m2\,2^{-\sigma}`$ in all. In the same way the expected number of runs is at most $Qm$. Lemma 2 of [the extraction page](../recursion/release-then-fold-extraction.md) cuts expected time to strict time, and gives

```math
(1-\mathrm{e}^{-2})\Pr[E_3]\le t/W+2\sqrt{3Q^{1.5}t/W}+2.59\,Q^2/2^\sigma.
```

The claimed bound is trivial unless $`3Q^{1.5}t/W<1`$. Then $t/W\le\sqrt{3Q^{1.5}t/W}/157$, as $Q\ge14$, and $(2+1/157)/0.864$ is below $2.4$.

For the depth, take a path $c_0,\ldots,c_d$, and let $r_k$ be the round of $c_k$'s first call in the rung at $`c_{k-1}`$. The $v$ calls of a chain lie in the log, in rising rounds. Without $E_3$ the chain of $`c_{k+1}`$ ends before round $r_k$, so $`r_k\ge r_{k+1}+v`$. Hence $s\ge r_1+v-1\ge dv$. ∎

Take $Q=t$, $\sigma=256$ and $\mathrm{Bind}(T)\le T/2^{186}$, the [core-SVP cost](../../conventions.md#lattices) of SIS in ML-DSA-65. Then the bound on $\Pr[E_2]$ [reaches 1/2](../../code/short-proofs/release-absorb-proofs/parts_g_h.py) at $t=2^{91.5}$, and that on $\Pr[E_3]$ at about $2^{72}$. To conclude that an extractor stops, we must let it run as $`\mathcal{A}_2`$ for up to $2+Q/v$ labels, or $2+s/v$ along a path, so the theorem helps only if that many steps keep $t_2$ small.

The theorem does not apply to a commitment that is itself a hash tree under $H$, because opening such a commitment would call $H$. Earlier work handles that case: Theorem 1 of [Chakraborty et al.](https://eprint.iacr.org/2025/311) bounds the size of the exhibited graph. The proofs of sequential work by [Mahmoody, Moran and Vadhan](https://eprint.iacr.org/2011/553) and by [Cohen and Pietrzak](https://eprint.iacr.org/2018/183) are built on round counting.

## Part H. Turning, releasing and masking in the two-challenge merge

[The two-challenge merge](../recursion/two-call-lattice-merge.md) of Theorem 16 reveals $`v=M\psi^*`$, for its witness matrix $M$ and a random vector $`\psi^*`$. With as many independent $`\psi^*`$ as $M$ has columns, these vectors give all of $M$, so the merge is only for public witnesses. This Part adds three things to it. A child whose claim lies on the wrong side of $M$ can be turned without a third query, unless it is cut. A secret witness can enter through a release, whose binding we prove. And we sketch how to mask a witness so that the new instance is independent of the old, although the history still links them.

### The merge

We use the notation of the two-challenge merge, and from here on all numbered results, rules and lettered sections are from its page. The ring $R$ has degree $d=256$, and $K$ is its field of fractions. Fold challenges $c$ are ternary of weight $w=27$, with invertible differences modulo $q$.

An *instance* has an identifier $\mathrm{id}$, a commitment $U=A(M)$ to an $n_1\times n_2$ matrix of $N$ coefficients, two digests and one claim. The claim is $\psi^\top M=u$ on the *row side*, and $M\psi=u$ on the *column side*. A *fresh* instance has no digests and no such claim. An honest $M$ is integral, of norm at most $\beta$. The extractor finds only a matrix over $K$ that is *tight* at a scale $b$: its denominator is bounded, and its *height*, which multiplies denominator and size, is at most $B$. Row-side inputs are merged as follows.

1. The prover writes $`M_i=\sum_{j<k}\theta^jM_{ij}`$, with balanced low digits. Its message $m_1$ holds $\mathrm{id}$, the inputs in full, the commitments $`U_{ij}=A(M_{ij})`$ for $j\ge1$ and a nonce. The verifier derives $`U_{i0}=U_i-\sum_{j\ge1}\theta^jU_{ij}`$, which ties the digits to the input. The oracle $G$ turns the digest $d_1$ of $m_1$ into a vector $`\psi^*`$, drawn from a discrete Gaussian $\chi^{n_2}$ whose entries have mean squared norm at most $\tau^2$.
2. The message $m_2$ holds the $`v_{ij}=M_{ij}\psi^*`$ and a nonce, and $c=G(\mathrm{id},2,d_1,d_2)$. With $`v_i=\sum_j\theta^jv_{ij}`$, the verifier makes the *switch check* $`\psi_i^\top v_i=u_i\psi^*`$ over $R$. It also makes the *height test* $\Vert v_i\Vert_2^2\le x\tau^2\beta^2$, which enforces tightness at $b^2=4x\beta^2$.
3. The output has witness $`\sum c_{ij}M_{ij}`$, commitment $`\sum c_{ij}U_{ij}`$ and the column-side claim $`(\psi^*,\sum c_{ij}v_{ij})`$.

The *narrow* parameters have two inputs, $k=2$, $\theta=13$, $x=2.5$ and $\beta=68\sqrt N$. The *radius* is the norm of the Module-SIS solution that a cheating prover yields. It is proportional to the quality $\gamma$ of one lattice reduction, which only the security proof runs. We take $\gamma=2^{2.5}$, for an exact shortest vector in dimension 256 at the usual heuristic sieving cost of $2^{75}$.

### Turning a child

Sides alternate, so a child on its parent's side must be *turned*: for a fresh $\psi'$, the prover sends $u''=\psi'^\top M$, and the verifier checks it against the old claim. Proposition 11 draws $\psi'$ in an extra round of the parent. But the child's last query already comes after all its messages, and can supply $\psi'$ too.

Work in Sections C to E, on the column side, and drop rule 2, which makes sides alternate. Let each oracle entry $(\mathrm{id},2,d_1,d_2)$ hold, beside $c$, an independent block $\psi'$ drawn from $\chi^{n_1}$ (from $\chi^{n_2}$ on the row side). For an input $i$ with claim $M_i\psi_i=u_i$, let $`\psi'_i`$ be the block at its own identifier and digests. The parent's $m_1$ also holds $`u''_i=\psi_i'^\top M_i`$, and the switch check becomes

```math
u''_i\psi_i=\psi_i'^\top u_i,\qquad\psi_i'^\top v_i=u''_i\psi^*.
```

**Proposition (turn from the child's last query).** For such an input, let the extracted relation gain the clause $`\psi_i'^\top W=u''_i`$, and keep $W\psi_i=u_i$ only if the input has a child node in the tree. Then Theorem 1 holds at the same radius $\rho$, with the added error and the run factors of Proposition 11. For a cut input, with $n_1\ge2$ and length caps that admit the $u$ below, the clause $W\psi_i=u_i$ is not enforced.

*Proof.* The blocks $\psi'$ form one more family in the sense of Section D. The extractor's steps change only coordinates of $c$, so the parts *Opening*, *Cost* and *Walk* of the proof of Theorem 1 stand. Split the false inputs into two cases, each with its own rerun, which costs what it does in Proposition 11.

In the first, $W_i$ is not tight, a late opening or a row-side claim is false, or $`\delta=\psi_i'^\top W_i-u''_i\ne0`$. Argue as in Theorem 1. The entry of $`\psi'_i`$ is named by $m_1$ and has a lower level, so it stays fixed when $`\psi^*`$ is redrawn, and the second check gives $`\delta\psi^*=0`$.

In the second, the input has a child node with messages $m_1^i,m_2^i$, the matrix $W_i$ is tight, and $\delta=W_i\psi_i-u_i\ne0$. The first check gives $\psi_i'^\top\delta=0$. Apply Lemma 10 to the block $`\psi'_i`$, with $\varsigma=(m_1^i,m_2^i,W_i)$. The block's entry names the child's identifier and both digests, so the child's $\psi_i$ and $c$ are fixed with the rest of the oracle. The verifier found $U_i$ and $u_i$ equal to the child's output, a function of $m_1^i$, $m_2^i$ and $c$. So $\varsigma$ fixes $\delta$, and $\psi'^\top\delta=0$ has probability at most $(1+\epsilon)/N_0$ by Lemma 3(ii).

Suppose that the rerun returns a different $\varsigma$. Both runs show a child node with the same digests, so different messages are a collision. Otherwise two tight matrices open the same $U_i$, and binding gives a solution of norm $\gamma bB^{2/d}\le\rho$.

For the last claim, take a valid $M$ and any digests. Put $u=M\psi+\delta$, with $\delta\ne0$ over $R$ and $\psi'^\top\delta=0$. Both checks pass. ∎

### Releasing a secret witness

A wallet can end its proof in a masked fold $z=y+\sum_jc_jW_j$ of its secret columns, as in the polynomial commitment of [Hwang, Seo and Song](https://eprint.iacr.org/2024/306). The public $z$ is a fresh instance's witness, and its evaluation claim is a *late opening*: a linear claim modulo an ideal $\mathfrak{a}$ that is *rough*, having only large prime factors. The height test acts on $z$ alone, and the secret columns need only be bound, and readable modulo $\mathfrak{a}$. But the merge's extractor now returns a fraction for $z$, which makes binding dearer.

**Lemma (radius of a released wallet proof).** Let $\bar c$ and $\bar c'$ be differences of distinct challenges in $R$, each challenge having $\Vert c\Vert_2^2\le w$ and operator norm at most $\Theta$. Let $A(z_1-z_2)=\bar cU$ and $A(z_3-z_4)=\bar c'U$, and let the views $(z_1-z_2)/\bar c$ and $(z_3-z_4)/\bar c'$ differ in $K$.

(i) If the $z_l$ are integral of norm at most $\beta$, and $`8\Theta\beta<q`$, they give a Module-SIS solution of norm at most $8\Theta\beta$.

(ii) If they are only tight at scale $b$, as Theorem 1 extracts them, one lattice reduction as in Lemma 2 gives a solution of norm at most $`\rho^*=\gamma k_4\,2\sqrt{2w}\,B^{4/d}b`$, provided that $`\rho^*<q`$.

(iii) If $\mathfrak{a}$ is rough, $z_1$ and $z_2$ are tight and $\bar c$ is a unit modulo $\mathfrak{a}$, the view can be read modulo $\mathfrak{a}$.

*Proof.* The vector $\bar c'(z_1-z_2)-\bar c(z_3-z_4)$ is nonzero and in the kernel of $A$. In (i) its norm is at most $2\cdot2\Theta\cdot2\beta$. For (ii), clear its denominators by Lemma 2, with four terms and $`E_{\mathrm{v}}^2=b^2(|\bar c_{\mathrm{v}}|^2+|\bar c'_{\mathrm{v}}|^2)`$, of mean at most $8wb^2$. For (iii), use Lemma 1(ii). ∎

Here $k_4^2=27/16$, and $`\rho^*`$ is the merge's own formula for its radius, now applied at the scale of the released instance too. At the narrow parameters [we compute](../../code/short-proofs/release-absorb-proofs/parts_g_h.py) $`\rho^*=2^{11.17}\beta`$. That is 4.7 bits above $8\Theta\beta$ at $\Theta=11$ and 4.1 bits at $\Theta=17$, and a parent with many inputs ($x=11.1$) adds 1.1. Commitments grow as the square of the radius in bits, so by a factor of 1.3 to 1.5 as $8\Theta\beta$ falls from $2^{29}$ to $2^{21}$.

In return the wallet should need no second commitment, digits, projection or range sumcheck, but all its messages except $z$ stay listed. The lemma covers binding only. F3 for the wallet proof on such views, and its extraction below the tree, are open.

### Masking

To rerandomize a released witness $M$, its holder adds a Gaussian mask, in a merge with one input and no digits.

1. The message $m_1$ holds $\mathrm{id}$, the old instance and a salt, and gives $`\psi^*`$.
2. The holder draws a Gaussian matrix $Y$ of deviation $\sigma=\alpha\max\Vert cM\Vert_2$. The message $m_2$ holds $`v=M\psi^*`$, $U_Y=A(Y)$, $`v_Y=Y\psi^*`$ and a nonce, and gives $c$.
3. The holder keeps $z=Y+cM$ by rejection sampling, or else makes a new attempt at step 2. The new instance is $`(U_Y+cU,\psi^*,v_Y+cv)`$.

The new witness is long, so the holder *refreshes* it by an ordinary merge with one input and $k=6$ digits in base 13. At $N=2^{16}$ and $\alpha=13.3$, this brings its own $z$ back under the cap $\beta$. Four conditions keep the old instance out of the new.

- **(MR1) One width for all.** The maximum in $\sigma$ is over all valid $M$ and all $c$ of operator norm at most 11.5. The holder meets this filter by new attempts, so the challenge set stays the shared one. The height test on $M$ must not be retried, since an accepted $`\psi^*`$ would rule out some candidates for $M$. So it takes $x=95$, which fails with probability below $2^{-129}$ and adds 2.6 bits to the radius of the levels below. Nor may a length cap on $`v_Y=z\psi^*-cv`$ cause a retry, since $v_Y$ reads $M$. For a $16\times16$ matrix at the width $s=16.2$ of Lemma 7(iii), the coefficients of $v_Y$ have deviation about $2^{30}$, too large for the 32-bit caps there. So the holder retries if a coefficient of $`z\psi^*`$ exceeds $2^{34}$. Since $`\Vert cv\Vert_2<2^{28}`$, caps of 36 bits then always admit $v_Y$ and the new claim.
- **(MR2) Nonce.** Each attempt has a secret nonce of 256 bits. Without it, the new instance and a candidate $(U,M)$ would give all of $m_2$, and $d_2$ would confirm the link.
- **(MR3) Randomness.** The salt is secret, has 256 bits and does not read $`\psi^*`$. It is fresh, or derived from the holder's seed, fresh bytes, $\mathrm{id}$, the old instance and $M$. The mask, the nonce and the rejection bit are either all truly random, or all a PRF of $(\mathrm{id},d_1,M,\text{attempt})$ under the seed. So no $Y$ meets two challenges, and each attempt costs a new $A(Y)$. At $\alpha=13.3$ [we estimate](../../code/short-proofs/release-absorb-proofs/parts_g_h.out) that an attempt succeeds with probability 0.15. The mask and the rejection bit are sampled exactly: an error of $\delta$ in statistical distance for each coefficient and for the bit would add $`2n_{\mathrm{att}}(N+1)\delta`$ to the bound of Theorem M.
- **(MR4) Scope.** We compare instances of one identifier, which shows level, side and rank. They carry none of the quadratic claims of Theorem 3, whose point passes through such a merge unchanged and would link.

**Theorem M (mask, then refresh; sketch).** The masking merge is knowledge sound in the sense of Theorem 1. Under (MR1) to (MR4), the new instance, its digests and $z$, shown without the history, are independent of the old instance and witness in the following sense. Model the digest function as a second random oracle, with answers of 64 bytes. Let a distinguisher know two valid instances of one identifier, with their witnesses, and make $Q$ queries to both oracles. With true randomness and $`n_{\mathrm{att}}`$ attempts, it tells which one was masked with advantage at most $`2^{-127}+n_{\mathrm{att}}Q\,2^{-255}`$. With a PRF the independence is computational.

*Proof sketch.* Soundness is as in Theorem 1 with $k=1$, since $U_Y$ and $v_Y$ lie in $m_2$ and cancel in the difference of two answers. It needs only collision resistance of the digests. By [Lyubashevsky's](https://eprint.iacr.org/2011/537) rejection lemma, with constant $\exp(13.4/\alpha+1/2\alpha^2)$, an accepted $z$ is within $2^{-129}$ of a Gaussian that is independent of $`(M,\psi^*,c)`$. The retries read only $c$, $z$ and $`\psi^*`$, and the holder shows nothing if the height test fails, which has probability at most $2^{-129}$. These two terms, in both worlds, give the $2^{-127}$. Otherwise the new instance is $`(A(z),\psi^*,z\psi^*)`$. So the commitment needs no blinding. The salt and the nonce hide the inputs of the two digests, and make $`\psi^*`$ fresh. ∎

At $N=2^{16}$, with the cap on $z$ at 1% above $\sigma\sqrt N$ and $x=1.5$ in the refresh, the same script gives a radius of $2^{40.2}$, against $2^{25.3}$ without masking. The rule of Section I, which aims at the block size 638 of ML-DSA-65, is then met by rank 8 at $q=2^{48}-527$. All instances of a table share one key, so every commitment grows from 5.1 to 12.3 kB, and an ordinary record from 36 to about 50 kB. Keeping $x=2.5$ would give $2^{40.5}$, a 49-bit modulus and 12.5 kB. Even a witness of bits, with $\beta=\sqrt N$, would give $2^{34}$ at $x=1.5$.

The link to the old instance remains in the history. Counting their commitments and vectors, we estimate 37 kB for the masking merge and 101 kB for the refresh, with four queries between them. The level shows as well. So masking alone does not make [released proofs unlinkable](../../goals.md#r18).
