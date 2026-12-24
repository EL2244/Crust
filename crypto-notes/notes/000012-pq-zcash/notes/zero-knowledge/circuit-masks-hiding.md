# Hiding a plain hash-based proof with masks in the circuit

A hash-based proof in its plain form does not hide its witness, since the prover opens many linear combinations of the trace. The usual remedy builds random masks into the protocol. Here we put them in the *circuit* instead, as extra rows, columns and constraints that the prover treats like any others. We do this for a univariate proof built on FRI, and for a multilinear proof built on sumcheck, whose circuits must have public wiring.

With a change to the Merkle leaves and a retry loop, proofs of circuits that follow our rules are *witness indistinguishable* (WI): they do not reveal which of two witnesses for a statement was used. If the prover draws true randomness, rather than expanding a seed, this holds against unbounded attackers and for every hash function. So it survives recursion, where a circuit computes the hash, and one masked recursive step can hide which proofs went into it.

## 1. The idea

Tachyon, Zcash's proposed next protocol, *rerandomizes* a proof before handing it to others, so that it cannot be linked to its inputs ([Chapter 8](../../08-zero-knowledge.md)). A hash-based system can do that job with one more recursive step, provided that the step hides its witness. But this step's circuit computes the hash, so theorems that treat the hash as a random oracle do not apply to it. We therefore look for hiding that asks nothing of the hash.

Start with one column of a trace over a field $F$, encoded as the polynomial $f$ that interpolates it. Opening $f$ at a point of $F$ outside the rows reveals a weighted sum of the cells, in which no weight is zero. If the table has one spare row that nothing reads, and we fill it at random, the opened value is uniform. In the same way $t$ spare rows hide $t$ openings.

The harder part is that the prover also sends things that it *derives* from the trace, and a circuit cannot write random values into those. It can steer them, though. To prove a lookup, for instance, the prover commits to a column of fractions $m/(a-v)$, where $v$ is the value looked up, $m$ is a count and $a$ is a challenge. Let one spare row look up a dummy value with a random count $m$, and another with count $-m$. The lookups still balance, and the unmodified prover has put a random value into its own column.

The other messages yield to similar tricks. A constraint of the form (public factor) × (column) holds if the column is random on the rows where the factor vanishes, and zero on the others. Away from the rows the product is random, so it masks the quotient polynomial or the sumcheck rounds. Columns that nothing reads mask the polynomial that goes into the low-degree test. Random *tags*, appended to the tuples of a lookup, mask its denominators. Masks in the witness are an old idea, and Section 11 credits its many forms. The work here is to account for every message of two complete protocols.

**What this gives.** Fix any challenges that pass a public test. Then the clear messages and openings have exactly the same distribution for all witnesses (Theorems 5 and 7), unless the univariate prover meets a zero denominator, which is rare (Lemma 6). Since this holds for each such choice of challenges, it does not matter which hash picks them. That leaves the Merkle digests, which we hide by masking each leaf before it is hashed. This is the *coset leaf* of [unlinkable re-proofs](unlinkable-reproofs.md). Theorem 13 then bounds an attacker's advantage for every hash, and Theorem 16 applies the bound to a recursive step, under three assumptions on its circuit.

Our running example is a univariate proof of one table of $2^{14}$ rows, over the prime $p=2^{31}-2^{24}+1$, with challenges in an extension of degree 5 and with 56 queries. The masks need 275 of the rows and 13 more columns. The advantage is at most $2^{-134.9}$ for one proof, and $2^{-114.4}$ for an attacker who sees $2^{40}$ finished proofs. In our prototype, masked proofs of both protocols are 4 to 7 percent larger than plain ones and take about 1.3 times as long to make. If the masks force a table to double, the figures are 11 to 12 percent and 2.7 times (Section 10).

**Where it stops.** WI is weaker than zero knowledge, and does not protect a secret that the statement determines. The bounds above take about 63 MB of true randomness for each attempt at a proof, or about 1 MB with a generator for the salts (Section 9). Our prototype expands a seed instead, which makes the guarantee computational (Proposition 15). Soundness needs a condition on the masked circuit (Section 6), and it needs the coset leaf to bind. We prove binding in the random-oracle model, against classical attackers (Proposition 14). So unlike the hiding theorem, that proof covers one layer and does not reach recursion.

## 2. Notions and tools

The trace lives in a finite field $F$ of characteristic $p$, and the challenges in an extension $E$ of degree $D$. A *generator* is a nonzero $a\in E$ with $F(a)=E$. Any $D$ consecutive powers of a generator are a basis of $E$ over $F$, so they combine $D$ uniform cells into one uniform element of $E$.

Opening $f\in F[X]$ at $a\in E$ reveals it on the whole Galois orbit $[a]$, so we count opened points by orbits. A set $S\subset E$ is *closed* if it is a union of orbits, and then $`Z_S=\prod_{a\in S}(X-a)`$ lies in $F[X]$. By "$`f`$ on $S$" we mean $f\bmod Z_S$, that is, the values of $f$ at all points of $S$. On a closed set, a polynomial over $E$ and its $D$ coordinate polynomials determine each other.

A prover holds an instance $\mathbb{x}$, a witness $\mathbb{w}$ and its own randomness. In each round it sends clear messages and an oracle, which is a list of *leaves*, and it receives a challenge. The *view* lists the challenges and the clear messages, opened leaves among them. We often run the prover at a *fixed* challenge vector, which it receives whatever it sends. Our aim is the following property.

**(PWI) Pointwise witness indistinguishability.** There is a public predicate Good on challenge vectors such that, at each fixed good vector, the view has the same distribution for all witnesses of $\mathbb{x}$.

Because the distributions are exactly equal, a verifier gains nothing by choosing its challenges adaptively. This is Lemma 1(b) of [unlinkable re-proofs](unlinkable-reproofs.md).

**Lemma 1 (freezing).** Let each challenge be any function of the clear messages so far and of a string $\Omega_0$ that is independent of the prover's randomness. Replace the view by $\bot$ if its challenges are not good. Under (PWI), the joint distribution of $\Omega_0$ and the result is the same for all witnesses.

*Proof.* Fix $\Omega_0$. By induction on rounds, the prover's randomness produces a given view exactly if the view's challenges are the prescribed functions of its messages, and the prover run at those challenges sends those messages. So the probability of a good view does not depend on $\mathbb{w}$, and $\bot$ has the remaining probability. ∎

The next lemma, which is Lemma 1 of [the page on what one recursive step hides](proof-cycle-node-hiding.md), lets us spend randomness in stages. Each stage may depend on earlier randomness in any way, however nonlinear.

**Lemma 2 (sweep).** Let $\Omega_1,\Omega_2,\ldots$ be independent. Let $\Phi_i$ read only $\Omega_1,\ldots,\Omega_i$, and be uniform on a fixed set when all but $\Omega_i$ are fixed. Then $`(\Phi_i)_i`$ is uniform on the product of these sets.

*Proof.* $\Phi_i$ is uniform given $`\Omega_{<i}`$, which determine $`\Phi_{<i}`$. ∎

The last two lemmas make the examples of Section 1 precise. Spare rows hide as many points as there are rows, and $D$ dummy lookups with counts in $F$ reach all of $E$.

**Lemma 3 (interpolation).** Let $H$ be a subgroup of $`F^{*}`$, let $H'\subseteq H$, and let $S$ be closed and disjoint from $H$. Take the polynomials of degree below $|H|$, over $F$ or over $E$, that vanish on $H\setminus H'$. (a) If $|S|\le|H'|$, they take all residues modulo $Z_S$. (b) If $`|S|<|H'|`$ and $0\notin S$, so do those whose sum over $H$ is 0.

*Proof.* They are the products $`Z_{H\setminus H'}f`$ with $`\deg f<|H'|`$, and $`Z_{H\setminus H'}`$ is a unit modulo $Z_S$. The sum over $H$ is $|H|$ times the value at 0, so (b) asks that $X$ divide $f$, and $X$ is a unit too. ∎

**Lemma 4 (basis).** If $D\ge 2$, $p\ge D$ and $a$ is a generator, then the $1/(a-j)$ for $`0\le j<D`$ are a basis of $E$ over $F$.

*Proof.* Clearing denominators in a relation $\sum_j c_j/(a-j)=0$ gives a polynomial over $F$ of degree below $D$ with root $a$, which must be zero. Its value at $j$ is $c_j$ times a unit. ∎

## 3. Two oracle proofs

To hide every message we need a complete list of them. This section lists those of the oracle proofs, and Section 7 adds the Merkle digests and the proof-of-work nonces.

Both protocols work on *tables*, whose columns are *public* (fixed with the circuit) or *main* (the trace). Constraints tie together the cells of a row and the next, and lookups connect distant rows by passing tuples over numbered *buses*. Both may read $\mathbb{x}$.

A lookup *term* on bus $b$ is a count $m$ and a tuple $`v=(v_0,\ldots,v_{W-1})`$, padded with zeros, and it is evaluated at each row. A trace is *valid* if all constraints vanish on all rows and the lookups balance: for each bus and each value of the tuple, the counts over all tables and rows sum to 0 in $F$ (over binary fields, in $\mathbb{Z}$).

The theorems concern the protocols as written here. [Our prototype](../../code/zero-knowledge/circuit-masks-hiding/prototype/) implements U for one table, and M in the prime setting (Section 10). Appendix S6 lists what an implementation must match.

### Protocol U

The univariate protocol combines the out-of-domain sampling of DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), with the logarithmic-derivative lookups of [Haböck](https://eprint.iacr.org/2022/1530), which test balance by checking that a sum of fractions vanishes.

Here $`F=\mathbb{F}_p`$ and $D\ge 2$. The rows of a table are a subgroup $H=\langle g\rangle$ of order $N\ge 2$, and a column is a polynomial of degree below $N$. The tables of one height form a *class*, and share a code domain $`L\subset F^{*}\setminus H`$ with $gL=L$. Counts and tuple entries are polynomials in the columns at $X$ and $gX$. Constraints may also read $X$ itself, as row selectors do.

The terms of a table are split into $k$ *groups*, each on one bus. A table's main columns form one *matrix*, and its other columns form further ones. A column over $E$ is committed by its $D$ coordinates.

1. **Trace.** The first oracle holds the main columns on $L$. The challenges are $\lambda$ and $\beta$, and bus $b$ gets the offset $a_b=\lambda+(b+1)\beta^W$.
2. **Lookups.** For group $c$ and row $x$, let $\varphi_c(x)=\sum m/(a_b-\sum_j\beta^jv_j)$, summed over the group's terms with $m\ne 0$. A zero denominator there is a *pole*, and the prover stops. The running sum $\psi(g^j)$ adds up all the $\varphi_c$ over the rows before $g^j$, and $\theta$ is their total over all rows. The oracle holds the $\varphi_c$ and $\psi$. The total $\theta_i$ of each table $i$ with terms is sent in the clear, and these totals must sum to 0. The challenge is $\alpha$.
3. **Quotient.** Let $\Gamma$ combine, under powers of $\alpha$, a table's constraints, the definitions of the $\varphi_c$ with denominators cleared, and the first-row, step and last-row rules of $\psi$, which read $\psi(X)$, $\psi(gX)$, $\varphi_c(X)$ and $\theta$. The quotient $q=\Gamma/Z_H$ has degree below $dN$, for a public $d$. The oracle holds the *chunks* $q_j=q\bmod (X^N-\omega_j)$ for $`j<d`$, with distinct public $\omega_j\in F$. The challenge is $z$.
4. **Openings.** The prover sends every committed column at $z$. At $gz$ it sends the $\varphi_c$, $\psi$ and each matrix that is declared to use its next row. The verifier checks $\Gamma(z)=Z_H(z)q(z)$. The challenge is $\gamma$.
5. **Low-degree test.** For each class let $P=\sum_i\gamma^i(f(z')-f)/(z'-X)$, where $i$ runs over the opened pairs $(f,z')$, ordered by matrix, then point, then column. FRI tests all these *batched polynomials*. Its $t$ queries give each class a set $\mathcal{Q}\subset L$ of at most $t$ points, at which all oracles are opened.

A leaf is the row of one class at one point of $L$, in step 1, 2 or 3. Everything else that FRI sends is a function of the $P$ and the challenges. So we put each $P$ into the view whole, and never need to look inside FRI.

### Protocol M

The multilinear protocol proves its lookups by GKR, as [Papini and Haböck](https://eprint.iacr.org/2023/1284) do. It proves that the constraints vanish by a sumcheck (a *zerocheck*), and opens the trace with WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586). In the *prime setting* $`F=\mathbb{F}_p`$. In the *binary setting* $`F=E=\mathbb{F}_{2^{128}}`$, except that the samples of step 4 and all of step 5 are over $`\mathbb{F}_{2^{256}}`$. We write $F_0$ for the prime subfield of $F$.

A table of height $2^j$ has rows $`x\in\{0,1\}^j`$, top bit first. A column $f$ has the multilinear extension $\tilde{f}(X)=\sum_x\mathrm{eq}(X,x)f(x)$, where $\mathrm{eq}(X,x)=\prod_i(X_ix_i+(1-X_i)(1-x_i))$. Constraints read columns and, for columns declared to have one, the *next view* $f^{+}(x)=f(x+1)$, in which the last row repeats. A *null* table has no term, no witness and only the zero constraint, and will serve to hold masks. The greatest height of any other table is $2^n$.

1. **Trace.** The main columns are parts of one vector of *cells* in $F$. (In the binary setting they are $F_0$-linear views of it, such as bits, and valid cells also meet fixed $F_0$-linear relations.) Some $K$ bits of the index split this vector into *words* $Y_j$, for $`j<2^K`$. A leaf of the oracle holds the Reed–Solomon symbols of all the words at one point.
2. **Lookups.** Challenges fix offsets $a_b$ and weights $\beta_j$, which are powers $\beta^j$ in the prime setting. An *endpoint* is a term at a row. The GKR messages $\mathcal{G}$ prove that $m/(a_b-\sum_j\beta_jv_j)$ sums to 0 over all endpoints or, in the binary setting, that the denominators of the sending and the receiving endpoints have equal products. A real prover may stop at a zero denominator. We let it send a flag and go on, which only shows more.
3. **Zerocheck.** The challenges are $\alpha$, $\alpha'$ and a point $\zeta$. Let $\Gamma_c$ be $\alpha^{\prime c}$ times the sum of table $c$'s constraints under powers of $\alpha$, read on the extensions $\tilde{f}$. One sumcheck serves all tables, with challenges $r$. Number its last $n$ rounds, and the entries of $r$ and $\zeta$ for them, from 1 to $n$. A table of height $2^j$ is *active* in the last $j$ rounds and reads their variables. Round $i$ sends a public multiple of $`\sigma_i(X)=\sum_{c\text{ active}}\sum_x\mathrm{eq}(\zeta_{>i},x)\Gamma_c(r_{<i},X,x)`$, plus a *link*. The link proves the last claims of $\mathcal{G}$: it is the round polynomial of a publicly weighted sum that reads only counts and denominators. The claimed sum and any earlier rounds consist of the link alone.
4. **Openings.** The prover sends every column and next view at its suffix of $r$. It also sends $t'$ out-of-domain *samples* of the vector, which in the prime setting are its extension at $(\ldots,\xi^4,\xi^2,\xi)$ for challenges $\xi$. In the binary setting, a layer of our own checks the relations and turns claims about columns into claims about cells, by the tensors, rounds and values of [Diamond and Posen](https://eprint.iacr.org/2024/504)'s ring switching.
5. **WHIR.** Powers of $\gamma$ batch the claims. Then $K$ quadratic sumcheck rounds, with challenges $\rho$, fold the words into $Y^{\rho}=\sum_j\mathrm{eq}(\rho,j)Y_j$, and $t$ leaves are opened.

All other messages are functions of $Y^{\rho}$ or of public columns, so we put $Y^{\rho}$ into the view whole. Let $\mathcal{L}$ collect the messages of step 4, the $K$ folding rounds, the opened leaves and $Y^{\rho}$. At fixed challenges, $\mathcal{L}$ is $F_0$-linear in the cells. The view thus has three parts: the lookup messages ($\mathcal{G}$ and the link), the round polynomials $\sigma_i$, and the linear part $\mathcal{L}$. Their order does not matter to (PWI), and in the binary setting the samples in fact follow step 1. Indexed lookups are not covered.

## 4. The masks

Masks are rows, columns, constraints and terms added to a circuit, with a rule for filling their cells. We call the circuit's own constraints *real*, and its own terms *data terms*.

### Masks for U

Each table sets aside two disjoint sets of rows. The set $A$ will hide the trace. The set $`B=\{g^i:i_0\le i<i_0+|B|\}`$, with $i_0+|B|\le N$, will hide the lookup columns, and it is an interval so that we can steer the running sum on it. The *data columns* are the main columns other than $`f^{*}`$ and the $u_j$ below. Cells that no rule names are functions of $\mathbb{x}$ and $\mathbb{w}$.

- **(U1) Free rows.** Real constraints hold whatever the cells on $A\cup B$ are, because a public column, the *gate*, multiplies them. A data term has count 0 wherever it reads such a cell. Data columns are uniform on $A$.
- **(U2) Count masks.** Every group gets $D$ more terms, with the *reserved* tuples $(j,0,\ldots,0)$ for $`j<D`$, whose denominators are $a_b-j$. The count of each is the indicator of $B$ times a data column, and the table's $kD$ such columns are distinct. Their cells on $B$ are uniform, subject to a total of 0 for each $(b,j)$ over all groups, tables and rows.
- **(U3) Quotient mask.** Fix $H_0\subset H$ and an integer $\ell$. The table has a column $`f^{*}=Z_{H_0}\mu`$, with $\mu$ uniform of degree below $N-|H_0|$. For each $e=1,\ldots,d-1$ there are $D$ constraints $`Z_{H\setminus H_0}X^{eN-j\ell}f^{*}`$, at consecutive powers of $\alpha$. Each of these $D(d-1)$ constraints has its own integer $j\ge 1$, with $(j+1)\ell\le N-|H_0|$. Nothing else reads $`f^{*}`$.
- **(U4) Batch mask.** Each class has $D$ adjacent columns $`u_0,\ldots,u_{D-1}`$ that are uniform on $H$ and read by nothing. They lie in a matrix of width $w$ that is opened at both $z$ and $gz$. Put $\kappa=\gamma^w$ and $`z^{*}=z(g+\kappa)/(1+\kappa)`$.
- **(U5) Tag.** All tuples of a bus have $D$ further entries, adjacent and at the same places. In data terms these come from columns that no constraint, data count or other entry reads. Wherever the count is not 0, they hold one and the same uniform $\tau\in F^D$.

The first two rules are the spare rows and dummy lookups of Section 1. In (U3), $`Z_{H\setminus H_0}f^{*}=Z_H\mu`$ vanishes on every row, so each new constraint holds and adds a shifted copy of $\mu$ to the quotient. Each shift brings its own stretch of $\ell$ coefficients of $\mu$ to degree $eN$, which is how one column over $F$ comes to serve all the chunks.

The point $`z^{*}`$ is a blind spot of the batch mask. The $u_j$ enter $P$ once for $z$ and once for $gz$, with a combined weight proportional to $1/(z-X)+\kappa/(gz-X)$, and this vanishes at $`z^{*}`$. So we treat $`z^{*}`$ as one more opened point, and let the other masks cover it. The tag has a different job, which is to make poles rare whatever the hash (Lemma 6).

**Good for U.** The challenges are good if $\alpha$, $\beta$, $\gamma$ and all the $a_b$ are generators and if, in each class, $`z\notin H\cup L\cup\{0\}`$, $\kappa\ne-1$ and $`z^{*}\notin H\cup L\cup\{0\}\cup[z]\cup[gz]`$.

A failure costs the prover a retry. In the running example, which has one bus, [we compute](../../code/zero-knowledge/circuit-masks-hiding/bounds.py) that uniform challenges fail with probability at most $2^{-121.9}$. Nearly all of that comes from the four generator tests, at $p^{-4}$ each.

The prover derives the groups and $d$ from the masked circuit, so adding masks can change them. Key generation must therefore assert (U2) and (U3) for the final groups and $d$. It must also assert which entry of a tuple is $v_0$, and that $`\deg q<dN`$, since a constraint's *true degree* counts the powers of $X$ in (U3) as well as its columns (Appendix S6). We call these assertions the *key-generation check*. Tables without room for the masks, and other kinds of lookup, are not covered.

### Masks for M

GKR's messages are far from linear in the trace, so instead of masking them we make their inputs independent of the witness. Suppose that one row sends a secret value to another. If both append the same fresh random tag, the lookup still balances, and its denominator is uniform whatever the value was. Anyone who saw the denominators could tell which two rows match, so this method needs public wiring.

In detail, a tuple consists of public entries, a *payload* and $D$ *tag* columns. Counts and public entries read only selectors and wholly public columns. The payload is affine in the row itself, with constant coefficients, and reads no next view. An endpoint's *fingerprint* $\varepsilon$ is $\sum\beta_jv_j$ over its payload and tag. A public partition groups the endpoints into *wires*, which excludes lookups whose matching depends on $\mathbb{w}$.

- **(M1) Tags.** Tags hold the same adjacent places in all tuples of a bus, and no constraint or payload reads them. On valid traces a wire lies on one bus, holds one payload at the same places, and balances. An endpoint of count 0 may be a wire by itself. The tag cells of a wire serve it alone, and hold one uniform $\tau\in F^D$, or 0 if its payload is public.
- **(M2) Cells.** Every other cell is public, witness, *free* (the set $\mathcal{A}$) or *mask* (the set $\mathcal{M}$), and an entry of a column reads cells of one kind. A gate keeps traces valid whatever the free cells hold. A *mask column* is one that reads a mask cell. No term reads it. Constraints read it only as a public factor times the column itself (not its next view), and it is 0 on rows where such a factor is nonzero.

The tags, the free cells and the mask cells are independent. Free and mask cells are uniform subject to these zeros and to the relations of step 1, each of which is among cells of one kind.

With the lookups taken care of, the rest is linear algebra. Fix the challenges. A *move* is a change to the non-public cells that keeps the zeros, the relations and every fingerprint, so that a change of payload carries a change of tag with it. A move is *in* $\mathcal{A}+\mathcal{M}$ if it changes no witness cell, and *in* $\mathcal{M}$ if it changes only mask cells.

We want moves in $\mathcal{M}$ to explain any difference between the round polynomials of two honest runs that end in the same column values. Let $\Delta_i$ be the highest degree in one variable of the $\Gamma_c$ active in round $i$, masks included, and let $\Delta=\Delta_n\ge 2$. Those differences lie in the space $\mathcal{S}$ of tuples $`(\sigma_i)_{i\le n}`$ over $E$ with $\deg\sigma_i\le\Delta_i$ and

```math
\sigma_1(0)=\sigma_1(1)=0,\qquad(1-\zeta_i)\sigma_i(0)+\zeta_i\sigma_i(1)=\sigma_{i-1}(r_{i-1})\ \text{ for } i\ge 2,\qquad\sigma_n(r_n)=0.
```

A tuple that meets the middle condition is *chained*.

**Good for M.** The challenges are good if the tag weights are a basis of $E$ over $F$ and two conditions hold.

- **(R1)** Every move has the same effect on $\mathcal{L}$ as some move in $\mathcal{A}+\mathcal{M}$.
- **(R2)** The moves in $\mathcal{M}$ with $\mathcal{L}=0$, that is, with no effect on $\mathcal{L}$, change $(\sigma_i)$ by every element of $\mathcal{S}$.

## 5. Witness indistinguishability of the oracle proofs

### The univariate proof

How many spare rows do we need? The verifier learns about the columns at $t$ queries and on the orbits of $z$, $gz$ and $`z^{*}`$, which makes up to $t+3D$ points. The quotient at a point also depends on the next row, so we must cover the shifts of those points by $g$. One shifted orbit is already on the list, and the total is $2t+5D$.

**Theorem 5 (Protocol U).** Take a circuit with masks (U1) to (U5), and let $|A|\ge 2t+5D$, $|B|\ge 2t+5D+1$ and $\ell\ge t+3D$ in every table. Fix good challenges. For every valid trace and every $\tau$ without a pole, the view has the same distribution, which is determined by the circuit, $\mathbb{x}$ and the challenges.

*Proof.* In each class put $S=[z]\cup[gz]\cup\mathcal{Q}$, $`S'=S\cup[z^{*}]`$ and $S''=S'\cup gS'$. These sets are closed and avoid $H$ and 0, with $|S'|\le t+3D$ and $|S''|\le 2t+5D$. We apply Lemma 2 to four parts of the randomness in turn. Each makes a list $\Phi_i$ uniform, and the view is a public function of $\Phi_1,\ldots,\Phi_4$.

*(1) The count cells hide the lookup columns.* Let $\Phi_1$ list the totals $\theta_i$, the $\varphi_c$ on $S'$ for $c\ge 2$, and $\psi$ on $S''$. By (U1), the data terms' contribution to the $\varphi_c$ reads no randomness but $\tau$. The reserved terms contribute only on $B$, and by Lemma 4 their contributions are uniform in $E$, subject to a total of 0 on each bus. The list $\Phi_1$ is affine in them.

For each bus take the space of zero-sum vectors supported on the tables that use it, and let $\Theta$ be the sum of these spaces. By validity, the data part of $(\theta_i)$ lies in $\Theta$. The reserved terms reach every list with $(\theta_i)\in\Theta$, in three steps. First, the totals of the groups reach all of $\Theta$. Next, with all totals 0, each $\varphi_c$ with $c\ge 2$ takes all values on $S'$, by Lemma 3(b). Last, changing $\varphi_1$ alone, with total 0, moves $\psi$ freely on all rows of $B$ but the first and nowhere else, so Lemma 3(a) applies on $S''$. Hence $\Phi_1$ is uniform on these lists. It also determines $\varphi_1$ on $S'$, because $\psi(gX)-\psi-\sum_c\varphi_c$ is $-\theta$ times the Lagrange polynomial of the last row.

*(2) The free rows hide the trace.* Let $\Phi_2$ list the data columns on $S''$. The cells on $A$ make it uniform, by Lemma 3(a).

*(3) The quotient mask hides the chunks.* Write $q^{(e)}=\lfloor q/X^{eN}\rfloor$ and $\mu^{(j)}=\lfloor\mu/X^{j\ell}\rfloor$ for the results of dropping low coefficients. Let $\Phi_3$ list $\mu$ and $q^{(1)},\ldots,q^{(d-1)}$ on $S'$. A constraint of (U3) with indices $(e',j)$ adds $\mu X^{e'N-j\ell}$ to $q$, under a power of $\alpha$. Its contribution to $q^{(e)}$ is 0 if $`e'<e`$, is $\mu^{(j)}$ if $e'=e$, and is a monomial times $\mu$ if $e'>e$. For $(j+1)\ell\le N-|H_0|$, the polynomial $\mu^{(j)}$ is $X^{\ell}\mu^{(j+1)}$ plus a fresh uniform polynomial of degree below $\ell$. Since $\ell\ge|S'|$, these $\mu^{(j)}$ are jointly uniform on $S'$, with $\mu^{(0)}=\mu$ among them. Each $q^{(e)}$ gets $D$ of its own, weighted by a basis of $E$, so $\Phi_3$ is uniform.

The quotient itself needs no mask. By validity $q(a)=\Gamma(a)/Z_H(a)$ for $a\in S'$, and apart from public values $\Gamma(a)$ reads only $\theta$, the columns $`f^{*}`$ and $\varphi_c$ at $a$, and $\psi$ and the data columns at $a$ and $ga$. So $\Phi_1,\Phi_2,\Phi_3$ determine $q^{(0)}=q$ on $S'$, and with it each chunk $`q_j=\sum_{e<d}\omega_j^e(q^{(e)}-X^Nq^{(e+1)})`$, where $q^{(d)}=0$.

*(4) The batch mask hides the rest of the batched polynomial.* The combination $G=\sum_j\gamma^ju_j$ is a uniform polynomial over $E$ of degree below $N$. Write $G=G_0+Z_SG_1$ with $`\deg G_0<|S|`$. Then $G_0$ and $G_1$ are independent and uniform, and $G_0$ determines all openings of the $u_j$. Let $P_0$ be $P$ with $G_0$ in place of $G$. As $z$ and $gz$ are distinct roots of $Z_S$, we have $`P=P_0-\gamma^iG_1Z^{*}`$ for some $i$, where

```math
Z^{*}=Z_S\Big(\frac{1}{z-X}+\frac{\kappa}{gz-X}\Big)=\frac{(1+\kappa)(z^{*}-X)Z_S}{(z-X)(gz-X)}
```

has degree $|S|-1$. Since $`\deg P<N-1`$, the polynomial $G_1$ covers every coefficient of $`\lfloor P/Z^{*}\rfloor`$, and $`\Phi_4=(G_0,\lfloor P/Z^{*}\rfloor)`$ is uniform. The roots of $`Z^{*}`$ are simple and lie in $`S'\setminus\{z,gz\}`$, where $P_0$ can be computed from $G_0$ and the other columns on $S'$. So the four lists determine $`P\bmod Z^{*}`$, and hence $P$. All other openings are values on $S$. ∎

In the running example $|A|=137$ and $|B|=138$, which gives the 275 rows. With $d=4$ and $\ell=71$, (U3) also needs $N-|H_0|\ge 1{,}136$, so a table needs at least $2^{12}$ rows if $H_0$ is half of $H$.

The theorem sets poles aside, and they matter when the hash is arbitrary. Without a tag, a hash that fixes $\lambda$ and $\beta$ could stop the prover on some witnesses and never on others.

**Lemma 6 (tag).** Let at most $n_1$ distinct pairs of a bus and an untagged data tuple have a nonzero count in some row. Fix any $\lambda$ and $\beta$ for which $\beta$ and the $a_b$ are generators. Then the probability of a pole, over $\tau$, is at most $\eta=n_1/|E|$.

*Proof.* The tag shifts each data denominator by $`\beta^i\sum_{j<D}\beta^j\tau_j`$ for some $i$, which is uniform in $E$. The reserved denominators $a_b-j$ are not 0. ∎

### The multilinear proof

**Theorem 7 (Protocol M).** In any characteristic, under (M1) and (M2), Protocol M has (PWI) with the predicate Good for M, for witnesses whose masked traces are valid. This holds even if all fingerprints and all $\sigma_i$ are shown, and there is no exception for zero denominators.

*Proof.* Fix good challenges. We take the three parts of the view in turn.

*The lookups.* Given all other cells, $\tau\mapsto\varepsilon$ is a bijection $F^D\to E$ on each wire with a random tag. So each wire's fingerprint is either public or uniform, and the uniform ones are independent of each other and of $\mathcal{A}$ and $\mathcal{M}$. The fingerprints give all denominators, and hence $\mathcal{G}$ and the flag. They also give the link: payloads are affine, so a denominator read on the $\tilde{f}$ is a public polynomial minus the extension of its endpoints' fingerprints.

*The linear part.* Given the fingerprints, the cells are uniform on a coset of the moves in $\mathcal{A}+\mathcal{M}$, and the cells of two witnesses differ by a move. By (R1), $\mathcal{L}$ is uniform on the same coset for all witnesses.

*The rounds.* Given also $\mathcal{A}$ and $\mathcal{L}$, the mask cells are uniform on a coset of the moves in $\mathcal{M}$ with $\mathcal{L}=0$. By (M2) they enter $(\sigma_i)$ through a linear map that the challenges fix. Constraints vanish on rows, so a table adds 0 at $X=0$ and $X=1$ in its first round, and $(\sigma_i)$ is chained. The last value $\sigma_n(r_n)$ is a function of step 4. So $(\sigma_i)$ lies in a coset of $\mathcal{S}$ that $\mathcal{L}$ determines, and by (R2) it is uniform on that coset. ∎

The theorem disposes of everything nonlinear. What it leaves, (R1) and (R2), are rank conditions that do not involve the witness, but they concern maps as large as the trace. So we still need layouts in which a small test implies them, and in which that test usually passes.

The main tool for (R2) is a constraint such as $\mathrm{eq}(x,0)^eI_e=0$, where $I_e$ is a mask column and 0 is the all-zero row. It forces one cell to be 0 and leaves the others free. The exponent changes nothing on the rows, but it puts a factor $(1-X)^e$ into the column's share of each round polynomial, so different exponents reach different coefficients. The all-one row gives factors $X^e$ in the same way.

**Lemma 8 (zerocheck masks).** Take a zerocheck of $\nu$ rounds and degree $\Delta$, with all $`r_i,\zeta_i\notin\{0,1\}`$. For $`1\le e<\Delta`$, take $E$-valued columns $I_e$ and $J_e$, under the constraints $\mathrm{eq}(x,0)^eI_e=0$ and $\mathrm{eq}(x,1)^eJ_e=0$ with nonzero weights.

- (a) Let all the columns be on $\nu\ge 2$ variables, and let $\zeta_2(1-r_2)(1-r_1)^j\ne r_2(1-\zeta_2)r_1^j$ for $1\le j\le\Delta-2$. Then the valid fillings in which each column has value 0 at $r$ reach all of $\mathcal{S}$.
- (b) Let the degrees $\Delta_i$ vary by round, let $J_1$ be on all $\nu$ variables, and let each $I_e$ be active in every round with $\Delta_i>e$. Then valid fillings of the $I_e$ and $J_1$ reach every tuple that meets all conditions of $\mathcal{S}$ but the last.

Appendix S1 has the proof. In the prime setting the columns hold elements of $F$ rather than $E$, and their changes must also stay out of $\mathcal{L}$. The following layout arranges both, and it is stated in full and proved in Appendix S2.

**Lemma 9 (prime layout, in outline).** Let $D\le 8$, and let the last $K$ row bits pick the words. Let each block of $2^K$ rows, in a column that holds witness or free cells, be either wholly public or free at one fixed set of nonzero positions in the block. Add $3\Delta-2$ columns over $F$ that carry Lemma 8 at two heights, and two unread columns. With the sizes and the further conditions of Appendix S2, a few inequalities and five small rank tests imply Good for M.

The free rows are spread through the blocks because the view holds all of $Y^{\rho}$, which has one entry for each block. Lemma 4 of [the page on the two multilinear layouts](multilinear-mask-layouts.md) shows that the tests usually pass: for a 31-bit prime, $D=5$ and the parameters given in Appendix S2, uniform challenges fail them with probability at most $2^{-115}$.

The binary layout is tied to one bit-sliced machine, and its masks add claims for the verifier of the ring-switching layer to check. We quote the result, which is Lemma 5 of [the same page](multilinear-mask-layouts.md).

**Lemma 10 (binary layout).** Take the machine described there, with degree 3, one sample, no next view and no Keccak table. Its cells lie in segments of at least $2^{13}$, each word $Y_j$ is 4, 8 or 16 adjacent segments, and the first $2^8$ or $2^9$ rows are free. Then a small test implies Good for M. If at least $t+134$ rows are free and the oracle has $n_0$ leaves, uniform challenges fail the test with probability at most $134t/n_0+2^{-54}$.

## 6. What the masks add to soundness

The verifier runs on the masked circuit, so a knowledge-soundness theorem for the protocol yields a valid trace of that circuit. Theorems A and $`\mathrm{A}_{\mathrm{B}}`$ of [round-by-round knowledge soundness](../short-proofs/round-knowledge-soundness.md) provide this for the oracle proofs, and Section 3 there covers the binary layout's added claims. They need a bound on *mutual correlated agreement*, the property that, for most challenges, a combination of words agrees with a codeword on a large set only if each word does so on the same set. Such a bound [holds in the Johnson range](../short-proofs/johnson-correlated-agreement.md).

We must still show that a cheating prover cannot use the masks, say by letting a real row read a free one, or by canceling a real lookup with a reserved term. The statement that we want proved is the *original* circuit, which asks that its constraints vanish and its counts balance on a public set of *real rows* of the same tables. This takes care when adapting an existing table: a rule for its first or last row is lost unless that row is real.

**(C0)** The masked circuit meets these conditions.

- (i) On real rows the gate is 1, and the real constraints and data terms, with tags dropped, are the original ones.
- (ii) At a real row these depend only on $\mathbb{x}$ and on cells of original columns in real rows.
- (iii) Off the real rows, data terms have count 0 or cancel within a row.
- (iv) An entry outside the tag, public or forced by constraints, separates reserved tuples from data tuples with nonzero count.
- (v) Tags hold the same places in all tuples of a bus.
- (vi) Real boundary rules fire on real rows only, so that they remain part of the original circuit.

**Proposition 11 (removing the masks).** Under (C0), a valid trace of the masked circuit, restricted to the real rows and original columns, satisfies the original circuit.

*Proof.* The constraints hold by (i) and (ii). Fix a bus. By (iii) and (iv), for each value of a tagged tuple the data counts on real rows sum to 0. Now sum over the values of the tag, using (v). ∎

So soundness gains the condition (C0), to be checked at key generation, and it has the error terms of a somewhat larger circuit. Constraint degrees rise by one or more (from 3 to 5 in [our prototype of U](../../code/zero-knowledge/circuit-masks-hiding/prototype/u-cost.out), where larger groups of terms come with the masks), and the tuple width $W$ rises by $D$, or by $D+1$ with an entry for (iv). With one table, Protocol U gains $D(d-1)$ constraints (counted at their true degree), $2D+1$ main columns and two public ones. It also gains $kD$ terms per row, which put $D$ more tuples on each bus. Protocol M gains $3\Delta-2$ constraints and, over $`\mathbb{F}_p`$, a claim for each new column. Finally, balance in $F$ implies equality of multisets only under a bound on the counts, and that bound must skip the reserved terms, whose counts are random.

## 7. Hiding for every hash

So far the verifier has seen only the leaves that it opens. A real proof also carries Merkle digests, which depend on the leaves that stay closed. The usual protection is to hash each leaf with a random salt. That works for a random oracle, but not for every hash: a hash could append one cell of the leaf to its output, and be no less collision resistant (Proposition 17).

### Coset leaves

The remedy is to mask the leaf before it reaches the hash that makes the digest. The mask is $Ts$, where $s$ is the leaf's salt and $T$ is a random matrix, published with the proof. The hash is given $s$ but not $T$, and the attacker knows $T$ but not $s$, so neither can remove the mask alone. All that passes from one to the other is the digest, and we make the salt much longer than that.

In detail, let $\mathcal{U}$ and $\mathcal{V}$ be finite vector spaces over one field, with salts in $\mathcal{V}$. Let $\mathcal{D}$ be the set of digests, and put $\delta=|\mathcal{D}|/|\mathcal{V}|$. In the running example a digest has 9 field elements and a salt has 20, so $\delta=p^{-11}$, or about $2^{-341}$. Fix any function $h_0$ from leaves to $\mathcal{U}$, and any $h:\mathcal{U}\times\mathcal{V}\to\mathcal{D}$. Both may also read $\mathbb{x}$ and the leaf's position, but nothing else.

A random linear map $T:\mathcal{V}\to\mathcal{U}$ is *universal* if $Ts$ is uniform for each $s\ne 0$. A uniform Hankel matrix, which is constant along antidiagonals and so is short to send, is universal. To commit to an oracle with *coset leaves*, the prover draws a fresh public *key*, consisting of a universal $T$ and a uniform $o\in\mathcal{U}$. For each leaf it draws a uniform salt $s$ and computes

```math
y=h_0(\text{leaf})+o+Ts.
```

The pairs $(y,s)$ go into an ordinary Merkle tree, the *outer* tree, in which their digests are $h(y,s)$. An opening includes $s$, from which the verifier recomputes $y$. We call a tree of coset leaves *keyed*.

The next lemma, which is Lemma 2 of [unlinkable re-proofs](unlinkable-reproofs.md), says that such a digest is close to one that ignores the leaf. Its $a$ stands for $h_0(\text{leaf})+o$.

**Lemma 12 (coset leaf).** For a uniform salt $s$, let $`\mathsf{P}_{T,a}`$ be the distribution of $h(a+Ts,s)$, and let $\mathsf{P}$ be that of $h(a',s)$ with $a'$ uniform too. For a universal $T$ and an independent uniform $a$, the relative entropy $`\mathrm{KL}(\mathsf{P}_{T,a}\Vert\mathsf{P})`$ has mean at most $\delta$ nats.

*Proof.* Fix a digest $x$. The events $h(a+Ts,s)=x$, one for each $s$, are pairwise independent, because $(a+Ts,a+Ts')$ is uniform for $s\ne s'$. So $`\mathsf{P}_{T,a}(x)`$ has mean $\mathsf{P}(x)$ and variance at most $\mathsf{P}(x)/|\mathcal{V}|$. Dividing by $\mathsf{P}(x)$ and summing over $x$ bounds the mean chi-squared divergence by $\delta$, and chi-squared bounds KL. ∎

### The proof as sent

An *attempt* runs the protocol on fresh randomness. It uses coset leaves for the oracles of steps 1 to 3 of U, or of step 1 of M, which have $n_0$ leaves in all. The other trees need no keys, since their contents are public or are functions of the view. Each challenge is a fixed but arbitrary function of $\mathbb{x}$ and of the attempt's keys, digests, clear messages and opened salts so far.

The attempt's *record* consists of its keys and all $n_0$ digests, together with the view and the opened salts. If the challenges are not good or the prover stops at a pole, a bare $\bot$ replaces the view and the salts. After a stop, we fill the remaining oracles with zeros to complete the record. The attempt's *result* is any fixed function of the record that is $\bot$ in at least those cases. The algorithm Prove makes up to $R$ attempts, and returns the first result that is not $\bot$, or $\bot$ if there is none.

These arbitrary functions absorb the rest of a real prover: Merkle nodes, unkeyed trees, transcript hashes and a final check of its own proof. They also absorb proofs of work (*grinding*), provided that the prover takes the least nonce that works, which makes the nonce a function of the transcript.

In **Game WI**, an unbounded attacker makes $Q$ adaptive requests. Each gives an instance $\mathbb{x}$ and two witnesses whose masked traces are valid, and is answered by running Prove on the witness that a secret bit names. The attacker's advantage is the difference between its probabilities of outputting 1 under the two values of the bit.

**Theorem 13 (every hash).** Take Protocol U as in Theorem 5, with $\eta$ as in Lemma 6, or Protocol M as in Theorem 7, with $\eta=0$. The prover may replace Good by any test of the challenges that implies it. Let all its draws be independent and uniform (*true randomness*). Then for every choice of the functions above, the advantage in Game WI is at most

```math
\sqrt{2QRn_0\delta}+QR\eta,
```

even if the attacker is shown the records of all attempts.

The first term pays for replacing the digests by ones that ignore the leaves. After that the digests are just more of the verifier's randomness, and Lemma 1 applies. The second term pays for poles.

*Proof.* Drawing a salt and hashing is the same as drawing the digest from $`\mathsf{P}_{T,a}`$, with $a=h_0(\text{leaf})+o$, and then drawing $s$ among the salts that give that digest. Let an *ideal* attempt draw the digest from $\mathsf{P}$ instead, and then $s$ by the same rule (or uniformly, if no salt fits). A leaf is fixed before its key is drawn, so $(T,a)$ is as in Lemma 12. By the chain rule, real and ideal attempts differ by $\mathrm{KL}\le n_0\delta$, and whole games by at most $QRn_0\delta$. Applying Pinsker's inequality for each value of the bit costs $2\sqrt{QRn_0\delta/2}$ in all.

In an ideal attempt, let $\Omega_0$ consist of the keys, the digests and the randomness of the salt rule. It is independent of the masks. An opened leaf shows its $a$, so its salt can be computed from $\Omega_0$ and the view. Hence the challenges are functions of $\Omega_0$ and the clear messages, and the record is a function of $\Omega_0$ and of the view or $\bot$. For M, Theorem 7 and Lemma 1 finish the proof.

In U, the first challenges $(\lambda,\beta)$ depend on $\Omega_0$ alone. If $\beta$ or some $a_b$ is not a generator, the record shows $\bot$ for both witnesses. Otherwise let a *pole-free* prover draw $\tau$ after these challenges, uniformly among the values without a pole. (We may assume $`\eta<1`$.) This prover has (PWI) by Theorem 5, so its record does not depend on $\mathbb{w}$. Given $\Omega_0$, the ideal record is the pole-free one with its view and salts replaced by $\bot$ with some probability in $[0,\eta]$, by Lemma 6. So the two values of the bit differ by at most $\eta$ per attempt. ∎

If the attacker sees only the outputs of Prove and $R\ge 2$, the second term can be replaced by $R\eta\sqrt{2Q}$ (Lemma 18 in Appendix S3). The theorem does not promise completeness, since a hash could choose bad challenges every time.

### Binding

Keying should not let a prover open one position in two ways. Which trees are keyed is a fixed part of the proof's format, and the verifier must enforce it.

**Proposition 14 (binding).** (a) Two different leaves opened at one position, under one key and root, give a collision of $h_0$ or two different openings of the outer tree.

(b) Let all hashes be independent random oracles, queried classically $Q'$ times in all, and let the range of $h_0$ have size $|h_0|$. Let the transcript absorb the key and root before the next challenge. Then straight-line extraction of the leaves loses at most $Q^{\prime 2}n_0/(2|h_0|)$, beyond the loss in extracting the pairs $(y,s)$ from the outer tree. The factor $n_0$ can be dropped if $h_0$ reads the position.

*Proof.* For (a), the pair $(y,s)$ fixes $h_0(\text{leaf})=y-o-Ts$. For (b), a key and root name $n_0$ such targets, which later queries rarely hit. Appendix S4 does the count. ∎

Our prototype takes $h_0$ to be 10 field elements of a Poseidon2 sponge. For a random oracle of that size, [the loss](../../code/zero-knowledge/circuit-masks-hiding/bounds.py) in the running example reaches 1 at $Q'=2^{145.6}$. The outer tree loses at least the birthday term of its 9-element digests, which reaches 1 sooner, near $2^{140}$. For 256-bit random oracles and an $h_0$ that reads the position, as in the binary instance of Section 10, both terms reach 1 at $2^{128.5}$.

Part (b) treats the hashes as independent, so it does not cover hashes that are all derived from one ideal permutation or function, as our prototype's are from Poseidon2. It covers one layer of proof and classical attackers. Quantum binding needs an argument of its own: [Unruh](https://eprint.iacr.org/2015/361) shows, relative to an oracle, that collision resistance alone does not give it (Theorem 21).

### Seeded randomness

True randomness is bulky, so a practical prover expands a seed. The danger is then reuse. The masks are sized for one set of openings, and the same masks under two challenge vectors open more than they cover. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study such resetting attacks, and prevent them by deriving the randomness from the statement and witness with a PRF. We do likewise, with three *strings*, of which only one should need to be secret: a key kept by the host (the computer that proves), a value from the caller, and bytes from the system's generator.

Let $\mathrm{in}$ be everything that an attempt reads: code, parameters, circuit, $\mathbb{x}$ and $\mathbb{w}$. For hashes $h_1$ and $h_2$, attempt $i$ has the seed $h_1(\text{three strings},h_2(\mathrm{in}),i)$, which a PRG maps onto the space of its draws. We need one assumption on the code.

**(Det)** An attempt is a function of $\mathrm{in}$ and its seed.

To model sources that fail or repeat, we give Game WI a supply of *hidden* strings, which are uniform and are read by $h_1$ alone. For each value of the bit, a request names one hidden string and supplies the other two itself. A name may be used again, always in the same position among the three.

**Proposition 15 (seeds).** Assume (Det), and let two requests agree in their name, supplied strings and $\mathrm{in}$ for one value of the bit exactly when they do for the other. Then the bound of Theorem 13 grows by $2(\mathsf{prf}+\mathsf{col}+\mathsf{prg})$. Here $\mathsf{prf}$ is the multi-key advantage against $h_1$ as a PRF keyed by any one of the strings, $\mathsf{col}$ is the probability of a collision of $h_2$, and $\mathsf{prg}$ is the advantage against the PRG on $QR$ seeds, all for distinguishers that run the game.

*Proof.* For each value of the bit, replace $h_1$ by a random function of the name and the other arguments, then $h_2(\mathrm{in})$ by $\mathrm{in}$, and then the PRG's outputs by uniform ones. A new request now has true randomness. A repeated request repeats its answer by (Det), and the pattern of repeats is the same for both values of the bit. ∎

The condition on repeats is needed because equal inputs on stuck sources give equal proofs. An attacker who knows all three strings can simply recompute the proof for each witness.

The guarantee is computational, and the length of the seed limits it. The keys of the trees are public output of the PRG, so one guess at a seed is tested against all proofs. With our prototype's 256-bit seeds and $Q=2^{40}$, a search by $2^{128}$ classical queries, or by $2^{64}$ quantum ones with quantum access to a table of the keys, finds a seed with probability about $2^{-88}$ (Appendix C of [unlinkable re-proofs](unlinkable-reproofs.md)). That is far above the $2^{-114.4}$ of Section 10. The same search applies to hidden strings of 256 bits, as in Appendix S7, so reaching that figure takes longer strings as well as longer seeds.

The unusual demand is on $h_1$, which must be a PRF whichever string is its key (compare the split-key PRFs of [Giacon, Heuer and Poettering](https://eprint.iacr.org/2018/024)). For an unkeyed hash such as BLAKE3 this is an assumption of its own. A random oracle has the property, but that argument lapses where a circuit computes the same hash. So Appendix S7 builds a replacement for $h_1$ from an ordinary PRF and collision resistance. Our prototype uses that, with keyed BLAKE3 as the PRF and as the PRG.

## 8. Rerandomizing by a recursive step

A proof that is *released*, or handed to strangers, should be [unlinkable to the proofs from which it was made](../../goals.md#r18). With curves, Tachyon does this by folding in random masks linearly. Here the holder runs one more recursive step, with masks. The old proofs are the witness of the new one, so WI says that any two valid ways of reaching the same instance look alike.

Each proof comes with its instance $\mathbb{x}$, one part of which, *id*, names a circuit in a fixed list. A circuit has rows for the application, and *slots*, each of which runs the whole verifier on a child proof. The algorithm *Check* fills a slot from a child, and tests the slot's rows and lookups. An input to a step, made of children and application data, is *valid* for $\mathbb{x}$ if the children pass Check and the application's rows hold. We make three assumptions on the masked circuit.

- **(C1)** Its tables, heights, widths and public columns depend on id alone.
- **(C2)** On a valid input, the trace is valid for all values of the prover's randomness.
- **(C3)** Its masks and their sizes are those of Sections 4 and 5, for the groups, true degrees, next views and ordering that the prover actually uses.

A release may take several steps. An *operation* runs some *inner* steps, masked or plain, and then one masked step by Prove, whose output alone is shown. An inner step *fails* if it returns $\bot$ or a proof that fails Check.

**Theorem 16 (rerandomizing).** Assume (C1) to (C3) and the setting of Theorem 13, with $n_0$ and $\eta$ the largest among the masked circuits of the list. Let the attacker submit $Q$ pairs of operations, each pair for one $\mathbb{x}$, on children made in any way. Let every step's input be valid unless an earlier step fails. Then the advantage is at most the bound of Theorem 13 plus $\pi_0+\pi_1$, where $\pi_j$ is the probability that some inner step fails when the secret bit is $j$.

*Proof.* After a failure, give the last step a fixed valid input for $\mathbb{x}$. (If there is none, both operations fail.) This change costs $\pi_0+\pi_1$. An attacker in Game WI can now run the inner steps of both operations itself, and submit the two last traces. By (C1) and (C2) they are valid for one masked circuit at $\mathbb{x}$, and by (C3) Theorem 13 applies. ∎

Since the proof is just Theorem 13 on the last step, it uses neither soundness nor a bound on the depth of recursion. The children may even be forged, as long as they pass Check. Whoever receives a proof must therefore run Check or an equivalent test. Otherwise a proof that verifies outside the circuit but fails in a slot would mark its holder.

The $\pi_j$ are 0 if there are no inner steps. Otherwise they have no bound that holds for every hash, because they are a matter of completeness. A masked circuit that only wraps one plain child thus puts every release under these terms. With seeds, we expect the replacements of Proposition 15 to come first and add their terms, if each masked step has a fresh hidden string. That is a sketch, and it does not cover strings that repeat across steps.

The theorem compares inputs that are both valid, for an id that is public. Extending it to whole histories of merges and releases is open, and needs at least two more conditions.

- **(C4)** Validity does not depend on fields that a child's maker chose, beyond a public test on receipt.
- **(C5)** The id is a function of what a release shows anyway.

All five are assumptions on the circuits of an application. A key-generation check can test (C3), and the part of (C2) that concerns the masks, as the prototype's does for its test circuit (Appendix S5). The rest of (C2) asks that the slots and the application's rows accept every valid input, which depends on those circuits.

## 9. Limits

**Salts alone are not enough.** The coset leaf is a change to the prover, and one might hope to keep ordinary salted leaves instead. But Theorem 13 is false for those. Call a node of a Merkle tree a *side node* if it is on no opened path but its sibling is, so that the proof shows its digest.

**Proposition 17 (salted leaves; folklore).** If collision-resistant leaf and node hashes exist, then so do ones for which masked U with digests of (leaf, salt) need not be WI, whatever the length of the salts. Two traces that differ in $e\ge 1$ cells of one witness column, outside $A\cup B$, are told apart by every proof that shows $|A|+|B|+e$ side nodes of that column's tree.

The hashes are made so that each digest carries one cell upward, and each side node then acts as one more opening (Appendix S4). In the running example a proof shows [about 630](../../code/zero-knowledge/circuit-masks-hiding/bounds.out) side nodes of the trace's tree, against 275 rows in $A\cup B$. Such hashes are contrived, and the proposition says nothing about any hash in use. It shows that salts alone need an assumption beyond collision resistance.

**True randomness is costly.** In the running example an attempt [draws 63 MB](../../code/zero-knowledge/circuit-masks-hiding/prototype/u-cost.out), nearly all of it for salts. The prime instance of M in Section 10 [draws 23 MB](../../code/zero-knowledge/circuit-masks-hiding/prototype/m-cost.out), of which 21 MB are salts, and the salts of the binary instance take 101 MB. At the speed of the hardware source in Section 7 of [unlinkable re-proofs](unlinkable-reproofs.md), drawing 63 MB would add about 8 s to the 3.0 s that a seeded proof takes (Section 10).

If only outputs are shown, the tree generator of that page (Theorem 6) can supply the salts. It asks that challenges read each keyed tree only through its root until the queries are fixed, and that later challenges and the result read it only through the opened salts and the side nodes. In the running example, where its labels have 29 elements (the length of a salt plus that of a digest), [the generator draws](../../code/zero-knowledge/circuit-masks-hiding/bounds.py) 167 kB for each tree, so that an attempt draws about 1 MB in all. The three trees add at most $2^{-158.3}\sqrt{Q}$ to the advantage, which leaves the bounds $2^{-134.9}$ and $2^{-114.4}$ of Section 10 as they are.

**WI is not zero knowledge.** The distribution that all witnesses share may reveal any function of $\mathbb{x}$, even one that is hard to compute. So a secret that $\mathbb{x}$ determines is not protected, and making $\mathbb{x}$ itself hiding is a separate task. For another prover, Theorem 12 of [the page on what one recursive step hides](proof-cycle-node-hiding.md) gets zero knowledge from WI by a *simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): the circuit also accepts a hash preimage of a public constant. Nobody generates such a preimage, and whoever found one could forge proofs.

**Some things stay visible.** A proof shows its shape, its id and its public columns, and a later plain proof can identify a released proof that is its child. Timing and faults are outside our model.

## 10. Bounds and costs

### The bounds

[We compute](../../code/zero-knowledge/circuit-masks-hiding/bounds.py) the terms of Theorem 13 for three instances, all with true randomness. The running example has three oracles at rate 1/16, so $n_0=3\cdot 2^{18}$. Its 13 data terms per row allow $n_1=2^{18}$, and we take $R=4$. The prime instance of M has the same $\delta$ and $R$, with $n_0=2^{18}$. The binary instance has $\delta=2^{-512}$, $n_0=2^{20}$ and $R=16$.

| Instance | Term | One proof | $2^{40}$ proofs |
|---|---|--:|--:|
| U | digests | $2^{-159.1}$ | $2^{-139.1}$ |
| U | poles, all attempts shown | $2^{-134.9}$ | $2^{-94.9}$ |
| U | poles, outputs only | $2^{-134.9}$ | $2^{-114.4}$ |
| M, prime | digests | $2^{-159.9}$ | $2^{-139.9}$ |
| M, binary | digests | $2^{-243.5}$ | $2^{-223.5}$ |

The third line takes the better of Theorem 13 and Lemma 18. For U the poles dominate, so longer salts would not help, though a larger challenge field would. The binary instance makes more attempts because its test fails more often. At 56 queries and uniform challenges, all 16 fail with probability at most about $2^{-114}$, by Lemma 10.

### The prototype

[Our prototype](../../code/zero-knowledge/circuit-masks-hiding/prototype/) implements U for one table and M in the prime layout, with the running example's $p$ and $D$, coset leaves, Poseidon2 for trees and transcript, and the seeds of Appendix S7. At its parameters, [we compute](../../code/zero-knowledge/circuit-masks-hiding/prototype/params.out) an error of at most $2^{-128}$ for each round after grinding, from Theorem A of [round-by-round knowledge soundness](../short-proofs/round-knowledge-soundness.md) with the Johnson-range bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). That theorem is about the oracle proofs as written, with uniform challenges. That the code runs them is tested.

The test circuit does the two kinds of work that fill a recursive verifier. Each row takes one step up a Merkle path by a Poseidon2 permutation, and runs two multiplication gates over $E$. Values pass between rows through a memory, by 13 data terms a row on one bus. In U one of the reads has a secret address, and in M all the wiring is public. The statement is that the prover knows paths of 16 steps to a public root. The first and third lines below are the running example and the prime instance of M, filled with as many paths as the masked table holds. In the other two lines the plain table is full, so the masked one has twice the height.

| Proof | Paths | Plain | Masked | Size ratio | Time ratio |
|---|--:|--:|--:|--:|--:|
| [U](../../code/zero-knowledge/circuit-masks-hiding/prototype/u-cost.out), $2^{14}$ rows, rate 1/16, $t=56$ | 1,006 | 241 kB, 2.3 s | 257 kB, 3.0 s | 1.07 | 1.3 |
| U, $2^{14}$ rows plain and $2^{15}$ masked | 1,024 | 242 kB, 2.3 s | 271 kB, 6.1 s | 1.12 | 2.7 |
| [M](../../code/zero-knowledge/circuit-masks-hiding/prototype/m-cost.out), $2^{13}$ rows, rate 1/8, $t=80$ | 472 | 229 kB, 1.2 s | 237 kB, 1.5 s | 1.04 | 1.3 |
| M, $2^{13}$ rows plain and $2^{14}$ masked | 512 | 229 kB, 1.2 s | 254 kB, 3.1 s | 1.11 | 2.7 |

The times are for one core of a Xeon 8488C, and leave out computing the witness. The ratios are taken before rounding. They also leave out grinding, which is the same on both sides and adds 0.4 to 0.6 s in U and less than 0.1 s in M. A masked proof takes 4 to 6 ms to verify, at most a quarter longer than a plain one.

In U the masks come with $d=4$ in place of 2, but most of the growth in size is the 13.4 kB of opened salts. The ratios are those of one wide table. With several tables, each would need its own spare rows and a height of at least $2^{12}$.

In M the 13 terms bring 65 tag columns, and the cells in use grow from 2.3 to 3.0 million. Both counts fit in a vector of $2^{22}$ cells, so in the third line the oracle keeps its size.

An application pays more than these ratios suggest if it adds a wrapping step or a plain inner step. That costs one more proof, and brings in the $\pi_j$ of Theorem 16. [The recursive design over a prime field](../systems/recursive-design-exchanged-parts.md#the-recursion-over-a-prime-field) is such an application: it would add masks and coset leaves to the steps whose proofs wallets release while keeping its inner proofs plain. If a released proof names its last circuit, it tells a fresh payment from the result of a merge, cut or lift, and (C5) is not met.

## 11. Prior work

**Masks in the witness.** Closest to our approach are [Bootle, Chiesa and Liu](https://eprint.iacr.org/2020/1527), who append a random solution of a small gadget to the witness, alongside mask oracles (Section 2.4 and Claim 4.3). Their hiding holds for any fixed verifier randomness, which is (PWI) in kind. Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), runs each test on one more random row, which is free, sums to zero or encodes zero (Section 4.6). [Ràfols and Zapico](https://eprint.iacr.org/2021/590) add random wires under a constraint on their sum (Theorem 6), and [Ishai, Weiss and Yang](https://eprint.iacr.org/2015/1055) make a suitable PCP witness indistinguishable by changing the circuit (Proposition 4.4). [Pearson et al.](https://eprint.iacr.org/2022/086) put random cells on gated rows, and Plonky2 has blinding gates, which [Rometsch, Lehwalder, Faust and Schulte](https://eprint.iacr.org/2026/1855) combine with recursion.

**Univariate proofs.** [Haböck and Kindi](https://eprint.iacr.org/2024/1037) add zero knowledge to DEEP-FRI. They also mask the chunks of a split quotient, among them the chunks on cosets that Protocol U uses (their Lagrange decomposition), and (U3) does that job from inside the circuit. [Atapoor, Delpech de Saint Guilhem and Kindi](https://eprint.iacr.org/2024/1553) work out the masks for one table. Aurora, by [Ben-Sasson et al.](https://eprint.iacr.org/2018/828), adds a random codeword before its low-degree test (Protocol 8.6), and [Haböck](https://eprint.iacr.org/2022/1216) describes this for FRI. Our batch mask moves that codeword into the circuit. [Sefranek](https://eprint.iacr.org/2024/848) analyzes a masked split quotient, with a term for zero denominators, and [Zhang, Sun and Gu](https://eprint.iacr.org/2024/618) mask lookup polynomials.

**Multilinear proofs.** Libra, by [Xie et al.](https://eprint.iacr.org/2019/317), masks a sumcheck with a change to the verifier, as do [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391). [Li, Wang and Zhang](https://eprint.iacr.org/2026/2010) store such masks in the witness's padding. VEIL, by [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683), combines padding, a random column and a second proof around the rounds. [Diamond](https://eprint.iacr.org/2025/1015) gives a zero-knowledge polynomial commitment over binary fields.

**From oracles to proofs.** [Hofheinz](https://eprint.iacr.org/2008/168) shows that a proof which commits and then opens on request is WI under statistically hiding commitments, if the opened values are uniform and independent (Theorems 4.11 and 6.7). Ligero uses such commitments as leaves. [Yung and Zhao](https://doi.org/10.1007/978-3-540-72540-4_8) showed that three-move WI survives Fiat–Shamir; see Theorem 5 of [Ciampi, Persiano, Siniscalchi and Visconti](https://eprint.iacr.org/2015/770). The coset leaf is a variant of [Halevi and Micali](https://doi.org/10.1007/3-540-68697-5_16)'s commitment (Definition 19 in [Unruh](https://eprint.iacr.org/2015/361)), with one key for a whole tree. Lemma 12 is close to [Dodis and Smith](https://doi.org/10.1145/1060590.1060688)'s crooked leftover hash lemma, which [Boldyreva, Fehr and O'Neill](https://eprint.iacr.org/2008/352) generalize (Lemma 7.1). Theorem 3 and Corollary C.2 of [unlinkable re-proofs](unlinkable-reproofs.md) make the step from (PWI) to the sent proof in general.

For salted leaves with a programmable random oracle, see Lemma 7.5 of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). That a zero-knowledge last step hides a whole recursion is shown by [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) (Section 5.5) and by [Chakraborty et al.](https://eprint.iacr.org/2025/311) (Theorem 11).

## Appendix S1. Proof of Lemma 8

A mask column affects the rounds only through a few of its values, one for each round. Put $`I_{e,i}=\tilde{I}_e(r_{\le i},0)`$ and $`J_{e,i}=\tilde{J}_e(r_{\le i},1)`$, where the points are padded with zeros and with ones. We prove Lemma 8 for any space of valid fillings on which all these values, for $1\le i\le\nu$, can be chosen freely. Appendix S2 needs this stronger form.

*Proof.* The constraints give $`I_{e,0}=J_{e,0}=0`$. The value $`I_{e,i}`$ is the first to read the row whose only 1 is bit $i$, and it does so with nonzero weight. The same holds for $J_e$, with 0 and 1 exchanged. So the space of all valid fillings makes the values free.

In round $i$, only the summand $x=0$ counts for $I_e$. It adds a unit times $(1-X)^e$ times the line through $`(0,I_{e,i-1})`$ and $`(r_i,I_{e,i})`$. Likewise $J_e$ adds a unit times $X^e$ times the line through $`(1,J_{e,i-1})`$ and $`(r_i,J_{e,i})`$. So each value touches at most two consecutive rounds, and the sum is always chained. Fix a target tuple, which we match round by round.

*(b)* Only $`J_{1,i-1}`$ reaches $\sigma_i(1)$. Choose these values first, and then go forward. Once round $i-1$ is matched, chaining matches $\sigma_i(0)$. Changing $`I_{e,i}`$ leaves earlier rounds alone and adds a multiple of $X(1-X)^e$. For $`e<\Delta_i`$, these span the polynomials of degree at most $\Delta_i$ that vanish at 0 and 1.

*(a)* Put $`I_{e,\nu}=J_{e,\nu}=0`$ and go backward. The value $\sigma_i(r_i)$ is already matched, because it is 0 for $i=\nu$ and is given by chaining otherwise. Changing the $`I_{e,i-1}`$ and $`J_{e,i-1}`$ leaves later rounds alone, and adds $X-r_i$ times any combination of the $(1-X)^e$ and $X^e$. These span all polynomials of degree below $\Delta$, so we can match rounds $\nu,\ldots,3$.

The first two rounds must share the $2\Delta-2$ values $`I_{e,1}`$ and $`J_{e,1}`$. What remains of the target lies in the space $\mathcal{S}$ for two rounds, and the values map linearly into that space. Its dimension is $2(\Delta+1)-4$, the same number, so it suffices to show that the map is injective. Take the values, times units, as the coefficients at power $e-1$ of polynomials $\chi$ and $\chi'$, so that $\sigma_1=X(1-X)(\chi(1-X)+\chi'(X))$. Then

```math
\sigma_2=r_1(1-r_1)(r_2-X)\Big(\frac{(1-X)\chi((1-r_1)(1-X))}{r_2(1-\zeta_2)}-\frac{X\chi'(r_1X)}{\zeta_2(1-r_2)}\Big).
```

Suppose that $\sigma_1=\sigma_2=0$, so that $\chi'(r_1X)=-\chi(1-r_1X)$, and that $\chi\ne 0$ has degree $j\le\Delta-2$. Setting $X=0$ in the bracket gives $\chi(1-r_1)=0$, so $j\ge 1$. The bracket's coefficient of $X^{j+1}$ then gives $\zeta_2(1-r_2)(1-r_1)^j=r_2(1-\zeta_2)r_1^j$, which the lemma excludes. ∎

## Appendix S2. The prime layout

The layout divides the work. Free rows hide the data in the folded word and in the column values. Two unread columns, $O_1$ and $O_2$, absorb the rest of $\mathcal{L}$. Tall masks cover the first $n-K$ rounds of the zerocheck, and short masks cover the others.

Columns fill aligned intervals of the vector of cells, and the index $j$ of a word is the last $K$ row bits, which we call the *residue*. A *block* is $2^K$ rows that share the other bits. So $Y_j$ has one entry for each block, and these entries are the coefficients of the polynomial that its codeword evaluates, at nonzero points. Fix a set of residues $\Lambda\subseteq[1,2^K)$.

- A *data* column holds witness or free cells. Each of its blocks is either wholly public or free at all residues in $\Lambda$, and its first 8 blocks are of the second kind. If it has a next view, its last block is public.
- The *tall masks* $`I'_e`$ and $J'$ carry the constraints of $I_e$ and $J_1$ in Lemma 8, with $x$ the block index. The column $J'$ has height $2^n$, where $n\ge K+5$. Each $`I'_e`$ is as high as any table of degree above $e$, the short masks included.
- The *short masks* $I_e$ and $J_e$ have height $2^{K+4}$, with $x$ the last $K+1$ row bits.
- No nonzero constraint reads the masks $O_1$ and $O_2$. The first is a null table of $n'\ge t$ blocks. The second has height $2^n$, a next view, and a last block of zeros.
- Only data columns and $O_2$ have next views.

Let $\bar{r}$ and $\bar{\zeta}$ be the last $K$ entries of $r$ and $\zeta$. A column is opened at $(\hat{r},\bar{r})$, where we number $`\hat{r}=(\ldots,\hat{r}_2,\hat{r}_1)`$ from the end. A point acts on a vector as a linear map, with weights given by $\mathrm{eq}$, and a sample acts on $Y_j$ by its point without the last $K$ entries. Inside a point, 0 and 1 stand for runs of zeros and ones.

Let $\mathcal{K}\subset F^{2^K}$ be the kernel of $\rho$, that is, the changes to a block that the folded word cannot see. Let $`\mathcal{K}_{\Lambda}`$ be its part supported on $\Lambda$, and put $`\mathcal{K}_E=\mathcal{K}\otimes E`$. The prover tests the following.

- **(T0)** The challenge $\beta$ is a generator, and $\alpha,\alpha',\gamma\ne 0$. For $1\le i\le n$ we have $`r_i,\zeta_i\notin\{0,1\}`$. The inequalities of Lemma 8(a) hold for the last $K+1$ rounds, and $`(1-\hat{r}_2)\hat{r}_1^2\ne\hat{r}_2(1-\hat{r}_1)^2`$. The coordinates of the samples that select $O_1$ avoid 0 and 1.
- **(T1)** For $i=1,2,3$, the point $`(\hat{r}_{i+2},\hat{r}_{i+1},\hat{r}_i)`$ maps $F^8$ onto $E$.
- **(T2)** The point $\rho$ maps $F^{\Lambda}$ onto $E$, and the weights $\mathrm{eq}(\bar{r},j)$ and $\mathrm{eq}(\bar{r},j-1)$ are independent on $`\mathcal{K}_{\Lambda}\otimes E`$.
- **(T3)** The points $(\rho,\bar{\zeta},\bar{r})$ together map $F^{2^K}$ onto $E^3$.
- **(T4)** The points $`(\bar{r}_{\le i},0)`$ for $0\le i\le K$ are independent on $`\mathcal{K}_E`$, and so are the points $`(\bar{r}_{\le i},1)`$.
- **(T5)** On the blocks of $O_1$, the point $\hat{r}$ and the samples map the kernel of the queries onto $E^{1+t'}$.

**Lemma 9 (prime layout).** Take Protocol M over $`\mathbb{F}_p`$, with (M1) and (M2), in this layout. Then (T0) to (T5) imply Good for M.

*Proof.* Tags hold adjacent places and $\beta$ is a generator, so the tag weights are a basis.

*What the linear part sees.* We first replace WHIR's $K$ folding rounds by three vectors. Let $\Xi_j$ be the sum, over the columns with their powers of $\gamma$, of the value at $\hat{r}$ of the column's part of $Y_j$. Define $`\Xi'_j`$ in the same way with the powers of the next views, and $`\Xi''_j`$ like $`\Xi'_j`$ but with weight $\mathrm{eq}(\hat{r},i-1)$ at block $i\ge 1$.

The folding rounds combine inner products of some $Y_j$ with the batched weights at some residue. All columns share $\bar{r}$, and a next view weighs row $x$ by $\mathrm{eq}(r,x-1)$, apart from a term on the public last block. So each such product combines $\Xi_j$, $`\Xi'_j`$, $`\Xi''_j`$ and the samples on $Y_j$. Hence a move has $\mathcal{L}=0$ if it gives 0 for $Y^{\rho}$, for all values at $r$, and for the vectors, indexed by $j$, of $\Xi$, $\Xi'$, $\Xi''$, each sample and each query.

If all its blocks lie in $\mathcal{K}$, then $Y^{\rho}=0$ and these vectors lie in $`\mathcal{K}_E`$, or in $\mathcal{K}$ for the queries. Three sums tie the vectors to the values at $r$. Applying $\bar{r}$ to $\Xi$ and to $\Xi'$ gives two weighted sums of column values, and $`\sum_{j\ge 1}\mathrm{eq}(\bar{r},j-1)\Xi'_j+\mathrm{eq}(\bar{r},2^K-1)\Xi''_0`$ is the weighted sum of the next views' values.

*(R1).* Given a move, we subtract moves in $\mathcal{A}+\mathcal{M}$ until $\mathcal{L}=0$.

- (i) Clear its mask cells.
- (ii) In each data column, use the free cells to put every block in $\mathcal{K}$, by (T2). On the first 8 blocks, $\hat{r}$ maps $`\mathcal{K}_{\Lambda}\otimes F^8`$ onto $`\mathcal{K}_{\Lambda}\otimes E`$, by (T1). Since $0\notin\Lambda$, (T2) then lets us clear the column's value and next value. Fingerprints do not change, so in every row a tag column moves by one fixed $F$-combination of its table's data columns, and it is cleared with them.
- (iii) Among the first 32 blocks of $O_2$, those whose indices end in the bits 01 and in 10 give two free vectors of $`\mathcal{K}_E`$, by (T1). Up to one unit, they enter $\Xi'$ with weights $`(1-\hat{r}_2)\hat{r}_1`$ and $`\hat{r}_2(1-\hat{r}_1)`$, and they enter $\Xi''$ with weights $`(1-\hat{r}_2)(1-\hat{r}_1)`$ and $`(1-\hat{r}_2)\hat{r}_1`$. The determinant is nonzero by (T0), so they clear both vectors. By the last two sums, the values of $O_2$ are then 0 as well.
- (iv) The blocks of $O_1$ are an interval and the code's points are not 0, so distinct queries take any values on them, by a Vandermonde argument. With (T5), $F^{n'}$ maps onto all values of the queries, the samples and $\hat{r}$ together. So cells in $\mathcal{K}\otimes F^{n'}$ clear $\Xi$ and the vectors of the queries and samples. By the first sum, the value of $O_1$ is then 0.

*(R2).* In rounds $i\le n-K$, a tall mask acts as the $E$-valued column of its blocks' values at $\bar{\zeta}$. By (T3), these are free while each block has value 0 at $\rho$ and $\bar{r}$. So Lemma 8(b) matches those rounds with all values at $r$ equal to 0, and what remains of the target lies in $\mathcal{S}$ and starts with $n-K$ zeros.

The short masks add 0 in their first three rounds, which read the public factor at rows only. After that they act as $E$-valued columns on $K+1$ variables, whose two halves are free in $`\mathcal{K}_E`$ by (T1). Fill only the half without the cell that must be 0. By (T4) the values $`I_{e,i}`$ and $`J_{e,i}`$ of Appendix S1 are free, so Lemma 8(a) with $\nu=K+1$ reaches the remainder. These columns have no next views, so $\Xi'$ and $\Xi''$ stay 0. Step (iv) clears the rest of $\mathcal{L}$, and enters no $\sigma_i$. ∎

**How often the tests pass.** A failed test costs only a retry. Take a 31-bit $p$, $n'>8(t+t'D)$ and $\Lambda=[8,16)$, with at most 4 samples, degree at most 100 and at most $2^{30}$ rows in a table. For $D=5$ and $K\ge 7$, uniform challenges fail with probability at most $2^{-115}$, by Lemma 4 of [the page on the two multilinear layouts](multilinear-mask-layouts.md), where these tests are Test W. For our $p$ and $K=7$, the same lemma gives $2^{-21}$ for $D=4$, and for $D=8$ with $\Lambda=[16,32)$.

The layout is sufficient, but not minimal. Test (T1) needs $D\le 8$, and words picked by other bits are not covered. The choice of $\Lambda$ takes some care: odd residues alone fail (T2), because on them the two weights have the constant ratio $(1-r_n)/r_n$.

## Appendix S3. When only outputs are shown

A pole costs the prover one attempt, and an attacker who is shown only outputs sees no failure unless all $R$ attempts fail. Otherwise poles only tilt the probability of each proof by a factor close to 1, and the advantage from such tilts grows with $\sqrt{Q}$ rather than $Q$.

**Lemma 18 (outputs only).** In Theorem 13 for U, let $R\ge 2$ and show only the outputs of Prove. Then the advantage is at most $\sqrt{2QRn_0\delta}+R\eta\sqrt{2Q}$.

*Proof.* We may assume $\eta\le\frac{1}{2}$. The first term is as in Theorem 13, and it remains to compare ideal attempts with pole-free ones, whose distribution does not depend on $\mathbb{w}$. Fix a request. Its attempts are independent and identically distributed, since no function reads the attempt's number. Let a pole-free attempt give $\bot$ with probability $x$, which we may take below 1, and an ideal one with probability $x'$.

Given $\Omega_0$, the ideal record is the pole-free one, turned to $\bot$ with a probability in $[0,\eta]$. So the probability of a given proof in one attempt shrinks by a factor in $[1-\eta,1]$, and we have $x\le x'$ and $1-x'\ge(1-\eta)(1-x)$. Retries multiply that probability by $1+x+\ldots+x^{R-1}=(1-x^R)/(1-x)$, which grows by a factor in $[1,1/(1-\eta)]$ when $x'$ replaces $x$. Since $(1+\eta)^2(1-\eta)\ge 1$, the square root of each proof's probability changes by a fraction at most $\eta$. For the output $\bot$, the square root changes by $x^{\prime R/2}-x^{R/2}\le\frac{R}{2}(x'-x)\le R\eta/2$.

So the squared differences of the square roots sum to at most $\eta^2+R^2\eta^2/4\le R^2\eta^2/2$. One minus half this sum is the Hellinger affinity of the two distributions, and lower bounds on affinities multiply over adaptive requests. Hence the sum is at most $QR^2\eta^2/2$ for the whole game. By Cauchy–Schwarz, the statistical distance is at most its square root, and we pay this once for each value of the bit. ∎

## Appendix S4. Proofs of Propositions 14(b) and 17

*Proof of Proposition 14(b).* A query that completes a key and root names at most $n_0$ targets $y-o-Ts$, one for each position. The extractor looks for their preimages among earlier queries. This fails only if a later query to $h_0$ hits a target, or two such queries collide. With $Q_1$ completing queries and $Q_2\le Q'-Q_1$ queries to $h_0$, that has probability at most $(Q_1Q_2n_0+Q_2^2/2)/|h_0|$. If $h_0$ reads the position, a query can hit only one target of each completing query. ∎

*Proof of Proposition 17.* Extend each leaf digest by the leaf's cell in the given column. Hash two extended digests with the given node hash, and append the cell that the left one carries. A collision of the new hashes is still a collision of the given ones.

Side nodes have disjoint subtrees, so they show the column at as many distinct points of $L$. Two columns that fit the two traces differ by $`Z_{H'}f`$, where $H'$ is the set of rows on which they must agree, and $f\ne 0$ has degree below $|A|+|B|+e$. This cannot vanish at all those points. So only one of the traces fits the values shown, and linear algebra tells which. ∎

## Appendix S5. Tests

We can test the proofs without statistics, by a *coupling*. At fixed challenges, we run the prover on one witness. We then solve, in the order of the proof, for the randomness that should give a second witness the same view, and compare the two. Three scripts run this test, or compute the ranks behind it, on small models.

- [A model of U](../../code/zero-knowledge/circuit-masks-hiding/univariate_coupling.py), with $p=769$ and $D=2$, gives equal views at exactly the sizes of Theorem 5. The coupling fails with one row fewer in $A$ or in $B$, or without $`z^{*}`$.
- [A model of the zerocheck masks](../../code/zero-knowledge/circuit-masks-hiding/sumcheck_masks.py) confirms both parts of Lemma 8 on random challenges.
- [A model of the prime layout](../../code/zero-knowledge/circuit-masks-hiding/multilinear_ranks.py), with $D=2$ and $K=3$, meets (R1) and (R2) for two sets $\Lambda$, and fails (R1) for the odd residues. Dropping $`I'_2`$ breaks (R2), while dropping $O_1$ or $I_2$ has no effect in this model.

The prototype runs the same test at full size. Since the test supplies the challenges and the randomness, it concerns the masks rather than the whole prover of Section 7.

- [For U](../../code/zero-knowledge/circuit-masks-hiding/prototype/u-couple.out), in the running example, two traces that differ in 4.2 million cells give proofs that agree in everything but the nodes of the three keyed trees. The coupling fails with one row fewer in $A$ or in $B$, without $`z^{*}`$, and without any one of (U2), (U3) and (U4).
- [For M](../../code/zero-knowledge/circuit-masks-hiding/prototype/m-couple.out), in the prime instance, two traces that differ in 2.5 million cells give proofs that agree outside the keyed tree. The coupling still succeeds with $D+2=7$ free rows in a block, and fails with 6. It fails if it may not use $O_1$, $O_2$, $`I'_2`$, $J'$ or the short masks. It does not need $`I'_3`$, because the gate does not depend on the block, so that the early rounds have degree 3.
- [A model of the binary layout](../../code/zero-knowledge/multilinear-mask-layouts/binary-model/) meets (R1) and (R2) on random moves and targets, for 256 slots of $2^{13}$ cells.

A failed coupling does not prove a leak, so these runs do not show that each mask is needed.

The prototype's key-generation checks test (C0), the masks and sizes of (C3), and the gates, which keep a trace valid whatever the free cells hold. They refuse all 24 faulty circuits in [our list for U](../../code/zero-knowledge/circuit-masks-hiding/prototype/u-keys.out) and all 17 in [our list for M](../../code/zero-knowledge/circuit-masks-hiding/prototype/m-keys.out). One of the faults gives a forgery when the check is bypassed. If the counts of the terms that write to memory are not gated, a row of $A$ can write the digest that a real row expects, and the verifier accepts a path from a leaf that is not in the tree.

## Appendix S6. What an implementation must match

Implementations of these protocols vary in small ways. Where that puts conditions on the circuit, we count them as part of (C3).

- **Tuples.** The entry that carries $\beta^0$ is $v_0$, at whichever end the code puts it, so that the reserved denominators are $a_b-j$. If widths vary by bus, $W$ is their maximum.
- **True degree.** Constraints reach $X$ through selectors or public columns. Our prototype gives (U3) a selector for each power, and a library without them can read $X$ as the transition selector $X-1/g$ plus $1/g$. The power $X^{eN-j\ell}$ reads no column, yet it can raise the degree almost as much as $e$ columns would. Counting columns therefore does not bound the quotient, and key generation must assert $`\deg q<dN`$.
- **What terms read.** In U, counts and tuple entries must not read selectors, since Section 3 takes them to be polynomials in the columns alone. In M public counts may read selectors, but payloads must not read next views, since a tag has to follow the data of its own row.
- **Next views** exist only by declaration. In M, tags and masks other than $O_2$ declare none. In U the declaration is for a whole matrix, and (U4) needs it for the matrix that holds the $u_j$.
- **Added constraints.** Any that the implementation adds to the circuit's own also count in $\Gamma_c$ and $\Delta_i$.
- **Challenges.** Over $`\mathbb{F}_p`$, entries of $\zeta$ may be taken from the point at which GKR ends, the entries of $\rho$ may be drawn from either end, and queries may repeat. None of this affects (PWI), which holds at every good vector however it was chosen.
- **Encodings.** The verifier refuses any word that is not reduced modulo $p$. Such a word can add as one element and multiply as another, and so open a leaf in two ways.
- **Seeds and stops.** Our seed names the circuit by digests of its key and shape, so $\mathsf{col}$ covers those hashes too. Our retry loop reads any stop of the prover as $\bot$.

## Appendix S7. A seed from a PRF and collision resistance

Proposition 15 needs a function of three strings that is pseudorandom if any one of them is hidden. It is tempting to add up three PRFs, each keyed by one string. But each PRF must also read the other two strings, or an attacker who varies one of them gets seeds with known differences. And then the hidden string is an input to PRFs whose keys the attacker knows, which might leak it.

So we let the PRFs read *commitments* to the keys. The commitments bind, so that changing any key changes every PRF's input, and they hide statistically, so that they give away no key. This is a three-key variant of the symmetric PRF of [Bellare and Lysyanskaya](https://eprint.iacr.org/2015/1198).

The letters in this appendix are local. Strings have 256 bits, and sums are bitwise. Let $\mathsf{F}$ be a PRF with 256-bit keys and long outputs, and let $h_3$ be a hash to 256 bits. For the string in position $`j\in\{1,2,3\}`$, read $`\mathsf{F}_{\mathrm{string}}(0,j)`$ as a key $k_j$ of 256 bits, a salt $s_j$ of 1,024 bits and a $2\times 8$ Hankel matrix $T_j$ over $`\mathbb{F}_{2^{128}}`$. Put

```math
c_j=(T_j,\ h_3(s_j),\ k_j+T_js_j),\qquad x=h_3(c_1,c_2,c_3,h_2(\mathrm{in})).
```

The seed of attempt $i$ is the sum of the three values $`\mathsf{F}_{k_j}(j,x,i)`$. A PRF may have equivalent keys, so two different strings may give the same $c_j$ and the same seed, and we must count that as a repeat.

**Lemma 19 (seed map).** Proposition 15 holds for this map, provided that in its condition on repeats two supplied strings count as equal whenever their $c_j$ are equal. Here $\mathsf{col}$ also counts collisions of $h_3$. The term $\mathsf{prf}$ is the sum of two multi-key advantages against $\mathsf{F}$, of $2^{-257}$ for each hidden string, and of $Q^2/2^{1152}$ for the event that a hidden string shares its $c_j$ with another string.

*Proof.* For each hidden string, replace $(k,s,T)$ by uniform values. Given $h_3(s)$, the salt $s$ keeps 768 bits of average min-entropy. So by the leftover hash lemma, $c$ is within $2^{-257}$ of being independent of $k$, and we can replace $`\mathsf{F}_k`$ by a random function. A new triple (name, $x$, $i$) now gives a uniform seed, whatever the other two summands are. Barring collisions, a repeated triple has equal $c_j$ and $\mathrm{in}$, hence equal $s_j$ and $k_j$, and so the seed repeats. ∎

No oracle is idealized here, so circuits may compute the hash. We assume that keyed BLAKE3 is a PRF with 304 bytes of output. A compression absorbs or produces 64 bytes, so, beyond hashing $\mathrm{in}$, the map costs 5 compressions for each $`\mathsf{F}_{\mathrm{string}}(0,j)`$, 2 for each $h_3(s_j)$, 11 for the 656 bytes under $x$ and 3 for each attempt's seed. That is 35 for the first attempt.

Some string must still be hidden. If the caller's string is public and the system's generator is cloned, restored or stuck, hiding rests on the host's key alone. That key must serve no other seed map, and it must come from a source that worked when it was drawn. An application that makes the caller's string public and draws the host's key from the system's generator relies on both conditions.
