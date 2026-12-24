# One small-field row per level in multi-level Reed–Solomon proofs

Hash-based proofs such as Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), and WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), shrink a large table in levels. At each level the prover commits to some rows, *folds* them into one random combination, and hands that down as the next level's table. The rows may lie in a small field, but the random scalars must come from a large one. So with 32-bit rows and 128-bit scalars, the fold is as large as four rows. Can a level hand down just one?

It nearly can, if we multiply the rows by random *polynomials* over the small field. The catch is that this shows only that the committed rows are close to fractions of polynomials. We prove that a short list of candidate fractions is enough for soundness, and give three ways to get such a list.

We compare the result with our own proofs by folding. In a cost model, the proof that opens a commitment shrinks by up to 19% at equal prover time. In a prototype, the whole proof is 12 to 18% shorter and its verifier makes 11 to 16% fewer hash calls. On the smaller of its two tables, proving takes about as long.

## 1. The idea

A level has $w$ rows $f_i$, which are polynomials of degree below $k$ over a small field $B$. We call the elements of $B$ *symbols*. The prover commits to each row's values $U_i$ at $n$ points, and the values at one point form a *column*. The large field $F$ has degree $c$ over $B$, so a fold takes $ck$ symbols. [Chapter 6](../../06-short-proofs.md) has more background.

The fold does two jobs. It *tests* that the committed rows are close to polynomials, when the verifier compares it with $t$ random columns. It also carries the *claim* that is being proved about the table. We need one row over $B$ to do both.

**The test.** Take $c=4$ and $k=1000$. A scalar from $F$ holds four random symbols, and multiplying a row by it gives 4,000 symbols. A cubic polynomial over $B$ also holds four random symbols, but multiplying the row by it gives only 1,003. In general, a *multiplier* $z_i$ of degree below $e$ holds $e$ random symbols and lengthens the row by $e-1$. So we test the combination $\sum z_if_i$. This is the idea of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), which sends the combination in the clear and so suits a last level. Here the prover only commits to it.

Such a test cannot rule out fractions. Suppose that the prover commits to the values of $P_i/(X-a)$, for polynomials $P_i$ of degree below $k$ and some $a\in B$ that is not among the $n$ points. The pole cancels whenever $\sum z_i(a)P_i(a)=0$. For uniform multipliers that has probability at least $1/|B|$, however long they are. We therefore accept fractions, and check the claim in a way that is sound for them too.

**The claim.** Let $k=\mu H$, and let $\sigma\in B[X]$ be monic of degree $\mu$, such as $X^{\mu}$. Split each row into $\mu$ short *components*, as $`f_i=\sum_{u<\mu}X^uf_{i,u}(\sigma)`$. Sumcheck rounds over the indices $i$ and $u$ produce weights $`y'_i,y''_u\in F`$, and leave a claim about

```math
h=\sum_{i,u}y'_iy''_uf_{i,u}.
```

This polynomial has only $H$ coefficients, so the prover sends it in the clear. The verifier will check it at one point $\zeta$, a random generator of $F$ over $B$.

Because $\zeta$ generates $F$, any $y\in F$ is the value at $\zeta$ of a polynomial $[y]$ over $B$, of degree below $c$. Multiplying a row by $`[y](\sigma)`$ multiplies its components' values at $\zeta$ by $y$, and yet the row stays over $B$. Likewise, multiplying it by $`m_{\zeta}(\sigma)`$, where $`m_{\zeta}`$ is the minimal polynomial of $\zeta$, makes those values zero. So the test's multipliers can ride along without disturbing the claim. The prover hands down

```math
G=\sum_i\psi_if_i,\qquad\psi_i=[y'_i](\sigma)+m_{\zeta}(\sigma)z_i.
```

The next level commits to the coefficients of $G$ and proves two things about them, both linear. The first is that $G=\sum\psi_iU_i$ at $t$ random columns. The second is that the components $G_u$ of $G$ satisfy $`\sum y''_uG_u(\zeta)=h(\zeta)`$.

The row $G$ has $N_1=k+c\mu+e-1$ symbols. The first level of our prototype has $c=3$ and rows of 53,248 symbols. A fold would take 159,744 symbols, and $G$ takes 55,296 with its padding.

**What we prove.** If a cheating prover's $G$ can match at most $A$ of the $n$ columns, then each opened column is worth $\log_2(n/A)$ bits of security. Folds usually get their threshold $A$ from a *proximity gap*, a theorem that a random combination is rarely close to a polynomial unless the rows are. Those of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) hold in every characteristic down to $A\approx\sqrt{kn}$, the *Johnson radius*, and we aim to match it. ([Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) go further in large characteristic, [Goyal and Guruswami](https://eprint.iacr.org/2025/2054) for folded codes, and [Chojecki](https://eprint.iacr.org/2026/1463) with an exponential numerator in the error.)

We call a chain of levels a *tower*, and bound the probability that each of the verifier's challenges rescues a cheating prover. The following is Theorem 1 combined with Lemma 1.

**Main theorem.** At each level let $`d<e`$ and $A\ge N_1+c\mu+d$. Suppose that for each $\zeta$ and all weights $y'$ the following holds, except with probability $\epsilon_z$ over the multipliers. Wherever a $G$ of length $N_1$ agrees with $\sum\psi_iU_i$ on $A$ or more columns, the rows $`m_{\zeta}(\sigma)U_i`$ are fractions on those columns, with one denominator of degree at most $d$ and numerators of degree below $k+c\mu+d$. Then a tower that ends by sending $G$ in the clear, for the verifier to check directly, is round-by-round knowledge sound with these errors:

- $2\mathcal{L}/|F|$ in a sumcheck round of degree 2;
- $\epsilon_z+\mathcal{L}(H+c+d)/(|F|-c\sqrt{|F|})$ when $\zeta$ and the multipliers are drawn;
- $\mathcal{L}^{+}\big((A/n)^t+t/|F|\big)$ when the columns are drawn and their equations are merged.

Here $\mathcal{L}$ is Johnson's bound on the number of polynomials of degree below $k+2c\mu+2d$ that agree with given values on $A$ points, and $\mathcal{L}^{+}$ is the next level's, or 1 at the last level. The protocol that proves the claim at the first level must be sound for every fixed table, and the errors of its other rounds are multiplied by $\mathcal{L}$.

Section 7 makes the tower non-interactive. Our proofs cover classical attackers in the random-oracle model, with no proof recursion. [Chapter 12](../../12-quantum-proofs.md) discusses quantum attackers.

**Three ways to get the list.** The theorem's hypothesis leaves the prover at most $\mathcal{L}$ tuples of fractions to choose from. We can meet it with long uniform multipliers, which the verifier has to read in full, or with short ones made from a few random symbols, the *seeds*. A third way folds as usual first. It then asks for the values of the fold's $c$ coordinate rows at random points outside the domain, which leave a list of one, and combines those rows into one. The table gives [the ranges](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) over the towers that Section 8 prices.

| Way | $A/\sqrt{kn}$ | Cost | Verifier |
| --- | --- | --- | --- |
| Long multipliers (Theorem 2) | 1.03 to 1.18 | $e=0.08k$ to $0.34k$ | linear in $wk$ or $`\sqrt{w}\,k`$ |
| Seeds (Theorem 3) | 1.03 to 1.10 | 5 to 10 pairs of seeds, with $\vert B\vert=2^{64}$ | succinct |
| Outside values (Theorem 4) | 1.01 to 1.09 | the folds, then 32 or 36 elements of $F$ | succinct |

**What it saves.** Section 8 models the *opening proof*, which proves a claim about a committed table. Take a table of $2^{29.6}$ bits with 32-bit symbols and $c=4$, an error of $2^{-132}$ per round, and 1.09 s for the prover. Our own tower of folds then takes 111.4 kB. Long multipliers take 93.2 kB, seeds on rows packed in pairs take 100.3 kB, and outside values take 92.7 kB. The gain is far below a factor of four because the first table is as large as ever, and its level accounts for over half of the bytes.

Over nine cases, the three ways [save](../../code/short-proofs/multilevel-reed-solomon-rows/prices/savings.out) 4 to 19%, 0 to 12% and 3 to 19%.

[Our prototype](../../code/short-proofs/multilevel-reed-solomon-rows/prototype) uses seeds, in a variant of [our history proof](../sets/pruned-epoch-nonspend.md), which shows that a Zcash note was not spent in the pruned part of the chain. The proof falls from 130 to 107 kB, and its verifier makes 1,862 hash calls in place of 2,212, or 16% fewer. With both proofs tuned for the fewest calls, the saving is 14%, and 11% on a table four times larger. [A proof for a block of payments](flat-block-proof.md) uses outside values.

If the verifier need not be succinct, one can do better. [The supplement](multilevel-reed-solomon-johnson.md) goes beyond the Johnson radius and reaches $A=1.25k$ to $2.5k$, by handing down two rows and sending a linear hash of the first (its Theorem 6). The modeled table of $2^{29.6}$ bits then opens in 82.1 kB, against 111.4 kB for folds, with 15.7 MB of challenges for the verifier to expand. The supplement also prices a level that commits to $\sum z_if_i$ in a Merkle tree of its own (its Proposition 4). That takes 95.1 kB on this table, and beats all three ways in five of the nine cases.

## 2. Setting and facts

Let $B\subset F$ be finite fields, with $Q=|B|$ and $c=[F:B]\ge 2$, and let $\Omega$ be an algebraic closure. Let $F^{\circ}$ be a set of generators of $F$ over $B$; Section 1 takes all of them. The domain $\mathcal{D}\subseteq B$ has $n$ points, and $`B[X]_{<d}`$ denotes the polynomials of degree below $d$. Fix integers $k,e,w,t\ge 1$ and $A\le n$, and put $r=e-1$ and $N=k+r$.

### Words, fractions and responses

A *word* is a function on $\mathcal{D}$ or on a subset $S$ of it. A cheating prover's rows $U_1,\ldots,U_w$ are arbitrary words $\mathcal{D}\to B$. We allow one more such word, an *offset* $U_0$, which is added without a multiplier. We write $`\psi\cdot U=\sum_{i\ge 1}\psi_iU_i`$, and $C_d(S)$ for the space of words on $S$ given by polynomials over $\Omega$ of degree below $d$.

A polynomial *fits* a word at the points where they agree, and a fraction $P/D$ fits $U$ where $DU=P$. A *denominator of excess* $\nu$ on $S$ is a nonzero $D\in B[X]$ with $\deg D\le\nu$ and $`DU_i\in C_{k+\nu}(S)`$ for all $i\ge 1$. Honest rows have the denominator 1, of excess 0.

Given multipliers $`z\in B[X]_{<e}^w`$, a *response* is any $`g\in B[X]_{<N}`$, and $S(g)$ is the set where it fits $U_0+z\cdot U$. A set is *consistent* if it lies in some $S(g)$. Consistency of $S$ is a linear system in the coefficients of $z$, and the *rank* of $S$ counts its independent equations. Formally, it is the rank of the map $\psi\mapsto\psi\cdot U\bmod C_N(S)$ on $`\Omega[X]_{<e}^w`$.

A set of high rank is unlikely to be consistent, and a set of low rank has a denominator. To use this we need two facts from [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md), where they are Lemma 1 and Lemma 5(i), (iii).

**Fact 1 (many small subsets).** If $\nu$ words are independent modulo $C_d(S)$ and $|S|\ge d+\nu$, then they stay independent on at least $\binom{|S|-\nu}{d}$ subsets of $S$ of size $d+\nu$.

**Fact 2 (low rank gives a denominator).** If $S$ has rank $`\nu<e`$ and $|S|>N+\nu$, then $S$ has a denominator of excess $\nu$.

Two different fractions of low degree agree on few points, so we can count those that fit $U$ by counting sets. For $a\ge a'$, the *list bound* $\mathcal{J}(a,a')$ is the largest number of subsets of $\mathcal{D}$ that have at least $a$ points each, and of which any two share fewer than $a'$. For $`a<a'`$ it is $\infty$. Whenever $`0\le j<a'\le a`$ and the denominator below is positive,

```math
\mathcal{J}(a,a')\le\frac{\binom{n}{j}}{\binom{a}{j}}\cdot\frac{(n-j)(a-a'+1)}{(a-j)^2-(n-j)(a'-1-j)}.
```

The case $j=0$ is Johnson's bound. For the others, apply it to the sets through $j$ fixed points, and average.

### Claims about fractions

Let $\sigma\in B[X]$ be monic of degree $\mu$, let $k=\mu H$, and let $(b_u)$ be a basis of $`B[X]_{<\mu}`$. Every polynomial or fraction is uniquely $f=\sum b_uf_u(\sigma)$, with components $f_u$ in a variable $Y$. A *table* is an array $`(f_{i,u})`$ of polynomials of degree below $H$, the components of $w$ honest rows. From a tuple $\varphi$ of $w$ fractions we read a table $\mathrm{Rd}(\varphi)$, by taking the polynomial part of each component $`\varphi_{i,u}`$ modulo $Y^H$.

The claim is proved by a public-coin protocol $\Pi$, such as a sumcheck, whose messages are in the clear. It ends with some checks, with weights $`y'_i,y''_u\in F`$, and with a set $`\mathcal{C}\subseteq F[Y]_{<H}`$ in which $`h_{\varphi}=\sum y'_iy''_u\varphi_{i,u}`$ is supposed to lie. A *witness* is a table that makes the claim true. The claim may be any predicate of the table and of data fixed before the first challenge of $\Pi$.

We say that $\Pi$ is *sound for* $\varphi$ if the following holds when $\mathrm{Rd}(\varphi)$ is not a witness. Round $i$ has a *bad set* of challenges, whose *density* (its share of all challenges) is at most $\epsilon_i^{\Pi}$. If no challenge is bad, then a check fails or $`h_{\varphi}\notin\mathcal{C}`$.

Fractions need nothing new from $\Pi$. Reading a table is linear, so $`h_{\varphi}\in\mathcal{C}`$ forces $`h_{\varphi}=h_{\mathrm{Rd}(\varphi)}`$. A protocol that is sound for all tables is therefore sound for all $\varphi$.

It remains to check that the prover's $h$ is $`h_{\varphi}`$. For $\zeta\in F^{\circ}$, let $`[y]\in B[Y]_{<c}`$ have the value $y$ at $\zeta$, and put

```math
M_i=[y'_i](\sigma),\qquad\Phi(f)=\sum_uy''_uf_u(\zeta).
```

Then $\Phi(P(\sigma)f)=P(\zeta)\Phi(f)$ for every $P\in B[Y]$. Call multipliers $\psi\in B[X]^w$ *admissible* if $`\Phi(\psi_ib_u)=y'_iy''_u`$ for all $i$ and $u$, as is true of $M$. Admissible multipliers carry the claim, since they give $\Phi(\psi\cdot f)=h_f(\zeta)$ for every tuple $f$ of polynomials.

For fractions we first clear the denominator with a polynomial in $\sigma$. Say that $\varphi$ has *height* $\bar{r}$ if some nonzero $`\Delta\in B[Y]_{\le\bar{r}}`$ makes $\Delta(\sigma)\varphi$ a tuple of polynomials of degree below $\mu(H+\bar{r})$. The fractions given by a denominator $D$ of excess $d$ have height $d$: take the characteristic polynomial $\Delta_D$ of $\sigma$ acting on $B[X]/(D)$. The next fact follows Theorem 3 of the page on polynomial multipliers.

**Fact 3 (one point checks the claim).** Let $\varphi$ have height $\bar{r}$, and let $`h\in F[Y]_{<H}`$ differ from $`h_{\varphi}`$. For all but $H+\bar{r}-1$ values of $\zeta$, no polynomial $G=\psi\cdot\varphi$ with admissible $\psi$ has $\Phi(G)=h(\zeta)$.

*Proof.* Applying $\Phi$ to $\Delta(\sigma)G$ gives $`\Delta(\zeta)\Phi(G)=(\Delta h_{\varphi})(\zeta)`$. So $\Phi(G)=h(\zeta)$ makes $\zeta$ a root of $`\Delta h-\Delta h_{\varphi}`$, a nonzero polynomial of degree below $H+\bar{r}$. ∎

### Round-by-round knowledge

We use Definition 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), with a separate error for each round. Some prefixes of transcripts are called *doomed*. The empty prefix is doomed, and a doomed complete transcript is rejected. Take a doomed prefix and the prover's next message. If a fresh challenge leads to an undoomed prefix with probability above the round's error, then an extractor Ext must output a witness from that prefix and message.

In the non-interactive proof, a weak round can be strengthened by *grinding*. With $\mathsf{g}$ bits of grinding, only one hash query in $2^{\mathsf{g}}$ yields a challenge, which divides the round's error per query by $2^{\mathsf{g}}$.

We write $q(\Theta)$ for a bound on the probability that all $t$ opened points fall in a fixed set of at most $\Theta$ points. We can take $q(\Theta)=(\Theta/n)^t$ if the points are independent and uniform, either in all of $\mathcal{D}$ or one in each of $t$ equal parts.

## 3. Levels and towers

We describe a level generally enough to cover all three ways and the supplement. A tower starts at level 0, and a plus sign marks what belongs to the next level. Challenges are independent. The point $\zeta$ and the points $\chi_j$ of Section 6 are uniform in $F^{\circ}$, while the sumcheck challenges and $\gamma$ below are uniform over $F$.

1. **Commit.** The prover sends the oracle $`U_i=f_i|_{\mathcal{D}}`$, for rows $`f_1,\ldots,f_w\in B[X]_{<k}`$. A *naming phase* of challenges and clear messages may follow, to narrow down which rows the oracle stands for.
2. **Claim.** The parties run $\Pi$. The prover sends $h=h_f$, and the verifier checks that $h\in\mathcal{C}$ and draws $\zeta$. It may also draw a *late challenge*, such as the multipliers, either with $\zeta$ or in the next round.
3. **Hand down.** The prover forms a vector $f^{+}$ of symbols, called *cells*. The transcript fixes admissible multipliers $\psi$ and a way to read a polynomial $G$ from the cells. It also fixes *naming equations*, which tie the cells to the naming phase, and a *point test* for each $x\in\mathcal{D}$, which reads only column $x$ of the oracle.
4. **Recurse.** The next level commits to $f^{+}$ as its table, and its protocol is $\Pi^{+}$ below.

All these equations and tests are affine over $F$ in the cells, and honest tables meet them. Spare cells, which fill out the next table, have weight zero in them. Fix a threshold $\Theta$. A vector $f^{+}$ *survives* if it meets the naming equations and passes the tests at more than $\Theta$ points. It is *valid* if also $\Phi(G)=h(\zeta)$.

The next level's claim is that its table is valid. In $\Pi^{+}$, the verifier draws $t$ points and $\gamma\in F^l$, and reads those $t$ columns of $U$. The equations of validity and the tests at these points, at most $2^l$ in all, are merged into one with the weights $\mathrm{eq}(\gamma,\cdot)$ of the multilinear extension. Sumcheck rounds then run over the bits of the row index, with missing rows zero, and over the bits of $`u<\mu^{+}`$, where $\mu^{+}$ is a power of 2. They leave weights of the required product form, a folded weight vector $\bar{y}$ and a value $v$. So $`\mathcal{C}^{+}=\{h^{+}:\langle\bar{y},h^{+}\rangle=v\}`$.

The columns of $U$ are thus chosen only after the next commitment. The full order is $U$, naming, $\Pi$, $h$, $\zeta$, the late challenge, $U^{+}$, its naming, the points and $\gamma$, the sumcheck rounds, $h^{+}$, $\zeta^{+}$.

The last level instead sends $f^{+}$ in the clear, and its points follow. The verifier accepts if and only if all checks on clear messages hold, and this $f^{+}$ meets the equations of validity and the tests at those points.

### A short list is enough

Since $G$ is only committed to, the prover might keep several tables in play, and choose among them after seeing the sumcheck challenges. If there are few candidates, and they are fixed in advance, a union bound covers them all.

**The list property.** A level has the list property $(\mathcal{L},\bar{r})$ if both of the following hold.

- The naming challenges have bad sets, outside which a set $\Lambda\subseteq B(X)^w$ of at most $\mathcal{L}$ tuples of height $\bar{r}$ is fixed before $\Pi$.
- Then $\zeta$ and the late challenge have bad sets of densities $`\epsilon_{\zeta}`$ and $\epsilon_z$, outside which every survivor has $G=\psi\cdot\varphi$ for some $\varphi\in\Lambda$. If $`h_{\varphi}\in\mathcal{C}`$ and no challenge of $\Pi$ is bad for $\varphi$, an algorithm, the *solver*, finds $\varphi$ from the transcript and $f^{+}$.

**Theorem 1 (levels compose).**

- (a) Let a level have the list property, and let $\Pi$ be sound for each $\varphi\in\Lambda$. There are further bad sets, of densities $\mathcal{L}\epsilon_i^{\Pi}$ in $\Pi$ and $\mathcal{L}(H+\bar{r}-1)/|F^{\circ}|$ at $\zeta$, with this property. If no challenge is bad and the checks on clear messages hold, then every valid $f^{+}$ gives a witness, namely $\mathrm{Rd}(\varphi)$ for its $\varphi$.
- (b) With the valid tables as witnesses, $\Pi^{+}$ is sound for all tables. Its errors are $q(\Theta)+l/|F|$ in the first round and $2/|F|$ in each sumcheck round.
- (c) A tower of such levels has round-by-round knowledge with these errors, where those of (b) are multiplied by $\mathcal{L}^{+}$, and the last round has error $q(\Theta)$. Ext runs the solvers from the last level up.

*Proof.* (a) Take the bad sets of $\Pi$ for each $\varphi\in\Lambda$ such that $\mathrm{Rd}(\varphi)$ is not a witness, and those of Fact 3 for each $\varphi\in\Lambda$ with $`h\ne h_{\varphi}`$. A valid $f^{+}$ has $G=\psi\cdot\varphi$ and $\Phi(G)=h(\zeta)$. Hence $`h_{\varphi}=h\in\mathcal{C}`$, and so $\mathrm{Rd}(\varphi)$ is a witness.

(b) Fix an invalid table. Either it fails an equation that involves no point, or at most $\Theta$ points pass. So except with probability $q(\Theta)$, the vector of errors in the equations is nonzero. Its multilinear extension then vanishes at $\gamma$ with probability at most $l/|F|$. In each sumcheck round, a false sum stays false for all but two challenges.

(c) Call a proper prefix, honest or not, doomed if none of its challenges is bad, and call a complete transcript doomed if it is rejected. The density of a bad set is at most its round's error, so Ext is needed only in the last round. If the verifier accepts there with probability above $q(\Theta)$, the clear $f^{+}$ is valid. Then (a) gives a valid table for the level above, and so on up to a witness. ∎

The protocol of the polynomial-multiplier test is itself a last level, with $\mathcal{L}=1$. Its naming phase sends a response in the clear, it has $\psi=M$, and Theorems 1G, 2 and 3 of [its page](reed-solomon-polynomial-multipliers.md) give $\Theta$ and the errors. The towers that we price end with it, unless we say otherwise.

### The one-row level

We now return to the level of Section 1. Put $\delta=c\mu$, $k_1=k+\delta$, $N_1=N+\delta$ and $`m=m_{\zeta}(\sigma)`$. The polynomial $m$ has degree $\delta$ and no root in $B$, and $\Phi$ vanishes on its multiples. So when the late challenge gives $z$, the multipliers $\psi_i=M_i+mz_i$ are admissible. The cells are the coefficients of $G=\psi\cdot f$, which has degree below $N_1$. The point test is $G(x)=\psi\cdot U(x)$, and $\Theta=A-1$.

The next level may also give weight to its spare cells. In that case, raise $k_1$ until $N_1$ is the padded length, and raise the heights below by that rise divided by $\mu$, rounded up.

Since $\psi\cdot U=M\cdot U+z\cdot(mU)$, the polynomial $G$ is a response for the rows $mU_i$ and the offset $M\cdot U$. A denominator $D$ for those rows makes $U$ a tuple of fractions over $Dm$. But $m$ depends on $\zeta$, and the list must be fixed before $\zeta$, so it has to allow for every possible $m$.

Let $\mathrm{Fr}(d,a)$ be the set of tuples $P/(Dm')$ that fit $U$ on $a$ points, where $\deg D\le d$, $`\deg P<k_1+d`$ and $`m'=m_{\zeta'}(\sigma)`$ for some $\zeta'\in F^{\circ}$. They have height $d+c$, with $`\Delta=\Delta_Dm_{\zeta'}`$. Cross-multiplying two of them shows that there are at most $\mathcal{J}(a,k_1+\delta+2d)$. Doing so for each $\zeta'$ separately gives a second bound, $`|F|\,\mathcal{J}(a,k_1+2d)`$.

**Lemma 1 (denominators give a list).** Let $`d<e`$ and $A\ge N_1+\delta+d$. In the definitions of Section 2, take the rows $mU_i$, the offset $M\cdot U$, and $k_1$ in place of $k$. Suppose that for each $\zeta$ and all weights $y'$, outside a set of $z$ of density $\epsilon_z$, every consistent set of $A$ or more points has a denominator of excess $d$.

- (a) The one-row level has the list property with $\Lambda=\mathrm{Fr}(d,A)$, $\mathcal{L}=\mathcal{J}(A,k_1+\delta+2d)$, $\bar{r}=d+c$, no naming phase, and $`\epsilon_{\zeta}=0`$.
- (b) *Packed rows.* Let $\mathcal{D}$, $\sigma$ and the $b_u$ lie over a subfield of $B$ of index 2, so that each row packs two halves $f',f''$ over that subfield. Let the table consist of the halves, whose weights give multipliers $M',M''$, and let $G=M'\cdot f'+M''\cdot f''+mz\cdot f$. If the hypothesis holds for every offset, and $A\ge N_1+2(\delta+d)$, then the halves have the list property with the same $\mathcal{L}$ and twice the height.

*Proof.* (a) A survivor is a response $G$ with $|S(G)|\ge A$, so $DmU=P$ on $S(G)$ for a denominator $D$ of excess $d$. Then $DmG-\psi\cdot P$ vanishes on $S(G)$ and has degree below $N_1+\delta+d\le A$, so it is zero. Thus $G=\psi\cdot\varphi$ for $\varphi=P/(Dm)\in\Lambda$. The solver finds $(D,P)$ by linear algebra. Any two solutions give the same $\varphi$, since their cross difference has degree below $k_1+2d\le A$.

(b) Conjugate $DmU=P$ over the subfield. The halves are linear combinations of $U$ and its conjugate, so they have as a denominator $Dm$ times its conjugate. Now count degrees as before. ∎

### Making the verifier cheaper

Our prototype uses three variants. The first removes the factor $\mathcal{L}$ from the error of the points, where it would cost extra columns, by making the prover choose a member of the list early. The second shortens the merging challenge, and the third moves some of the verifier's arithmetic into the sumcheck.

**Proposition 1 (variants).**

- (i) *Early values.* Let $\Pi$ be sound for all tables and end as $\Pi^{+}$ does. Suppose that, outside its earlier bad sets, a table that is not a witness fails a check or is invalid; this is true of $\Pi^{+}$. Fix in advance a set of *weighted* cells, such that the equations of $\Pi$ give weight to no others. After $\Lambda$ is fixed, draw $\tau_0$ independent random linear functionals. Let each vanish with probability at most $\eta_0$ on any given table that is nonzero on the weighted cells. The naming phase ends with their values, which join the equations merged by $\gamma$. Drawing the functionals has error $\binom{\mathcal{L}}{2}\eta_0^{\tau_0}$. In return, the earlier challenges of $\Pi$ lose the factor $\mathcal{L}$, and the round of $\gamma$ has as its error the $q$ of its points plus $\mathcal{L}l/|F|$. The sumcheck rounds after it keep $2\mathcal{L}/|F|$.
- (ii) *Powers.* The powers of a single $\gamma\in F$ can serve as the merging weights, with the number of equations in place of $l$.
- (iii) *Deferred checks.* The check $h\in\mathcal{C}$ may be made part of validity. Some constants, such as $\langle\bar{y},h\rangle$ and $z\cdot U(x)$, are inner products of two vectors fixed by the prefix and the points. If enough rounds remain, such a constant may enter the sumcheck as the product of the two multilinear extensions, multiplied by each variable that it lacks. A clear last table may be checked by $\Pi^{+}$, with rounds on all of its index bits. The errors are those of Theorem 1(b).

*Proof.* (i) Except with the new error, all tables in $\mathrm{Rd}(\Lambda)$ that have the values sent agree on the weighted cells. So the earlier bad sets of just one of them that is not a witness serve for all, and outside them a check fails or an equation is false. A table with other values has a nonzero vector of errors, whatever the points are.

(ii) The merged error is a nonzero polynomial in $\gamma$, and we count its roots.

(iii) The check is an equation with weight zero on the cells, and Theorem 1(a) uses it only for valid tables. A variable sums to 1 over $`\{0,1\}`$, so multiplying by one that is lacking preserves both the sum and the degree 2. Terms that are unfinished after the last round shift the value in $\mathcal{C}^{+}$. After a clear table, call a prefix doomed if no challenge is bad, and either the table is invalid or a check on clear messages fails. ∎

The verifier must also compute the folded weights $\bar{y}$, and each equation gives a weight to all $N_1$ cells. It can avoid visiting them if each weight is a product over the bits of the cell's index. Early values have that form if the functional evaluates the cells' multilinear extension at a uniform point, with $\eta_0=\lceil\log_2N_1\rceil/|F|$, or evaluates $G$ at a uniform element of $F$, with $\eta_0=N_1/|F|$.

**Succinct layout.** Write polynomials in a basis whose member number $I$ is $\prod_bs_b^{I_b}$, over the bits $I_b$ of $I$, where $s_b$ has degree $2^b$ and $`s_{b+1}`$ is quadratic in $s_b$. The monomials are one example. Let each level's $\sigma$ be a monic $s_b$, let the $b_u$ be the first members of the basis, and let $`y''_u`$ be a product over the bits of $u$.

If $w^{+}$ is a power of 2, put cell $I=i+w^{+}(u+\mu^{+}j)$ of $G$ in row $i$ and component $u$, as coefficient $j$. The verifier then spends $O(\log N_1+H^{+})$ multiplications per equation, and $O(w+c^2)$ per point besides computing $z\cdot U(x)$. Otherwise take $w^{+}$ as small as possible, and use $I=u+\mu^{+}(j+H^{+}i)$. An equation then costs $O(\log N_1+H^{+}\log w^{+})$, or $O(\log N_1+H^{+})$ if $H^{+}$ is a power of 2.

*Proof.* Both a value of $G$ and $\Phi(G)$ weigh cell $I$ by a product over its bits. Folding $i$ and $u$ takes one factor per bit, and the factors for $j$ are tabulated. Stopping at cell $N_1$ splits one block of indices into $\log N_1$ subcubes. In the second layout, fold $u$ first and then the bits of $i$, keeping as state the carry, which is below $H^{+}$. Missing rows may take any weight, and we subtract the spare tail, which is shorter than one row. Finally, $`M\cdot U(x)=[\sum y'_iU_i(x)](\sigma(x))`$, so a point needs only one conversion from $y$ to $[y]$. ∎

## 4. First way: long multipliers

The simplest way to meet Lemma 1's hypothesis is to draw $z$ uniformly, and to make it long enough to pay for a union bound over sets of points. Keep the rows, offset and $k_1$ of Lemma 1, let $A\ge N_1+\delta+e$, and put

```math
\mathsf{b}(\nu)=\binom{n}{N_1+\nu}\Big/\binom{A-\nu}{N_1}.
```

A fixed set of rank at least $\nu$ is consistent with probability at most $Q^{-\nu}$. Call $z$ *bad* if some consistent set of $A$ or more points has rank at least $e$. By Fact 1, that set has at least $\binom{A-e}{N_1}$ subsets of size $N_1+e$ and rank $e$, all consistent. So by Markov's inequality, $z$ is bad with probability at most $\epsilon_1=\mathsf{b}(e)Q^{-e}$.

For any other $z$, call a response $G$ *live* if $|S(G)|\ge A$. Its *type* is the least excess of a denominator on $S(G)$, which by Fact 2 is at most the rank. This already gives Lemma 1 with $d=e-1$. But $e$ is a sizable fraction of $k$, and so large a $d$ would weaken both the list bound and the check at $\zeta$. The next lemma shows that large types are rare, because each unit of excess is one more equation that $z$ must happen to meet.

**Lemma 2 (few live responses).** Let $`\mathcal{N}_{\nu}(z)`$ be the number of live responses of type $\nu$, or 0 if $z$ is bad. Then

```math
\mathbb{E}\,\mathcal{N}_{\nu}\le\bar{\mathcal{N}}_{\nu}=Q^{-\nu}\min\Big(\mathsf{b}(\nu),\ \sum_{d+j=\nu}\binom{n}{j}\mathcal{J}(A-j,k_1+2d)\Big).
```

*Proof.* Let $G$ be such a response, and $S=S(G)$. The proof of Lemma 1, with $d=r$, gives $G=\psi\cdot\varphi$ for a unique $\varphi$.

The first bound counts sets. Since $S$ has rank at least $\nu$, it contains at least $\binom{A-\nu}{N_1}$ sets of size $N_1+\nu$ and rank $\nu$. A fixed set of this kind is consistent with probability at most $Q^{-\nu}$, and it then determines $G$.

The second bound counts fractions. Write $m\varphi=P_0/D_0$ in lowest terms, put $d=\max(\deg D_0,\deg P_0-k_1+1)$, and let $\mathcal{U}$ be the set of $j$ points of $S$ where $P_0/D_0$ does not fit $mU$. The denominators on $S$ are the multiples of $D_0$ whose cofactor vanishes on $\mathcal{U}$, so $\nu=d+j$. By the degree count of Lemma 1, $S$ is consistent for a challenge if and only if that challenge's $\psi\cdot\varphi$ is a polynomial of degree below $N_1$ that fits $\psi\cdot U$ on $\mathcal{U}$. This event depends only on the pair $(\varphi,\mathcal{U})$, and fixing one $S$ for each pair bounds its probability by $Q^{-\nu}$. To count the pairs, note that each $P_0/D_0$ fits at least $A-j$ points, and that two with the same $d$ share fewer than $k_1+2d$. ∎

**Theorem 2 (long multipliers).** Let $z$ be uniform and $A\ge N_1+\delta+e$. For any $`\nu_0<e`$, Lemma 1(a) applies with $d=\nu_0$ and

```math
\epsilon_z=\epsilon_1+\sum_{\nu_0<\nu<e}\bar{\mathcal{N}}_{\nu}.
```

*Proof.* Apply Markov's inequality to the number of live responses of type above $\nu_0$. ∎

For the towers that we price, with $Q=2^{32}$ and $|F|=2^{128}$, we [compute](../../code/short-proofs/multilevel-reed-solomon-rows/prices/ranges.out) that $\nu_0$ is only 10 to 20, and $`\mathcal{L}<2^{10}`$. With two early values, an error of $2^{-132}$ takes 10 to 15 bits of grinding in the sumcheck rounds, two bits more for $\gamma$ in a round of its own, and 16 to 21 bits at $\zeta$.

**The verifier.** At each opened point the test needs the constant $z\cdot U(x)=\sum_iz_i(x)U_i(x)$. Evaluating every $z_i$ at every point takes $twe$ multiplications. When that is too many, we defer the sum over $i$ by Proposition 1(iii), to ride on the first $\lceil\log_2w\rceil$ rounds of $\Pi^{+}$. Their challenges give weights $`\bar{y}_i`$, and the term that remains for $x$ is $\bar{z}(x)\bar{U}(x)$, with $`\bar{z}=\sum\bar{y}_iz_i`$ and $`\bar{U}(x)=\sum\bar{y}_iU_i(x)`$. The verifier forms $\bar{z}$ once and evaluates it $t$ times, for $we+t(e+w)$ multiplications and no further messages. With the product multipliers $`z_{ij}=z'_iz''_j`$ of [the supplement](multilevel-reed-solomon-johnson.md), give $i$ and $j$ separate bits of the row index, with missing rows zero. Then the rounds keep degree 2, and $\bar{z}$ is a product of two folded polynomials. Either way the verifier reads all of $z$, which has $we$ symbols, or about $`\sqrt{w}\,e`$ with products.

## 5. Second way: a few seeds

For a succinct verifier, we make all the multipliers from a few symbols. Fix linearly independent polynomials $`X_1,\ldots,X_{\rho}\in B[X]_{<e}`$, where $1\le\rho\le e$. Draw $\rho$ pairs of *seeds* $\xi_j,\alpha_j$, independently and uniformly from $B$, and put

```math
z_i=\sum_{j=1}^{\rho}\xi_j\alpha_j^{i-1}X_j.
```

Each pair gives an ordinary combination of the rows by powers of $\alpha_j$. With $X_j=X^{j-1}$, the response adds up these $\rho$ combinations, each shifted one place further than the last. We hope for the small error of $\rho$ separate tests, at the length of one.

There is now far too little randomness for a union bound over sets of points. Instead we treat the seeds as variables, as the proofs of proximity gaps do. At each point, the combined word is a polynomial of low degree in the seeds. For $A$ a little larger than $\sqrt{kn}$, the seeds that make it fit a polynomial on $A$ points can be described by equations of bounded degree, and we count their solutions.

### Counting the seeds that pass

The count holds for any family of words. For each $x\in\mathcal{D}$, let $W_x\in B[\mathbf{a}]$ have degree at most $d_3\ge 1$ in $\kappa$ parameters $\mathbf{a}$. For a pair $p=(\mathbf{a},g)$ with $\mathbf{a}\in B^{\kappa}$ and $`g\in B[X]_{<N}`$, let $S(p)$ be the set where $g$ fits $W(\mathbf{a})$. Put $d_0=N-1$, and suppose that $A>d_0\ge 1$.

The proof interpolates a polynomial with multiplicity $\omega$ and degrees $d_1,d_2$, and needs more unknowns than equations. So fix integers $\omega,d_1,d_2\ge 1$ with $d_1d_3\le d_2$ and

```math
(*)\quad\sum_{j=0}^{d_1}\max(\omega A-d_0j,0)\binom{d_2-d_3j+\kappa}{\kappa}>n\binom{\omega+1}{2}\binom{d_2+\kappa}{\kappa}.
```

This is possible almost up to the Johnson radius, whenever $A\ge(1+\frac{1}{2\omega})\sqrt{nd_0}$. With $\beta=(\omega+\frac{1}{2})\sqrt{n/d_0}$, take $d_1=\lceil\beta\rceil-1$ and $d_2=\lceil\kappa d_3(\beta^2/3+1)\rceil-1$. Then $`(*)`$ follows because the ratio of the binomials in $\kappa$ is at least $1-\kappa d_3j/(d_2+1)$, while $\sum(\beta-j)\ge(\beta^2+\beta)/2$ and $\sum j(\beta-j)\le\beta^3/6$.

**Lemma 3 (counting parameters).** Put $`\Gamma=\max\big(2Nd_2n/(A-d_0),\,nd_3\big)`$. Let $\mathcal{A}$ be a set of pairs $p$ with distinct $\mathbf{a}$ and with $|S(p)|\ge A$. Suppose that for each $p\in\mathcal{A}$, at most $\mathcal{M}$ members $p'$ have $S(p')\supseteq S(p)$. Then for $`0\le\kappa'<\kappa`$,

```math
|\mathcal{A}|\le(d_2+1)d_1d_2\,\Gamma^{\kappa-\kappa'-1}\max(\Gamma Q^{\kappa'},\mathcal{M}).
```

Roughly, unless many members share their points, a parameter contributes a factor $\Gamma$ to the count instead of $Q$. We prove the lemma after putting it to use.

**Theorem 3 (a few seeds).** Let $z$ be made from seeds as above. Let $N\ge 2$ and $A\ge k+3r$, and choose $\omega,d_1,d_2$ as above, meeting $`(*)`$ with $\kappa=2\rho$ and $d_3=w$. For any rows and offset, every consistent set of $A$ or more points has a denominator of excess $r$, except with probability

```math
\epsilon_z=(d_2+1)d_1d_2\,\Gamma^{\rho-1}\max(\Gamma,w^{\rho})/Q^{\rho}.
```

With $k_1,N_1$ in place of $k,N$ throughout, Lemma 1 therefore applies with $d=r$, each part under its own bound on $A$.

*Proof.* The seeds are the parameters of $W=U_0+z\cdot U$. A consistent set lies in some $S=S(p)$, and a denominator on $S$ serves for its subsets. We show that such an $S$ either has a denominator or is consistent for few seeds.

*First case: however we choose rows $i(j)$, the $\rho$ words $`X_jU_{i(j)}`$ are dependent modulo $C_N(S)$.* Expanding their wedge product shows that the words $`X_j\,\mathbf{v}\cdot U`$ are then dependent for each $\mathbf{v}\in\Omega^w$. A dependence is a denominator of excess $r$ for the single word $\mathbf{v}\cdot U$, which therefore fits a fraction $`\varphi_{\mathbf{v}}`$ on $S$. This fraction is unique and linear in $\mathbf{v}$, since the cross differences have degree below $k+3r$.

We need one denominator for all $\mathbf{v}$. The $D$ for which $`D\varphi_{\mathbf{v}}`$ is a polynomial equal to $`D\,\mathbf{v}\cdot U`$ on $S$ form an ideal. Let $D_i$ be the denominator found for the $i$-th unit vector. Since $`\varphi_{\mathbf{v}}`$ is linear in $\mathbf{v}$, the product of the $D_i$ lies in every one of these ideals. So each generator divides both that product and the denominator found for its $\mathbf{v}$. For each monic divisor $D$ of the product with $\deg D\le r$, consider the $\mathbf{v}$ that have $D$ in their ideal and $`\deg D\varphi_{\mathbf{v}}<k+r`$. They form a subspace, and these finitely many subspaces cover $\Omega^w$. Since $\Omega$ is infinite, one of them is everything. Being a denominator is a linear system over $B$, so there is also one over $B$.

*Second case: some such words are independent.* Replace them in turn by $X_j\sum_i\alpha_j^{i-1}U_i$. At each step the wedge product is a nonzero polynomial in $\alpha_j$, so at most $w-1$ values break independence. For those values, keep the old word. If $a$ steps break, then $\rho-a$ of the new words are independent, and at most $Q^a$ values of $\xi$ make $S$ consistent. So the number of seed vectors that make $S$ consistent is at most

```math
\mathcal{M}=\sum_a\binom{\rho}{a}(w-1)^aQ^{\rho-a}Q^a=(wQ)^{\rho}.
```

For each seed vector at which the theorem fails, choose one pair $p$ in the second case. Apply Lemma 3 with $\kappa'=\rho$, and divide by $Q^{2\rho}$. ∎

Each further pair of seeds multiplies the error by about $\Gamma/Q$, or by about $w\Gamma/Q$ once $w^{\rho}$ exceeds $\Gamma$. At the prototype's two table sizes, [$\Gamma$](../../code/short-proofs/multilevel-reed-solomon-rows/prices/seed_bound.out) is about $2^{34}$ to $2^{43}$, and a pair buys 14 to 29 bits with $Q=2^{64}$. With $Q=2^{32}$ the bound would be vacuous. Rows of 32-bit symbols can be packed in pairs instead, by Lemma 1(b).

For example, take $Q=2^{64}$, $k=2^{15}$, $w=50$, $n=45\cdot 2^{15}$ and $\delta=768$. We [compute](../../code/short-proofs/multilevel-reed-solomon-rows/prices/seed_bound.py) that $\rho=e=6$ gives an error below $2^{-132}$ at $A=1.14\sqrt{nk}$. Seven pairs do so at $1.07\sqrt{nk}$, and eight at $1.04\sqrt{nk}$. The towers that we price use 5 to 10 pairs, with 17 to 21 bits of grinding.

The prototype's two levels, listed in the appendix, use 12 and 8 pairs, for [errors](../../code/short-proofs/multilevel-reed-solomon-rows/prices/seeded_levels.out) below $2^{-214}$ and $2^{-185}$. Its target of $2^{-140}$, from Theorem 7 of [the history proof](../sets/pruned-epoch-nonspend.md), would be met by 8 and 7. Level 0 takes $\deg X_j=32(j-1)$, so that a partly empty table's unused coefficients stay zero.

Besides the values $X_j(x)$, the verifier spends $w\rho$ multiplications per point. Deferring them by Proposition 1(iii) reduces that to $O(w+\rho)$, since $\alpha_j^{i-1}$ is a product over the bits of $i-1$.

### Proof of Lemma 3

We follow the interpolation, lifting and incidence steps of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (their Sections 5.2 and 5.3), who treat one parameter by factoring polynomials. Each pair $p$ becomes a point with $\kappa+1$ coordinates: its parameters $\mathbf{a}$, and one value $a_0$ of $g$. Each condition $x\in S(p)$ becomes a polynomial equation on that point. We then cut the space by these equations, one dimension at a time, always keeping a good share of the points.

*Proof.* Work in the ring $\mathcal{R}=\Omega[a_0,\mathbf{a}]$. The letters $f,l,s,u,v$ have local meanings.

*Step 0: a form of Bézout's inequality.* Say that an ideal has *$`l`$-mass* $\lambda$ if, for some $s_0$ and all $s\ge 0$, at least $\lambda\binom{s}{l}$ polynomials of degree at most $s+s_0$ are independent modulo it. This stands in for a variety of dimension $l$ and degree at least $\lambda$. Let $f\in\mathfrak{b}\supseteq\mathfrak{a}$. Then $f$ times a family independent modulo $(\mathfrak{a}:f)$, together with a family independent modulo $\mathfrak{b}$, is independent modulo $\mathfrak{a}$. This gives the first two of three rules.

- (a) The masses of distinct primes add in their intersection. To see this, split off a minimal prime, using an $f$ that lies only in the others.
- (b) Let $\mathfrak{p}$ be prime, and let $f\notin\mathfrak{p}$ have degree at most $d$, where $d\ge 1$. If $\mathfrak{b}\supseteq\mathfrak{p}+(f)$ has $l$-mass $\lambda$, then $\mathfrak{p}$ has $(l+1)$-mass $\lambda/d$. This uses $\binom{s}{l+1}\le\binom{s-d}{l+1}+d\binom{s}{l}$, with $\binom{s-d}{l+1}=0$ for $`s<d`$.
- (c) The $(\kappa+1)$-mass of the zero ideal is at most 1.

Say that a point is *$`l`$ above* $\mathfrak{p}$ if a strictly increasing chain of primes $`\mathfrak{p}=\mathfrak{p}_0\subset\cdots\subset\mathfrak{p}_l`$ ends in the point's ideal. Every point is $\kappa+1$ above the zero ideal. If $f$ vanishes at the point and $l\ge 1$, we can choose the chain with $`f\in\mathfrak{p}_1`$. Indeed, while $`f\in\mathfrak{p}_{u+1}\setminus\mathfrak{p}_u`$ for some $u\ge 1$, replace $`\mathfrak{p}_u`$ by a prime inside $`\mathfrak{p}_{u+1}`$ that is minimal over $`\mathfrak{p}_{u-1}+(f)`$. By Krull's principal ideal theorem, no prime lies strictly between it and $`\mathfrak{p}_{u-1}`$, so the inclusions stay strict.

Grouping points by $`\mathfrak{p}_1`$ and using (a) and (b) gives the *cutting rule*. Suppose that every set $\mathcal{A}'$ of our points that are $l$ above a prime gives that prime $l$-mass $`|\mathcal{A}'|/\mathcal{B}_l`$. Let $f\notin\mathfrak{p}$ have degree at most $d$. Then a set $\mathcal{A}'$ of our points that are zeros of $f$, and $l+1$ above $\mathfrak{p}$, gives $\mathfrak{p}$ the $(l+1)$-mass $`|\mathcal{A}'|/(d\mathcal{B}_l)`$. Cutting by coordinates shows that a single point always gives mass 1.

*Step 1: interpolation.* Seek a polynomial $E$ in the monomials $X^uZ^v\mathbf{a}^{\mathbf{i}}$ with $`u+d_0v<\omega A`$, $v\le d_1$ and $d_3v+|\mathbf{i}|\le d_2$. It should vanish to order $\omega$ at each $(x,W_x(\mathbf{a}))$, identically in $\mathbf{a}$. By $`(*)`$ the unknowns outnumber the equations, so there is a nonzero solution.

It might vanish entirely at some values of $\mathbf{a}$. So take $`\mathbf{a}^{*}`$ with $`E(\mathbf{a}^{*})\ne 0`$, and expand $`E(\mathbf{a}+T(\mathbf{a}^{*}-\mathbf{a}))=\sum_{i\le d_2}T^iE_i`$, which is nonzero at $T=1$. The substitution is affine in $\mathbf{a}$, so the $E_i$ keep the three bounds on degrees. For a pair $p$, take the first $E_i$ that is nonzero at its $\mathbf{a}$. It meets the vanishing conditions there, as their lowest term in $T$ shows. So $g$ is a root of $E_i(X,\mathbf{a},Z)$, with some multiplicity $1\le j\le d_1$. This sorts $\mathcal{A}$ into at most $(d_2+1)d_1$ *pieces* $(i,j)$. Fix one.

*Step 2: lifting.* We now recover $g$ from one value by Hensel lifting, with some care in small characteristic. Write $`E_i=(Z-g)^jE^{*}`$ and $j=\varpi j'$, where $\varpi$ is the largest power of the characteristic that divides $j$. Take $x_0\in\Omega$ with $`E^{*}(x_0,g(x_0))\ne 0`$ for all $p$. Give $p$ the point $(a_0,\mathbf{a})$ with $a_0=g(x_0)$, and define $g'$ by $(g(x_0+T)-a_0)^{\varpi}=g'(T^{\varpi})$.

Let $E[u,v]\in\mathcal{R}$ be the coefficient of $T^uZ^v$ in $E_i(x_0+T,\mathbf{a},a_0+Z)$. It has degree at most $d_2$. Keep the terms in which $\varpi$ divides both $u$ and $v$, and write $T,Z$ for $T^{\varpi},Z^{\varpi}$. At the point of $p$, the result is $(Z-g')^{j'}$ times a factor that is nonzero at the origin. Its Hasse derivative of order $j'-1$ in $Z$ has the root $g'$, and its coefficient of $Z$ is $E'=j'E[0,j]$, which is nonzero at the point.

Substitute that root, and let $`g'_s`$ be its coefficients. For $s\ge 1$, the coefficient of $T^s$ is $`E'g'_s`$ plus terms that come from monomials $T^uZ^v$ with $2u+v\ge 2$. Each such term has $v$ earlier coefficients of $g'$, whose indices add to $s-u$. By induction, $`(E')^{2s-1}g'_s`$ agrees on the piece with a polynomial of degree at most $(2s-1)d_2$. Hence

```math
(E')^{2N-1}(g(x)-W_x)^{\varpi}=(E')^{2N-1}\big((a_0-W_x)^{\varpi}+g'((x-x_0)^{\varpi})\big)
```

agrees on the piece with some $`\mathcal{E}_x\in\mathcal{R}`$. Its degree is at most $2Nd_2$, since $\varpi d_3\le d_1d_3\le d_2$, and it vanishes at the point of $p$ if and only if $x\in S(p)$. All the points are also zeros of $E[0,0]$. That polynomial is nonzero, because its Hasse derivative $E[0,j]$ in $a_0$ is.

*Step 3: cutting.* Put $`\mathcal{B}_l=Q^l`$ for $l\le\kappa'$. For larger $l$ put $`\mathcal{B}_l=\Gamma^{l-\kappa'-1}\max(\Gamma Q^{\kappa'},\mathcal{M})`$, which is at least $`\max(\Gamma\mathcal{B}_{l-1},\mathcal{M})`$. We show by induction on $l$ that any set $\mathcal{A}'$ of points of the piece that are $l$ above a prime $\mathfrak{p}$ gives it $l$-mass $`|\mathcal{A}'|/\mathcal{B}_l`$. Mass 1 settles the case $`|\mathcal{A}'|\le\mathcal{B}_l`$. Otherwise there are two points or more, and we look for a polynomial outside $\mathfrak{p}$ to cut with.

Let $l\le\kappa'$. Two of the points differ in some parameter $a_u$, so no $a_u-v$ lies in $\mathfrak{p}$. Cutting at the most frequent value $v\in B$ keeps a share $1/Q$ of the points.

Let $l>\kappa'$, and put $`S'=\{x:\mathcal{E}_x\in\mathfrak{p}\}`$, which lies in $S(p)$ for every point of $\mathcal{A}'$. If $|S'|\le d_0$, then each point is a zero of at least $A-d_0$ other $`\mathcal{E}_x`$, so one of these keeps a share $(A-d_0)/n$.

If instead $|S'|>d_0$, then each $g$ interpolates $W(\mathbf{a})$ on $S'$. So $x\in S(p)$ if and only if $`W'_x(\mathbf{a})=0`$, for fixed polynomials $`W'_x`$ of degree at most $d_3$. The set $`S''=\{x:W'_x\in\mathfrak{p}\}`$ again lies in each $S(p)$. If it equaled one of them, we would have $`|\mathcal{A}'|\le\mathcal{M}\le\mathcal{B}_l`$. So each point is a zero of some $`W'_x\notin\mathfrak{p}`$, and one of these keeps a share $1/n$. Whichever the size of $S'$, the degree divided by the share is at most $\Gamma$, which completes the induction.

Finally, cut the zero ideal by $E[0,0]$ and use (c). A piece has at most $`d_2\mathcal{B}_{\kappa}`$ points. ∎

## 6. Third way: outside values after ordinary folds

The third way asks the prover to say which table it means. Two different fractions of low degree almost never agree at a random point of $F$. So the rows' values at a few such points, the *outside values*, single out one candidate even from a long list. They also tell the verifier what $G$ must be at those points, and with this extra check, short uniform multipliers are enough.

Each point costs one element of $F$ per row, so an *outer level* first folds its $2^R$ rows as usual. The fold is one word over $F$, or $c$ words over $B$. Instead of committing to these, we apply the one-row level to them. In the appendix, for example, 64 rows fold to four words, whose values at eight points take 512 bytes. Multipliers of length $e=8$ then do the job for which the first way takes tens of thousands of symbols.

### From the fold to one row

Fix a basis $\theta$ of $F$ over $B$, and let the $w=c$ rows $U_a$ be the coordinates of the folded word. The verifier computes them from the opened columns. At most $2^l$ linear claims about the fold remain, fixed before they are merged.

Let $\mu$ be a power of 2, and let $e\ge c$. We allow for up to $j_1$ points that pass the test by luck, where $j_1\ge e-1$ is an integer with

```math
\binom{n}{e}Q^{-e}\Big/\binom{j_1+1}{e}\le\frac{1}{|F|}.
```

Let $A\ge\max(N_1,k+2j_1)$. A witness is a table that fits $U$ on $A-j_1$ points, and whose polynomial $\sum\theta_af_a$ meets the claims. The level runs as follows.

1. In the naming phase, the verifier draws $\chi\in(F^{\circ})^{\tau_3}$, and the prover sends the outside values $`\pi_{a,j}=f_a(\chi_j)`$.
2. The protocol $\Pi$ merges the claims with one challenge and runs $\log_2\mu$ sumcheck rounds. The row weights are $y'=\theta$.
3. The late challenge, in a round of its own, is a uniform $`z\in B[X]_{<e}^c`$.
4. The multipliers $\psi$ and the row $G$ are those of the one-row level. The naming equations are $G(\chi_j)=\psi(\chi_j)\cdot\pi_j$.

**Theorem 4 (outside values).** Fix $\epsilon',\epsilon''>0$, and put

```math
\mathcal{L}_1=\mathcal{J}(A,N_1),\qquad\mathcal{L}_2=\mathcal{J}(A-j_1,k_1+2c-2),\qquad\eta=\frac{N_1+c(\delta+e)}{|F^{\circ}|}.
```

The level has the list property with $\mathcal{L}=1$, $\bar{r}=2c-1$, $`\epsilon_{\zeta}=\epsilon''+c\tau_3/|F^{\circ}|`$ and $\epsilon_z=\epsilon'+2/|F|$. The error at $\chi$ is

```math
\eta^{\tau_3}(|F|\mathcal{L}_2)^2+\eta^{\tau_3}(\mathcal{L}_1/\epsilon')^{c+1}/\epsilon''.
```

The protocol $\Pi$ has bad sets of density $l/|F|$ at the merge and $2/|F|$ in each round. Outside them, if its checks hold and $`h_{\varphi}\in\mathcal{C}`$, then the member $\varphi$ of $\Lambda$ is itself a witness. Outside all bad sets, this witness fits all but $j_1$ points of $S(G)$, for each survivor $G$.

*Proof.* We find the one candidate $`\varphi^{*}`$, and show that any other fixed tuple rarely gives a survivor. The prover might still use a different tuple for each $z$, and a count of determinants rules that out.

*The candidate.* A tuple *matches* if it has no pole at any $\chi_j$, and takes the values $\pi_j$ there. Consider the members of $\mathrm{Fr}(c-1,A-j_1)$ that fit with $P/D$ in lowest terms. There are at most $`|F|\mathcal{L}_2`$, and their cross differences have degree below $\eta|F^{\circ}|$. So except with the first term of the error at $\chi$, at most one of them matches, whatever values are sent. This $`\varphi^{*}`$, if it exists, makes up $\Lambda$. Call $\zeta$ bad if some $m(\chi_j)$ is zero, which excludes at most $c\tau_3$ values.

*Other tuples are light.* Fix $\chi$ and $\zeta$ outside these bad sets, any $\pi$, and any $`\varphi\ne\varphi^{*}`$ in $B(X)^c$. We claim that $\varphi$ is *light*, meaning that $\psi\cdot\varphi$ survives with probability at most $1/|F|$. Write $m\varphi=P/D$ in lowest terms, and put $d=\max(\deg D,\deg P-k_1+1)$. There are three cases.

- Let $d\ge c$. Then too many poles must cancel. That $\psi\cdot\varphi$ is a polynomial of degree below $N_1$ is an affine condition on $z$. Read polynomials as binary forms, with $D$ of degree $d$, so that the homogeneous condition is $D\mid z\cdot P$. Since $P$ is nonzero at each root of $D$, the map $z\mapsto z\cdot P$ over $\Omega$ is onto modulo a factor of $D$ of degree $c\le e$. So the condition has rank at least $c$, also over $B$, and it holds with probability at most $Q^{-c}=1/|F|$.
- Let $`d<c`$, and let $\varphi$ fit fewer than $A-j_1$ points. Then more than $j_1$ points with $P\ne DmU$ must pass. Such a point $x$ passes only if $\psi(x)$ annihilates the difference, which fixes a nonzero linear form in $z(x)$. These events have probability $1/Q$ and are $e$-wise independent, so the choice of $j_1$ gives the claim.
- Otherwise $\varphi$ is one of the members considered above. It has no pole at any $\chi_j$, so it misses some $\pi_j$. As $z(\chi_j)$ is uniform in $F^c$, that naming equation holds with probability $1/|F|$.

*Counting determinants.* There are at most $`Q^{ce}\mathcal{L}_1`$ pairs $(z,G)$ that pass at $A$ points. Any $c+1$ of them give a square matrix with rows $(\psi,G)$. Let $`\mathcal{X}_{\zeta}(\chi)`$ count the $(c+1)$-tuples whose determinant is nonzero but vanishes at every $\chi_j$. Its mean is at most $`(Q^{ce}\mathcal{L}_1)^{c+1}\eta^{\tau_3}`$. Call $\zeta$ *rich*, and bad, if $`\mathcal{X}_{\zeta}\ge(Q^{ce}\epsilon')^{c+1}`$. Applying Markov's inequality twice shows that the rich $\zeta$ have density at most $\epsilon''$, except with the second term of the error at $\chi$.

Now suppose that a share above $\epsilon'+1/|F|$ of the $z$ have a survivor $`G\ne\psi\cdot\varphi^{*}`$, and fix one for each. Choose $c$ of these $z$ whose $\psi$ are independent over $B(X)$. Each choice has to avoid a proper subspace, which holds a share of at most $Q^{-e}\le 1/|F|$. The $c$ equations $G=\psi\cdot\varphi$ then define a tuple $`\varphi\ne\varphi^{*}`$. Since it is light, a last choice gives a nonzero determinant if it too avoids a share of at most $1/|F|$. By the naming equations, the matrix has $(\pi_j,-1)$ in its kernel at $\chi_j$. So $\zeta$ is rich.

*The claims.* If $`\sum\theta_a\varphi_a^{*}`$ is not a polynomial of degree below $k$, then its vector of components is nonzero modulo $`F[Y]_{<H}`$. A round folds that vector to zero for at most one challenge, and otherwise we end with $`h_{\varphi^{*}}\notin\mathcal{C}`$. If it is such a polynomial, then $`\varphi^{*}`$ is a table that fits, and a false claim stays false through the merge and the rounds, as in Theorem 1(b).

The last $1/|F|$ in $\epsilon_z$ bounds the probability that $`\psi\cdot\varphi^{*}`$ passes at more than $j_1$ points that $`\varphi^{*}`$ does not fit. If $`h_{\varphi^{*}}\in\mathcal{C}`$, then outside the bad sets of $\Pi$ the tuple $`\varphi^{*}`$ is a table, and since $A\ge k+2j_1$ the solver finds it by unique decoding on $S(G)$. ∎

With padding, raise $k_1$, $N_1$ and $\bar{r}$ as in Section 3, and the proof is unchanged.

For $c=4$ and $|F|=2^{128}$, we [compute](../../code/short-proofs/multilevel-reed-solomon-rows/prices/outside_values.out) that $e=8$ and $\tau_3=8$ or 9 give errors of $2^{-132}$ on the levels that we price, with 14 bits of grinding at $\chi$ and at $z$, and 16 at $\zeta$. The verifier spends $ce$ multiplications on $z$ at each opened point, and $c(e+c)$ at each $\chi_j$.

### From the outer table to the fold

Theorem 4 yields a polynomial that fits the folded word. We still need it to be the fold of a table that fits the outer oracle on nearly the same points.

**With a proximity gap (sketch).** Let $`2\le k<n`$, let $\omega\ge 3$ be an integer with $A-j_1\ge(1+\frac{1}{2\omega})\sqrt{n(k-1)}$, and take any words $W,W'$ over any field. By Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), the following holds for all but $\frac{8}{3}n^2(\omega+\frac{1}{2})^3/(k-1)$ values of $y$. Each polynomial of degree below $k$ that fits $W+yW'$ on $A-j_1$ points is $f+yf'$, for polynomials $f,f'$ of degree below $k$ that fit $W,W'$ there. Apply this fold by fold, in the form for interleaved words that [the page on correlated agreement](johnson-correlated-agreement.md) proves. The outer protocol's errors are then multiplied by $\mathcal{J}(A-j_1,k)$, except in the terms from which early values remove that factor by Proposition 1(i). This suits $|F|=2^{192}$, but with $|F|=2^{128}$ the bound would call for [34 to 52 bits](../../code/short-proofs/multilevel-reed-solomon-rows/prices/level_counts.out) of grinding on our levels.

**With samples.** To avoid that grinding, we again ask the prover for values. Right after the oracle, the verifier draws $\tau_4$ independent uniform *samples* in $F^{l_0}$. The prover evaluates the table's multilinear extension, in $l_0$ variables, at each of them. Of these variables, $R$ index the row, with missing rows zero, and the others index the coefficients of a row, padded with zeros. The $R\ge 1$ folds then halve the number of rows, each fixing one variable to a challenge. Before a fold, the prover sends each value's slope in that variable, so that the verifier can move the values to the challenge.

Fix $A_1$, $1\le j_2\le n$ and $1\le j_3\le|F|$. A table over $F$ is *alive* at stage $i$ if it has the current values, and fits the $i$ times folded oracle on $A_1+ij_2$ points. The threshold rises because a fold may gain some points by luck.

**Lemma 4 (sampled folds).** Put

```math
\eta_1=\big(|F|\mathcal{J}(A_1,k)/j_3\big)^3(l_0/|F|)^{\tau_4},\qquad\eta_2=\sum_{i=1}^{R}\eta_1^{1/i}.
```

There are bad sets, of density $\eta_1+\eta_2$ at the samples and $(n/j_2+j_3)/|F|+\eta_2$ at each fold, outside which the following holds. At most one table is alive at stage 0. A table alive at stage $i\ge 1$ is the fold of the one alive at stage $i-1$, which fits all but $j_2$ of the points that the fold fits.

*Proof.* Except with probability $\eta_1$, no two tables that fit on $A_1$ points share all their values. This settles stage 0.

Suppose that more than $n/j_2+j_3$ challenges of fold $i$ have a living table that breaks the claim, and choose one for each. The line through two chosen tables, as a function of the challenge, is a table with the values of stage $i-1$. Either it is the one alive there, which is unique by induction, or it fits too few points. In both cases, a chosen table on the line fits more than $j_2$ points that the line does not, and each such point serves only one challenge. So a line holds at most $n/j_2$ chosen tables, and at least $j_3^3$ ordered triples are not collinear. In each of these, the third table differs from the line through the other two by a nonzero *defect* that vanishes at every sample.

There are at most $|F|\mathcal{J}(A_1,k)$ pairs of a challenge and a table that fits the resulting fold on $A_1$ points. By Markov's inequality, $j_3^3$ triples of them have such a defect with probability at most $\eta_1$. This event depends only on the samples and the $i-1$ earlier challenges, so we spread it over those $i$ rounds. Call the $a$-th of them bad if it lifts the event's conditional probability from at most $\eta_1^{(i-a+1)/i}$ to at least $\eta_1^{(i-a)/i}$. That has probability at most $\eta_1^{1/i}$. ∎

*Coded samples.* For speed, level 0 may fix two coordinates of sample $j$, among those that index a position within a row, to $(x_j,x_j^2+x_j)$ for distinct $x_j\in B$. Substituting $(x,x^2+x)$ into a nonzero multilinear polynomial leaves a nonzero polynomial of degree at most 3 in $x$. So $\tau+3$ such samples serve as $\tau$ uniform ones, here and in Proposition 1(i).

### The whole level

A level now runs in this order: the oracle; the samples and their values; the outer protocol, whose rounds over the rows are the folds; $\chi$ and $\pi$; the merge and the remaining rounds; $h$; $\zeta$; $z$. Below level 0, the outer protocol begins with the points and $\gamma$ of the level above.

**Corollary 1 (the tower).** Read the outer protocol, with its folds, as a $\Pi$ with $\mu=1$ whose set $\mathcal{C}$ is given by the linear claims, and suppose that it is sound for all tables. Let the folded values at the samples join those claims, and let $A-j_1\ge A_1+Rj_2$ and $A_1-Rj_2\ge k$. Then Theorem 1(a) to (c) hold with $\Theta=A-1$ and no list factor. The errors are $\eta_1+\eta_2$ at the samples; the outer protocol's own in each of its rounds, plus $(n/j_2+j_3)/|F|+\eta_2$ in a fold; that of Theorem 4 at $\chi$; $l/|F|$ at the merge and $2/|F|$ in each remaining round; $\epsilon''+(c\tau_3+H+\bar{r}-1)/|F^{\circ}|$ at $\zeta$; and $\epsilon'+2/|F|$ at $z$.

*Proof.* Use the outer protocol's bad sets for the table alive at stage 0. That table fits at least $k$ points, so it lies over the field of the rows and its missing rows are zero. A witness of Theorem 4 is alive at stage $R$. It is therefore the fold of that table, whose claim is then true. To extract, decode the rows on the points that the witness fits, where they have at most $Rj_2$ errors. ∎

**Plain hand-down.** The same argument covers ordinary folds, the baseline of our cost model. Skip the steps from $\chi$ to $z$, and let the cells, in $F$ or in $B$, hold the fold itself. It is valid if it meets the claims and the folded values, and fits more than $\Theta=A_1+Rj_2-1$ points. Keep $A_1-Rj_2\ge k$, and give spare cells the weight zero, so that the cells spell a polynomial of degree below $k$. A valid fold is then alive at stage $R$, and the proof goes on as before. If the cells lie in $F$, the next table is over $F$ from the start.

**Packing.** Below a one-row level the cells lie in $B$. If the next level folds, it can read $c$ of its rows $f_1,\ldots,f_c$ as one row $\hat{f}=\sum\theta_af_a$ over $F$, which we call *packing*. The oracle is unchanged. Since $\mathcal{D}\subseteq B$, a polynomial over $F$ fits the packed word at $x$ exactly when its $c$ coordinate polynomials fit their words there, so tables over $F$ and over $B$ correspond one to one. For $c=4$ packing saves two folds and costs $c-1$ elements of $F$.

Let $`(\theta^{*}_a)`$ be the basis dual to $\theta$ under the trace to $B$. Index a cell by $a$ and by the place $I$ of its packed element, so that $`f_{a,I}=\sum_{j<c}(\theta^{*}_a\hat{f}_I)^{Q^j}`$. After $\gamma$, the merged claim $`\sum y_{a,I}f_{a,I}=v`$ then reads

```math
\sum_{j<c}v_j^{Q^j}=v,\qquad v_j=\sum_I\hat{y}_{j,I}\hat{f}_I,\qquad\hat{y}_{j,I}=\sum_a\theta^{*}_a\,y_{a,I}^{Q^{c-j}}.
```

The prover sends $v_1,\ldots,v_{c-1}$, which fix $v_0$. The verifier draws $\gamma'\in F$, and the rounds go on with the weights $`\sum_j\gamma'^{\,j}\hat{y}_{j,I}`$ and the value $`\sum_j\gamma'^{\,j}v_j`$.

**Lemma (packing).** Call a table over $F$ a witness if its coordinates are valid cells. With this step, $\Pi^{+}$ is sound for all tables over $F$, with the errors of Theorem 1(b) and $(c-1)/|F|$ at $\gamma'$. So Corollary 1 and plain hand-down hold for the packed table.

*Proof.* Fix a table whose cells are invalid. Outside the first bad set of Theorem 1(b), the merged claim is false. The true values of the $v_j$ satisfy the displayed identity with the true value of $v$, so some value sent, or the $v_0$ that they fix, is false. The errors are the coefficients of a nonzero polynomial of degree below $c$ in $\gamma'$, and the sumcheck rounds preserve a false sum as before. Deferred terms do not read the cells, and join the sum after $\gamma'$. Corollary 1 asks only that the outer protocol be sound for all tables over the field of the rows. ∎

Let $c$ be a power of 2, and let $a$ be $\log_2c$ bits of the cell's index. A weight that is a product over bits then gives $c$ such products, its conjugates, so an equation costs the verifier $c$ times as much. The tests at points cost no more than before, because their factors lie in $B$ and conjugation fixes them. [Diamond and Posen](https://eprint.iacr.org/2024/504) give a related reduction for binary towers.

## 7. Non-interactive proofs and hiding

### In the random-oracle model

Merkle trees and Fiat–Shamir make a tower non-interactive. Let the random oracle answer with an $\mathsf{L}$-bit *label*, and as many more bits as a challenge needs. There are four kinds of query, each with its tag:

- (leaf, tree, column);
- (node, tree, depth, two labels);
- (init, parameters), which lists all fields, protocols, shapes, counts, point sets, bases, $\sigma$, $X_j$, cell layouts and grinding;
- (chain, $i$, previous label, message, nonce), where a message holds at most one Merkle root.

The labels inside a query are its *pointers*, and there are at most two. Each round takes one chain query, and no challenge is reused. The answer in round $i$ decodes either to failure or, with probability at most $`2^{-\mathsf{g}_i}`$, to a uniform challenge.

The statement must be part of a message that precedes the first challenge of the outermost $\Pi$. A field element may be left out of a message if a check determines it from earlier challenges and the rest of that message. Tree shapes are fixed, and the relation does not call the oracle.

**Theorem 5 (non-interactive towers).** Let a tower of Section 3 or 6 have error $\epsilon^{(i)}$ in round $i$, and let the adversary and the verifier together make $\mathcal{Q}$ queries. An extractor that reads the list of queries finds a witness for an accepted proof, except with probability at most

```math
\mathcal{Q}\max_i2^{-\mathsf{g}_i}\epsilon^{(i)}+\frac{3\mathcal{Q}^2}{2^{\mathsf{L}+1}}.
```

*Proof.* We follow Theorem 5 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md), which has one tree. A *clash* is a new label that equals a label or pointer of an earlier query, and the second term bounds its probability. Before a clash, a Merkle root and the list of queries define an oracle by descent, with zero columns where descent fails.

A chain query is *rooted* if it points to the init query, or to a rooted query of the previous round whose answer decodes. It defines a prefix, in which each oracle is read at the time of the query that holds its Merkle root. For the last bad set, take the accepted tuples of points if their probability is at most $q(\Theta)$, and otherwise none. After deferred checks, use the bad sets of Theorem 1(b) instead. The prefix is fixed before the answer is drawn, so the first term bounds the probability of a bad challenge.

Suppose that neither event happens. Then a query whose label is a pointer of another was made first. So the verifier's chain is rooted, the opened columns are those of the prefix, and Theorem 1(c) applies. ∎

Besides looking up the trees, evaluating and interpolating, the extractor solves linear systems. For Lemma 1 it takes $A$ points of $S(G)$, which give fewer than $wA$ equations in the $d+1$ coefficients of $D$. That costs at most $2^{41}$ multiplications at the prototype's level 0 in the appendix. In Section 6 it decodes uniquely. The prototype of Section 8 hashes in the format of the history proof, which Theorem 5 does not cover.

**Binding.** For the opening of a linear claim, extraction alone says little, since linear algebra finds a table for any claim that some table meets. What matters is which table the extractor finds, and the proof of Theorem 5 limits it. Let the commitment be the Merkle root of level 0, with the messages and nonces of its naming phase or its samples. Let the claims come later, and let $\mathcal{Q}$ count the verifiers of all openings. Except with the probability in the theorem, accepted openings of one commitment share the oracle, and with it the list $\Lambda$ or the table alive at stage 0.

After samples, or a naming phase that leaves $\mathcal{L}=1$, their claims are true of one table. After early values, they are true of tables in $\mathrm{Rd}(\Lambda)$ that agree on the weighted cells. With no naming phase, as at the prototype's level 0, each claim is true of one of at most $\mathcal{L}$ tables, and the prover can choose among them. An oracle that follows one table on a random half of the points and another on the rest then opens to either after about $2^{t+\mathsf{g}}$ queries, where $\mathsf{g}$ is the grinding at the points.

### Hiding

Does the new level reveal more than an ordinary fold would? The third way does not, since it works on the fold alone. The other two also use the response $z\cdot f$, which we can mask with two random rows.

Let the rounds over the rows come first. The *plain view* of level 0 holds its messages up to the last of these rounds, the fold $`\sum y'_if_i`$, and the $t$ opened columns. It leaves out the hashes and values of $z\cdot f$ that the supplement's levels send.

**Proposition 2 (hiding from an honest verifier).** Suppose that, for fixed challenges, the distribution of the plain view depends only on the statement. Then so does that of the whole view, even with the lower oracles included in full.

This holds for Section 6 as it stands. For Sections 4 and 5, and the supplement's test with one repetition over $B$, let $r\le k-t$, and add two uniform rows that have $y'=0$ and take no part in the sumcheck or the early values. The supplement's product multipliers arrange the rows in a grid, and there the two new rows must differ in both coordinates, with zero rows in any places left over. The soundness bounds count the new rows in $w$. The prover stops unless their multipliers $z',z''$ are coprime and $\max(\deg z',\deg z'')=r$.

*Proof.* Challenges do not depend on messages. The $\pi_j$, the later rounds, $h$ and $M\cdot f$ are functions of the fold, and in Section 6 so is $G$. Elsewhere, the rest is a function of these, the columns and $g=z\cdot f$.

Fix the old rows, and call the new ones $f',f''$. The map $(f',f'')\mapsto z'f'+z''f''$ has kernel $`\{(z''P,-z'P):\deg P<k-r\}`$. So it is onto $`B[X]_{<N}`$, and $P$ is still free at $t$ points. Hence $g$ and the new opened values are uniform subject to the $t$ point tests, which otherwise read only the plain view. ∎

Whether the prover stops depends only on the challenges, and it restarts with fresh random rows. For uniform $z$ it stops with probability at most $2/Q$, by a union bound over common factors. For products it is at most $8/Q$, since two products, read as binary forms, share a root only if one of four pairs of independent factors does. For seeds, let $\rho\ge 2$ and $r\ge 1$, let the $X_j$ have no common factor and largest degree $r$, and let the new rows have the numbers $w+1$ and $w+2$. Then it stops with probability at most $r(2w+3)/Q$. Read $z'$ and $z''$ as binary forms of degree $r$. The prover stops exactly when their resultant vanishes, and that is a polynomial of degree at most $r(w+1)+r(w+2)$ in the seeds. It is nonzero: over $\Omega$ the coefficients $\xi_j\alpha_j^{w}$ and $\xi_j\alpha_j^{w+1}$ take any nonzero values, the forms $X_j$ have no common root, and so for a given $z'\ne 0$ a general $z''$ avoids its finitely many roots. The Schwartz–Zippel lemma gives the bound.

Proposition 2 is a reduction. Whether the plain view hides depends on the outer protocol and its masks, and for sampled folds with their samples and slopes it is an open question here. Since the lower oracles add nothing to that view, we conjecture that only the first Merkle tree needs salted leaves.

## 8. What it costs

### The prototype

[The prototype](../../code/short-proofs/multilevel-reed-solomon-rows/prototype) is [our history proof](../sets/pruned-epoch-nonspend.md) with its commitment replaced. It commits to 1.7 million symbols of 64 bits, with $c=3$, and hashes with BLAKE3. It has two levels, which use seeds, Lemma 1(b) at level 0, and all three variants of Proposition 1: one early value, powers of $\gamma$, and deferred sums for $h$ and for the opened columns. We compare it with the history proof's folds, which rely on a proximity gap and end in an ordinary fold. All shapes are sized for an error of $2^{-140}$ per round with ideal challenges.

This proof is meant to be verified inside a circuit, so we count the verifier's hash calls and the auxiliary 64-bit words that its arithmetic takes. The circuit has room for 27 such words beside each call, and in every row below the calls alone set its size. The *tuned* shapes come from [a search](../../code/short-proofs/multilevel-reed-solomon-rows/prototype/shapes.py) for the fewest calls, within the encoded bytes per row and the grinding of the first line. [Sizes and counts](../../code/short-proofs/multilevel-reed-solomon-rows/prototype/calls.out) leave out four calls for a toy public digest. [Times](../../code/short-proofs/multilevel-reed-solomon-rows/prototype/times.out) are medians for the whole prover, on one core of a Xeon Platinum 8488C, with 8% and all of the table in use.

| Rows | Commitment | Proof, kB | Hash calls | Words | Prover, s |
| --- | --- | --: | --: | --: | --: |
| 4,096 | Folds | 130.0 | 2,212 | 25,801 | 0.13, 1.2 |
| | Folds, tuned | 126.0 | 2,152 | 25,247 | 0.12, 1.2 |
| | Seeds, as in the appendix | 107.1 | 1,862 | 26,756 | 0.13, 1.2 |
| | Seeds, tuned | 106.3 | 1,841 | 26,424 | 0.13, 1.2 |
| 16,384 | Folds, tuned | 146.5 | 2,482 | 27,524 | |
| | Seeds, tuned | 128.9 | 2,216 | 29,165 | |

Seeds remove one level of Merkle openings, and pay with a longer row in the clear and 4 to 6% more words. At five loads, from an empty table to a full one, their proving times lie between 17% below and 10% above those of folds. The verifier [refuses](../../code/short-proofs/multilevel-reed-solomon-rows/prototype/calls.out) fifteen planted faults in the commitment, 51 false statements and witnesses, and a flipped bit in every fifth word of a proof.

Unlike the towers of the cost model below, neither commitment ends in the polynomial-multiplier test, and folds would gain more from it. At 4,096 rows it would cut the last level of tuned folds from 26 columns to 16. We [estimate](../../code/short-proofs/multilevel-reed-solomon-rows/prototype/last_level.out) that it would take 10 kB and 140 calls off tuned folds, and 5 kB and 60 calls off tuned seeds. Seeds would then save 12% of the bytes and 11% of the calls, in place of 16% and 14%. At 16,384 rows they would save 8% and 6%, in place of 12% and 11%.

### The cost model

To compare all three ways, we model opening proofs with $|B|=2^{32}$, $|F|=2^{128}$ and 32-byte digests. Each round is sized for an error of $2^{-132}$ after at most 24 bits of grinding, which gives 127 bits by Theorem 5. A case fixes the table's size and the prover's time, and [a search](../../code/short-proofs/multilevel-reed-solomon-rows/prices/optimiser.cpp) looks for the smallest tower of each kind, with noise of about 1.5%. We then [recount](../../code/short-proofs/multilevel-reed-solomon-rows/prices/tower_count.py) each tower's bytes and round errors, though not the errors of all its sumcheck and merging rounds.

The model's time is mostly encoding and hashing, at 0.125 ns per symbol and level of the transform and 14 ns per hash call. We [timed](../../code/short-proofs/multilevel-reed-solomon-rows/prototype/commit_time.cpp) the history proof's kernels on nine tables. On the three largest, of rate about $1/8$, the model is within 2% of the measured time, and on the smaller tables and lower rates it is 24 to 35% above. It charges 25 ns for a try at grinding, against 9 measured. The constants for the new operations are estimates. [Another pair](../../code/short-proofs/multilevel-reed-solomon-rows/prices/other_fit.out) of constants, 0.085 and 24 ns, fits the large tables as well, and moves the savings of outside values by up to 1.6 percentage points in seven cases.

We [compute](../../code/short-proofs/multilevel-reed-solomon-rows/prices/savings.out) the following sizes, in kB. Folds use Lemma 4 and plain hand-down, and outside values use Corollary 1 with packing. Seeds pack rows in pairs, so that $c=2$. Long multipliers use the products of [the supplement](multilevel-reed-solomon-johnson.md) in cases 5, 6 and 8.

| Case | Table, bits | Prover, s | Folds | Long multipliers | Seeds | Outside values |
| --- | --- | --: | --: | --: | --: | --: |
| 1 | $2^{23}$ | 0.1 | 34.7 | 33.2 | 34.7 | 33.7 |
| 2 | $2^{24}$ | 0.3 | 39.7 | 34.8 | 36.3 | 35.3 |
| 3 | $2^{24}$ | 3 | 33.0 | 29.4 | 30.5 | 30.0 |
| 4 | $2^{26.6}$ | 0.28 | 70.7 | 58.4 | 62.9 | 58.5 |
| 5 | $2^{29.6}$ | 0.4 | 186.1 | 155.9 | 166.3 | 167.9 |
| 6 | $2^{29.6}$ | 1.09 | 111.4 | 93.2 | 100.3 | 92.7 |
| 7 | $2^{29.6}$ | 4 | 83.9 | 70.1 | 74.9 | 70.8 |
| 8 | $2^{31.6}$ | 4 | 133.8 | 109.1 | 117.9 | 109.1 |
| 9 | $2^{31.6}$ | 16 | 98.1 | 79.7 | 86.5 | 79.8 |
| Saving | | | | 4 to 19% | 0 to 12% | 3 to 19% |

Outside values come within 1 kB of long multipliers in every case except case 5, where the prover's time is shortest relative to its table. Their verifier's work is also much smaller. In case 6 it expands 0.02 MB of challenges, not 2.2 MB. Pricing a product at 1 ns, a byte of challenge at 0.6 ns and a hash call at 60 ns, we [estimate](../../code/short-proofs/multilevel-reed-solomon-rows/prices/parameter_towers.out) its running time at 0.3 ms, compared with 7 ms. The estimates for seeds and folds are 0.5 ms and 0.7 ms.

Every tower in the table ends in the polynomial-multiplier test, over $B$. In case 1, the best tower that the search finds for folds or for seeds is that last level alone. If each tower may instead end in [the projected-quotient test](projected-quotient-testing.md), the savings are 0 to 18%, 0 to 12% and 0 to 18%, and case 1 is a single level of 29.7 kB. Case 5 is sensitive to the estimated constants. With that last level, [doubling them](../../code/short-proofs/multilevel-reed-solomon-rows/prices/sizes.out) adds 5 to 7% to all three ways there, against under 3% for outside values in case 6.

A small masked proof gains about as much as case 3. With random rows and salted leaves at level 0, $15\cdot 2^{20}$ bits and 2.7 s, [its opening](../../code/short-proofs/multilevel-reed-solomon-rows/prices/sizes.out) takes 35.7 kB with folds, 32.6 kB with outside values, and 29.3 kB with the supplement's Theorem 6. These sizes come without a proof of hiding. The first two use sampled folds, for which Section 7 leaves it open, and all three salt only the first tree, which Section 7 conjectures to be enough.

One could instead keep the folds and improve the radius. Put into Lemma 4, the radius of Theorem 1.1 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), which needs large characteristic, would save [an estimated](../../code/short-proofs/multilevel-reed-solomon-rows/prices/savings.out) 0 to 6% in our model. *Folded Reed–Solomon codes*, which group several points into one position, have better proximity gaps, as [Goyal and Guruswami](https://eprint.iacr.org/2025/2054) show, and [Li et al.](https://eprint.iacr.org/2026/2133) build a proof on them. With our own estimate of their radius, they give no saving in our model at these sizes.

Our baseline of folds comes from the same search for size, and takes 111.4 kB in case 6. For scale, and at other parameters, [Novakovic and Angeris](https://eprint.iacr.org/2025/1187) report 255 KiB for Ligerito on $2^{29}$ bits at 100-bit security, with a rate of 1/4 chosen for simplicity.

## 9. Uses, limits, Lean and related work

**Uses.** Theorems 1(a) and 4 underlie several of our [shorter proofs](shorter-proofs-priced.md). These include a [block proof for the flat design](flat-block-proof.md), which has no recursion, and [smaller proofs for the recursive design](folded-row-per-level.md), whose proofs anyone can merge. The block proofs of [the logged design](../systems/logged-design.md), an extension of the flat one, also rest on them. [The tower design](../systems/tower-specification.md), which stacks four fixed kinds of proof, uses only plain hand-down, after Lemma 4 or a proximity gap. [The page on folded towers](folded-tower-openings.md) treats its levels.

**Limits.** Level 0 holds one table. Its Merkle root binds the prover to that table only together with a naming phase or samples (Section 7), and Proposition 2 covers one opening. The extractor needs all the oracles and the last clear table. For a single level, Theorem 2 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md) can extract from a subset of the columns, and whether that works across levels is open. A circuit that runs the verifier puts the hash inside a relation, which is outside Theorem 5.

**Lean.** [The Lean proofs](../../lean/short-proofs/multilevel-reed-solomon-rows) cover Lemmas 1 to 4 and Theorems 1 to 4, for uniform challenges and without running times. In Theorem 1 the solver is a given map that must succeed on every survivor, the late challenge has its own round, and the equations are data that imply the tests. Part (c) is checked as a composition down to a clear table. Theorem 4 is checked without padding, with the oracle, the relation and the claim protocol fixed before $\chi$, and a solver that is only shown to exist. Theorems 2 and 4 have no instance at concrete parameters, whereas $`(*)`$ and the seeds' error are checked at nine sets.

Propositions 1 and 2, coded samples, Corollary 1 and Theorem 5 are checked in part, and the folder's README gives each name and scope. Plain hand-down after folds, packing, the succinct layout and the modeled towers are outside Lean.

One kind of tower is assembled from end to end: two one-row levels and a clear table. `built_opening` gives one such tower at the prototype's parameters, for the opening of a linear claim with product weights. Its multipliers come from seeds, and each $\zeta$ is drawn from all of $F$ outside $B$. As in the prototype, the points are drawn one per part from $t$ equal parts. Its equations are equivalent to the checks, the tests at the points and the early value. The oracle that is read off under the first root fixes at most 209 tables, and an accepted claim is true of one of them, except with probability $2^{-140}\mathcal{Q}$ plus the term for clashes. This holds for any format that meets the grinding bound. The interactive tower is also complete for tables of the form that its columns encode, with one oracle for all true claims. These are theorems about the protocol rather than the code; the tower has the packed rows of Lemma 1(b) at both levels, whereas the prototype has them only at level 0.

**Related work.** Our levels recurse as in Section 6 of Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) extract by correcting erasures. Early values remove list factors in STIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) (Lemma 4.5), and in Lemma 8.1 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056).

The masses in the proof of Lemma 3 are Bézout's inequality by way of Hilbert functions, comparable to Lemma A.3 of that last paper. Theorem 4 and Lemma 4 count as DEEP-FRI does, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) (Lemma 4.6). The bound on $\mathcal{J}$ is the shortening argument used by [Jo](https://eprint.iacr.org/2026/1432) and [Chojecki](https://eprint.iacr.org/2026/1463).

Several of our steps have counterparts with scalars. [Zhang et al.](https://eprint.iacr.org/2026/1561) send outside values of every row in LiftWHIR, and [Guo et al.](https://eprint.iacr.org/2024/1595) send them before each fold in DeepFold. [Abdugafarov et al.](https://eprint.iacr.org/2026/855) put the test and the claim in one row in Zinc+ (Remark 2.15), and [Nguyen, O'Rourke and Zhang](https://eprint.iacr.org/2026/156) lift identities to polynomials in Hachi.

Scalars need the large field because proximity gaps are stated with an error of at least one over the field's size. That is so for those of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), and of Jo, both [for interleaved codes](https://eprint.iacr.org/2026/891) and [beyond the Johnson radius](https://eprint.iacr.org/2026/1432). Our [projected-quotient test](projected-quotient-testing.md) (Theorems 1G, 2 and 3 of that page) is another route to one small-field row, with the outcome of Theorem 1(a). It works beyond the Johnson radius, and sends $k-1$ symbols after an answer that takes $0.7k$ to $0.9k$ in its example.

## Appendix. Parameter sets

The prototype's two levels have 64-bit rows, and $A=\Theta+1$ throughout. Level 1 sends one early value, with [error](../../code/short-proofs/multilevel-reed-solomon-rows/prototype/calls.out) $2^{-164}$, and hands down its row in the clear. Grinding is in bits, at the points.

| Level | $w$ | $k$ | $n$ | $t$ | Grinding | $\Theta$ | $\mu$ | $\rho$ | $e$ | $N_1$ | $\mathcal{L}$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 32 | 53248 | 2818048 | 43 | 20 | 407253 | 512 | 12 | 353 | 55296 | 209 |
| 1 | 54 | 1024 | 475136 | 29 | 18 | 25728 | 16 | 8 | 8 | 1079 | 94 |

Next are the modeled towers of case 6, whose bytes [the script's output](../../code/short-proofs/multilevel-reed-solomon-rows/prices/parameter_towers.out) itemizes, with Merkle paths at their mean length. Here $w$ counts rows before any fold. The first figure for grinding is at the points. A single further figure is at the samples and folds, and a pair is at the sumcheck rounds and at $\zeta$.

Level 0 codes its samples or early values, and so sends three more. Long multipliers and seeds draw $z$ with $\zeta$. In all four towers the spare cells have weight zero. Seeds have 64-bit rows and $e=\rho$. In a last level, $e$ and $\rho$ are those of Theorem 1G on polynomial multipliers.

| Level | $w$ | $k$ | $n$ | $t$ | Grinding | $\Theta$ | $\mu$ | Other | Bytes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Folds, 0 | 91 | 276555 | 2392064 | 73 | 20; 15 | 825879 | | $\tau_4=10$ | 61504 |
| 1 | 56 | 20597 | 946176 | 42 | 18; 15 | 144170 | | $\tau_4=7$ | 28407 |
| last | 118 | 704 | 180224 | 16 | 18 | 1291 | 32 | $e=172$, $\rho=311$ | 21477 |
| Long multipliers, 0 | 64 | 395264 | 3334144 | 74 | 21; 13, 20 | 1178795 | 2048 | products, $e=59911$, $\nu_0=14$ | 57258 |
| 1 | 45 | 10496 | 856064 | 38 | 18; 12, 18 | 107004 | 256 | $e=1563$, $\nu_0=10$ | 24567 |
| last | 59 | 224 | 212992 | 13 | 18 | 488 | 16 | $e=69$, $\rho=136$ | 11371 |
| Seeds, 0 | 32 | 401408 | 3424256 | 76 | 20; 12, 18 | 1232938 | 8192 | $\rho=7$, $\omega=21$, $d_1=61$, $d_2=306362$ | 56432 |
| 1 | 22 | 19456 | 946176 | 42 | 20; 12, 17 | 149012 | 512 | $\rho=6$, $\omega=11$, $d_1=80$, $d_2=116758$ | 26809 |
| last | 81 | 512 | 131072 | 16 | 18 | 938 | 32 | $e=127$, $\rho=229$ | 17062 |
| Outside values, 0 | 64 | 397312 | 3334144 | 74 | 21; 15 | 1178795 | 4096 | $\tau_4=9$, $j_1=54$, $j_2=3999$, $j_3=101$ | 57528 |
| 1 | 32 | 13568 | 1179648 | 36 | 18; 15 | 131363 | 256 | $\tau_4=6$, $j_1=21$, $j_2=1185$, $j_3=406$ | 23090 |
| last | 58 | 256 | 157696 | 14 | 16 | 505 | 16 | $e=75$, $\rho=146$ | 12040 |
