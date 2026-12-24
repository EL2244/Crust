# A 38% shorter block proof, from one small-field row per level

[The flat design](../systems/flat-design.md) is a shielded ledger with no recursion. Each payment comes with a hash-based *wallet proof* of a few hundred kilobytes, of which only a few digests stay on chain. A *block proof* then shows that valid wallet proofs lie behind all the digests in a block. The block proof stays on chain too, and this page shortens it.

We start from protocol J, the block proof of *set W*, the design's parameters for quantum attackers (Section S16 of [their supplement](../quantum-proofs/quantum-ledger-reductions-set.md)). Nine tenths of J is the *opening* of a polynomial commitment. We rebuild that opening from three Reed–Solomon tests in these notes, and call the result protocol R. For a full block of 910 payments the proof falls from 173 kB to 108 kB, at the same error per round and the same modeled prover time. For 75 payments it falls from 116 kB to 72 kB. Against a sketched retuning of J on a sharper published count, the saving is 29 to 30% (Section 4). Theorem R shows that the new proof can replace the old one in the ledger's safety theorems, classical and quantum, with its hash modeled as a random oracle.

## The idea

The prover arranges its data as a *table* whose rows are polynomials of degree below $k$. It evaluates the rows at $\ell$ points, and commits to the resulting *columns* in a Merkle tree. The verifier wants to check one linear claim about the table. Sumcheck rounds *fold* the rows into a random combination $f$, and leave a claim about $f$ alone. This row is still too long to send, so the prover cuts it into a smaller table and commits again. The verifier opens some columns of the old table, to test that the new one really holds the fold. Each such stage is a *level*.

On a full block J has five levels, and their 166 columns and Merkle paths take [146 of its 173 kB](../../code/short-proofs/flat-block-proof/figures.py). Tables with more rows would shrink faster, but every column would be longer. R has three ways around that trade.

**Hand down a trace.** The folded row has coefficients in the field of the challenges, $F=\mathrm{GF}(2^{128})$, although the evaluation points lie in the subfield $B=\mathrm{GF}(2^{32})$. The trace $\mathrm{Tr}:F\to B$ adds up an element's four conjugates. Applied to each coefficient, it leaves a polynomial of a quarter of the size. With a suitable multiplier, it also keeps the claim.

Take the simplest claim, a value $f(\zeta)$ at a random $\zeta\in F$. Choose a short polynomial $\Lambda$ that is 1 at $\zeta$ and 0 at its other three conjugates, and put $G=\mathrm{Tr}(\Lambda f)$. At $\zeta$, three of the trace's four terms vanish, so $G(\zeta)=f(\zeta)$. At a point $x$ of $B$ we have $G(x)=\mathrm{Tr}(\Lambda(x)f(x))$, which the verifier can compute from an opened column. So the prover can commit to $G$ in place of $f$. We also give $\Lambda$ a random part, so that a cheater cannot hide errors in the three quarters that the trace discards. This step comes from [the page on one small-field row per level](multilevel-reed-solomon-rows.md).

**Keep the challenges short.** Unless a challenge is unlucky, a cheater passes the test on fewer than $A$ of the $\ell$ columns, for a threshold $A$ called the *agreement*. So each opened column is worth $\log_2(\ell/A)$ bits. On their large tables, both protocols take $A$ just above the Johnson bound $\sqrt{k\ell}$. There the published bound that J uses allows so many unlucky folding challenges that J draws them from $\mathrm{GF}(2^{256})$. R instead asks for the table's values at a few random points, which single out one table, and [carries those values through the folds](folded-tower-openings.md). At our sizes that leaves at most a few thousand unlucky challenges per fold. So 128-bit challenges suffice, with a little *grinding*: a proof of work of $\mathsf{g}$ bits before a challenge, which divides its error per hash query by $2^{\mathsf{g}}$.

With these two steps, a level with 256-byte columns shrinks the table about 60-fold. In J such a level shrinks it eightfold.

**End far below the Johnson bound.** After one or two levels the rows are short enough to encode at a very low rate, and the prover can afford to send one polynomial of a row's length. That suits [the projected-quotient test](projected-quotient-testing.md), which checks values of random combinations of the rows at points of a larger field through a short projection of their quotients. Here it needs agreement on only about $2k$ columns. Each column is then worth 9.4 bits, where the Johnson bound would give 5.2.

Here is the whole opening for 910 payments, at an error of $2^{-134}$ per round. The rest of the proof, the *front*, adds 15.9 kB.

| | Level 0 | Level 1 | Last level |
|---|--:|--:|--:|
| Size of the table | 533 MB | 8.7 MB | 152 kB |
| Rows | 16 | 16 | 22 |
| Row length $k$ | 2,080,768 | 33,792 | 432 |
| Columns $\ell$ | 30,539,776 | 7,667,712 | 603,648 |
| Agreement $A$ | 8,105,068 | 540,067 | 884 |
| Bits per opened column | 1.9 | 3.8 | 9.4 |
| Columns opened | 58 | 29 | 12 |
| Bits of grinding before them | 23 | 23 | 21 |
| [Share of the proof](../../code/short-proofs/flat-block-proof/figures.out) | 52.5 kB | 25.5 kB | 14.0 kB |

## 1. Protocol R

A wallet proof's *record* is its type, statement, digests and challenges, and its *body* is everything else. The block proof shows that every record in a list has a body that passes the tests Check and Tie of [the flat ledger](../systems/flat-ledger-theorems.md), which are mostly Keccak calls. Each payment fills a *slot*, and its *type* fixes its calls and constraints. The prover commits to the inputs of the calls, and sumcheck reduces all the constraints to one linear claim on the committed bits. That reduction is steps 1 to 6 in Section S2 of [the ledger's supplement](../systems/flat-ledger-theorems-details.md). We keep it, and replace steps 0, 7 and 8.

Fiat–Shamir is as in Section S2, with a random oracle $G'$. An arrow → marks a round of challenges, derived from a state that chains all earlier messages. Every query is tagged with its place in the proof, by rule (Pl) of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md). A public *level list*, hashed at step 0, has an *entry* for each size of block. It fixes all parameters, grinding bits, evaluation points, bases and layouts, and the rule for nonces.

**Notation.** Put $q=|F|$ and $Q=|B|$. The set $F^{\circ}=F\setminus\mathrm{GF}(2^{64})$ holds the elements whose conjugates $z,z^Q,z^{Q^2},z^{Q^3}$ are distinct. We write polynomials in the basis $X_I=\prod_b s_b^{I_b}$, where the $I_b$ are the bits of $I$, $s_0=X$ and $`s_{b+1}=s_b^2+s_b`$. In formulas, $R$ is the number of folds at a level. A table $\varphi$ has $w\le 2^R$ rows over $F$, padded with zero rows, of degree below $k=\mu H$, where $\mu=2^{\nu}$. The polynomial $`\sigma=s_{\nu}`$ has degree $\mu$, so every row splits as

```math
f=\sum_{u<\mu}X_u\,f_u(\sigma),
```

with *components* $f_u$ of degree below $H$. The multilinear extension $\tilde\varphi$ of the table's coefficients has $l=R+\nu+\lceil\log_2H\rceil$ variables, and $\mathrm{eq}$ gives the usual multilinear weights. The committed column at $x$ is $U(x)$, and $\varphi$ *fits* it if $\varphi(x)=U(x)$.

Each coefficient is a 128-bit word that packs smaller *cells*. At level 0 these are 128 of the committed bits, and the same seven bits of every index select the cell, where Section S2 has five. At later levels they are four elements of $B$.

### An inner level

Level 0 runs steps 0 to 8b in order. A later level runs step 0, then step 8c for the level before it, and then steps 7, 8a and 8b.

**Step 0: commit.** Send the Merkle root → $\tau$ *samples* in $F^l$. Send the values of $\tilde\varphi$ at the samples, and its *slopes* there in the first variable to be folded. A slope lets the verifier move a value to the point where that variable equals the fold's challenge. Level 0 takes $\tau+3$ *coded* samples, which are cheaper to evaluate and serve as $\tau$ uniform ones. They are those of Section 4 of [the page on folded levels](folded-tower-openings.md), with distinct points $x_p$ fixed by the level list.

**Step 7: switch from cells to words.** The claim arrives as $v=\sum_j\langle\Psi_j,W^j\rangle$, where $W^j$ lists cell $j$ of every word and the weights $\Psi_j$ are public. The folds need a claim that is linear over $F$, and this one is linear only over the cells' field $E$, which is $\mathrm{GF}(2)$ or $B$. But a cell is a trace of a multiple of its word, and a trace is a sum of powers. So with $q_0=|E|$, $n=[F:E]$ and $`(e_j^{*})`$ dual to the basis that packs the cells,

```math
v=\sum_{i<n}\mathsf{s}_i^{\,q_0^i},\qquad\mathsf{s}_i=\Big\langle\sum_je_j^{*}\Psi_j^{q_0^{-i}},\ \varphi\Big\rangle .
```

Each $`\mathsf{s}_i`$ is linear over $F$, and a round halves their number. While $n>1$, send $`v_1=\sum_i\mathsf{s}_{2i+1}^{\,q_0^{2i}}`$ → $\varsigma$, and set

```math
v:=v+v_1^{q_0}+\varsigma v_1,\qquad\mathsf{s}_i:=\mathsf{s}_{2i}+\varsigma^{q_0^{-2i}}\mathsf{s}_{2i+1},\qquad q_0:=q_0^2,\qquad n:=n/2 .
```

This costs seven elements of $F$ at level 0, and two at later levels.

**Step 8a: fold.** Run $R$ sumcheck rounds on the row index, moving the samples' values along as in Section 2 of [the page on folded levels](folded-tower-openings.md). The first fold uses the slopes of step 0, and new slopes are sent before each later one. The folds leave a claim on one row $f$, and fold $U$ into a function $\bar U$. The last of these rounds also draws $`\chi_1,\ldots,\chi_{\tau'}\in F^{\circ}`$. Send $`p_{ji}=f(\chi_{ji})`$ at the conjugates $`\chi_{ji}=\chi_j^{Q^i}`$, $`i<4`$ → weights that merge the samples' moved values into the claim. Run $\nu$ more sumcheck rounds on the index $u$, with challenges $y$. Send the $H$ coefficients of $h=\sum_u\mathrm{eq}(y,u)f_u$. The verifier tests the claim on $h$.

**Step 8b: hand down.** It remains to show that $h$ comes from $f$, and one random value of $h$ will do. → $\zeta\in F^{\circ}$ and $`Z\in F[X]_{<e}`$. Let $`m=\prod_{i<4}(Y+\zeta^{Q^i})`$ and $\hat m=m/(Y+\zeta)$, and put

```math
\Lambda=\hat m(\sigma)/\hat m(\zeta)+m(\sigma)Z,\qquad G=\mathrm{Tr}(\Lambda f).
```

This is the multiplier of our small case with $\sigma$ in place of $X$, so every component has $G_u(\zeta)=f_u(\zeta)$. The $N_1=k+4\mu+e-1$ coefficients of $G$ are the cells of the next level, which now runs step 0. Its spare cells must have weight 0 in the equations below, so that $G$ keeps its degree.

**Step 8c: test.** → $t$ points $x$, and independent weights. Open the columns at these points. The verifier merges the following equations, the first with weight 1, into one claim on the next level's cells:

```math
\Phi(G):=\sum_u\mathrm{eq}(y,u)\,G_u(\zeta)=h(\zeta),\qquad G(\chi_j)=\sum_{i<4}\big(\Lambda(\chi_{ji})\,p_{ji}\big)^{Q^{-i}},\qquad G(x)=\mathrm{Tr}\big(\Lambda(x)\bar U(x)\big).
```

Any column at which the last equation holds is said to *pass*.

### The last level

The last level hands nothing down. It checks its claims by quotients: a polynomial $P$ has the value $v$ at $\xi$ exactly if $(P+v)/(X+\xi)$ is a polynomial. The prover sends the trace of one random combination of all such quotients.

1. Send the root → $p$ samples $(\xi_i,\alpha_i)\in F^{\circ}\times F$. Send $v_i=\sum_r\alpha_i^r\varphi_r(\xi_i)$, a sum over the rows.
2. Run step 8c for the level before, step 7, and $R+\nu$ sumcheck rounds, which define $f$, $\bar U$ and $y$ as above. Send $h$, on which the verifier tests the claim.
3. → $\zeta\in F^{\circ}$. Send $v'=\sum_uX_uf_u(\zeta)$, the remainder of $f$ modulo $\sigma+\zeta$. The verifier tests that $`\sum_u\mathrm{eq}(y,u)\,v'_u=h(\zeta)`$.
4. → a weight $\gamma_i\in F$ for each sample, and $`\gamma\in F[X]_{<\mu}`$. Send $`g\in B[X]_{<k-1}`$.
5. → $t$ points. Open their columns, all of which must pass. With $`\{\cdot\}`$ for the remainder modulo $\sigma+\zeta$, the column at $x$ *passes* if

```math
g(x)=\mathrm{Tr}\left[\sum_i\gamma_i\,\frac{\sum_r\alpha_i^rU_r(x)+v_i}{x+\xi_i}+\frac{\gamma(x)\bar U(x)+\{\gamma v'\}(x)}{\sigma(x)+\zeta}\right].
```

### Three smaller savings

**Coded nonces.** The proof has hundreds of rounds, and each has a grinding nonce. We let the verifier redo the last few tries of each search. A nonce is *valid* if it is below $2^{\mathsf{g}+8}$, makes the round's $\mathsf{g}$ grinding bits zero, and puts in $F^{\circ}$ the challenges that must lie there. The honest prover takes the least valid nonce and sends only its quotient by $\beta=\min(2^{\mathsf{g}-1},64)$. The verifier takes the least valid nonce among the $\beta$ with that quotient, and rejects if there is none. We require $4\le\mathsf{g}\le 30$, and at most 500 challenges from $F^{\circ}$ per round.

The quotients form one Rice-coded stream, which must be read to its end, apart from zero bits that pad the last byte. A round takes at most 535 bits, so the length field has three bytes if there are more than 979 rounds. The unary part of the code is the nonce's quotient by $2^{\mathsf{g}-1}$, and a run of that many nonces holds no valid one with probability about $e^{-1/2}$. For $\mathsf{g}\le 7$ this part is the whole code, and a nonce costs about $1/(1-e^{-1/2})\approx 2.5$ bits on average. A malicious prover can choose late nonces and spend up to 512 bits in unary, or 64 bytes per round, so the limit on a block's size must count actual bytes.

On a full block of set W, the mean proof has 108 kB, and [we estimate](../../code/short-proofs/flat-block-proof/limits.out) the longest at about 145 kB. Late nonces in some 540 rounds add 34 kB, and Merkle paths that share as few nodes as possible add 3 kB. An honest proof stays far below that. By Chernoff's bound, the unary parts of 600 fresh rounds sum to 2,407 or more with probability at most $\exp(-256)$. Otherwise the proof takes at most about 111 kB.

**Shorter closings.** The front *closes* a claim $v=\langle\mathsf{a},\mathsf{b}\rangle+\mathsf{c}$, where $\mathsf{c}$ is a linear term, by halving both vectors until one product is left. We stop at four. Send $`\alpha_i=\mathsf{a}_i`$ for $`i<4`$ → $\gamma_i$. The new claim, $`v+\sum\gamma_i\alpha_i=\sum(\alpha_i\mathsf{b}_i+\gamma_i\mathsf{a}_i)+\mathsf{c}`$, is linear.

**Groups of 16 slots.** The front may run over a round number of slots, such as 1,024, while 910 payments commit to only 912. For a type with $N$ records, the counts and the first entry that holds them fix a multiple $s\ge N$ of 16, and an $s'\ge s$. Only $s$ slots are committed, and those from $N$ on repeat the last record, as in Section S2. A slot $i$ with $`s\le i<s'`$ is a *copy*: the front treats it as live in every respect, and it reads the bits and record of slot $s-16+(i\bmod 16)$. Copies add no query and no digest, and bodies are read only from the slots below $N$.

## 2. The soundness of each step

We argue round by round. Each round gets a *bad set* of challenges, fixed by the committed columns and the transcript so far, and its *error* is the density of that set. The analysis learns the columns by tracing a Merkle root through the prover's queries, and only the columns *found* in this way count as fitting or passing. The bounds that we cite count subsets of the domain and grow with $\ell$, so they hold on any set of found columns. Throughout, $A\le\ell\le Q$.

The front is analyzed in the part *Steps* of the proof of Theorem S2.2, in [the ledger's supplement](../systems/flat-ledger-theorems-details.md). For a fixed table it follows each claim's *defect*, the claimed value plus the true one. A round has *degree* $d$ if it turns a nonzero defect into a nonzero polynomial of degree at most $d$ in the challenges, so its error is at most $d/q$.

**Lemma 1 (switch, closings, nonces and copies).** For a fixed table, switch rounds and four-term closings have degree 1. Coded nonces and copies change no error and no completeness bound.

*Proof.* The identity $`W^j=\mathrm{Tr}_{F/E}(e_j^{*}\varphi)`$ gives the sum in step 7. Its even and odd terms give $v=v_0+v_1^{q_0}$, and $v_0+\varsigma v_1$ has the same form in the new $`\mathsf{s}_i`$. If $v$ and $v_1$ have defects $\delta$ and $\delta_1$, the new defect is $\delta+\delta_1^{q_0}+\varsigma\delta_1$. After a closing it is $`\delta+\sum(\alpha_i+\mathsf{a}_i)(\mathsf{b}_i+\gamma_i)`$. Each is the zero polynomial only if $\delta=0$.

Once the verifier has found its nonces, it holds an ordinary proof, and the bad sets lie among the valid challenges. Its tries, at most 64 per round, are classical queries, which we count in every budget of queries and time, even for rejected proofs. In the terms of Sections 2 and 3 of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md), a try leaves the name address idle, *out* shows a round by the logged query that gives its state, whole nonce included, and $\Pi$ does not test that a nonce is least.

Every least valid nonce has a code. A nonce is valid with probability $\mathsf{p}=2^{-\mathsf{g}}(1-\vartheta)$, where the conditions on $F^{\circ}$ cost $`\vartheta\le 500\cdot 2^{-64}<2^{-55}`$. As $\ln(1-\mathsf{p})\le-\mathsf{p}-\mathsf{p}^2/2$, all $2^{\mathsf{g}+8}$ nonces fail with probability at most $\exp\big(-256(1-\vartheta)-2^{7-\mathsf{g}}(1-\vartheta)^2\big)$. For $\mathsf{g}\le 30$ the second term outweighs $256\vartheta$, so a round still runs out of nonces with probability at most $\exp(-256)$. So the bounds on an honest prover's failure (*Stop* and *Search*, in the proofs of the ledger's Theorems A and A1) are those of J. Finally, a copy has the bits and constraints of its source, and its weights in step 6 add to those of its source. Every source holds a record of the list, and the honest prover gives a repeated record the same body, so the copies of an honest table meet their constraints. ∎

The next lemma says that a good enough $G$ can only have come from the one table that the samples singled out. At an inner level, call $`G\in B[X]_{<N_1}`$ *valid* if it meets the equations of step 8c at $\zeta$ and at the $\chi_j$, and its set $S$ of passing columns has at least $A$ members. Johnson's bound on the number of tables of degree below $d$ that fit $a$ columns is

```math
\mathcal{J}(a,d)=\left\lfloor\frac{\ell(a-d+1)}{a^2-\ell(d-1)}\right\rfloor ,
```

if the denominator is positive. The hand-down may lose $j_1$ columns of agreement and each fold $j$, for a total of $`J^{*}=j_1+Rj`$.

**Lemma 2 (inner level).** Take integers $a,j,j_1\ge 1$, $1\le D\le q$ and $e\ge 4$, and reals $\varepsilon',\varepsilon''>0$, such that

```math
a\ge k+Rj,\qquad A\ge\max(a+J^{*},\ k+2J^{*},\ N_1),\qquad q\binom{\ell}{e}\le Q^e\binom{j_1+1}{e},
```

and such that $L=\mathcal{J}(a,k)$, $L_1=\mathcal{J}(A,N_1)$ and $L_2=\mathcal{J}(A-j_1,k+4\mu+6)$ are defined. Put

```math
\eta_1=\Big(\frac{qL}{D}\Big)^3\Big(\frac{l-1}{q}\Big)^{\tau},\qquad\eta=\sum_{i=1}^{R}\eta_1^{1/i},\qquad c=1+\Big\lfloor\frac{\ell-a-j}{j+1}\Big\rfloor .
```

Let $\Lambda_0$ be the set of tables that fit $a$ columns and have the values and slopes sent in step 0. The rounds have bad sets with these errors.

| Round | Error |
|---|---|
| Samples | $\eta+\eta_1$ |
| Each fold | $(D+c)/q+\eta$ |
| The $\chi_j$, added to the last fold | $\big((N_1+16\mu+4e)/\vert F^{\circ}\vert\big)^{\tau'}\big((qL_2)^2+(L_1/\varepsilon')^5/\varepsilon''\big)$ |
| Merging in step 8a | $1/q$ |
| Each of the $\nu$ sumcheck rounds | $2/q$ |
| Step 8b | $\varepsilon'+\varepsilon''+2/q+(4\tau'+H+6)/\vert F^{\circ}\vert$ |

Off these sets, $\Lambda_0$ has at most one member. If also the test on $h$ holds and $G$ is valid, then $\Lambda_0$ has a member $\varphi$, which fits all but $`J^{*}`$ columns of $S$, and whose fold meets the claim that the folds left.

*Proof.* Split a table into two halves by its first variable. The values and slopes determine the values of both halves. So two members of $\Lambda_0$ differ in some half by a nonzero multilinear polynomial that vanishes at all samples. This has probability at most $\binom{L}{2}((l-1)/q)^{\tau}\le\eta_1$.

After the folds, steps 8a and 8b are the protocol in Section 6 of [the one-row page](multilevel-reed-solomon-rows.md), for an extension of degree 4, in other coordinates. That page writes $f=\sum\theta_bf^{(b)}$ in a basis $(\theta_b)$ of $F$ over $B$, and hands down $\sum\psi_bf^{(b)}$. Our $G$ has this form, and Lagrange interpolation at the conjugates of $\zeta$ gives

```math
\psi_b=\mathrm{Tr}(\Lambda\theta_b)=[\theta_b]\,(\sigma)+m(\sigma)\,\mathrm{Tr}(\theta_bZ),
```

where $`[\theta]\in B[Y]_{<4}`$ has the value $\theta$ at $\zeta$. These are that page's multipliers, because $`Z\mapsto(\mathrm{Tr}(\theta_bZ))_b`$ is a bijection. It also sends the values $`\pi_{bj}=f^{(b)}(\chi_j)`$. The relation $`p_{ji}^{Q^{-i}}=\sum_b\theta_b^{Q^{-i}}\pi_{bj}`$ is invertible, and turns its equation at $\chi_j$ into ours. Challenges drawn together add their errors, and independent weights have error $1/q$.

So Theorems 4 and 1(a) there give an $f$ of degree below $k$ that meets the claim and the moved values, and fits $\bar U$ on a set $S_1$ of all but $j_1$ columns of $S$. Now $|S_1|\ge(a+j)+(R-1)j$, so Lemmas 1 to 3 of [the page on folded levels](folded-tower-openings.md) apply at agreement $a+j$. They make $f$ the fold of a table $\varphi$ that fits $a$ columns, and all but $Rj$ of $S_1$. Its first fold has the values asked for at every challenge, so $\varphi$ has both the values and the slopes, and lies in $\Lambda_0$. ∎

At the last level the agreement is too low to force a table of polynomials, but it does force a table of *fractions* $P/\Delta$. Read each row as four rows over $B$. A pair $(\Delta,P)$, with one denominator and $4w$ numerators, has *norm* $\max(\deg\Delta,\deg P-k+1)$, so an honest table has norm 0. A fraction splits into components as a polynomial does, with rational $f_u$. We read a fraction $`\varphi^{*}`$ as the table $`\mathrm{pp}\,\varphi^{*}`$ of the polynomial parts of its components, modulo $Y^H$.

**Lemma 3 (last level).** Let $\varepsilon_1$ and $`\varepsilon_{\gamma}`$ be the errors given by Theorems 1G and 4 and Lemma 6 of [the page on projected quotients](projected-quotient-testing.md), for $4w$ packed rows and $p$ samples from one set. In that page's letters, take $s=1$, $c=c'=4$, $r_0=3$ and $`\bar\varepsilon=\mathrm{pr}_0`$, and a cut-off $r$ with $A\ge\max(k+r,k+26)$. There are bad sets with errors $\varepsilon_1$ at the samples, $(H+2)/|F^{\circ}|$ at $\zeta$, and $`\varepsilon_{\gamma}+\mathrm{pr}(0,14)`$ at $\gamma$, where $\mathrm{pr}(0,14)=\exp(\ell/Q)(\ell/Q)^{14}/14!$.

Off these sets, the values $v_i$ single out at most one fraction $`\varphi^{*}`$. Let $`\Lambda_0=\{\mathrm{pp}\,\varphi^{*}\}`$ if it exists and has norm at most 3, and let $\Lambda_0$ be empty otherwise. Suppose that the tests on $h$ and $v'$ hold, and that a set $S$ of at least $A$ columns passes. Then $\Lambda_0$ has a member, and $h$ is the honest message for that table. Also, some $(\Delta,P)$ of norm at most 13, with $\Delta\ne 0$, has $\Delta U=P$ on all of $S$. Every pair of norm at most 13, with $\Delta\ne 0$, that solves $\Delta U=P$ on $k+26$ columns of $S$ has $`P/\Delta=\varphi^{*}`$.

*Proof.* We use that page's terms. The ring $B[X]/m(\sigma)\cong F[X]/(\sigma+\zeta)$ has gap 4, so $v'$ is a final claim, and by Lemma 5 there our test is its test with a uniform projection. Theorem 1G shows that $`\varphi^{*}`$ exists, has norm at most 3 and meets the final claim. Theorem 3, read by polynomial parts, then gives $h$.

Let $`\varphi^{*}`$ have norm $b$. Sum over the sets $E$ of columns that it does not fit, as in the proof of Theorem 1 there. A passing set of $A$ columns holds $14-b$ of them with probability at most $\mathrm{pr}(b,14-b)\le\mathrm{pr}(0,14)$. Otherwise the norm plus the number of misses is at most 13 on every $A$ columns of $S$, and so on $S$. Multiplying numerator and denominator by the polynomial that vanishes at the misses gives $(\Delta,P)$. For two solutions, $\Delta P'-\Delta'P$ has degree at most $k+25$, so $k+26$ common columns make it zero. ∎

## 3. From the rounds to the ledger

The ledger's proofs rely on a *reader*, an algorithm that recovers the wallet proofs' bodies from a block proof's transcript and found columns. What they need is property (RB) in Section 3 of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md). It asks for bad sets of density at most $2^{\mathsf{g}}\epsilon$, where $\mathsf{g}$ is the round's grinding. If a transcript is accepted, its opened columns are found, and none of its challenges is bad, the reader must return bodies that pass Check and Tie.

**Theorem R (the block proof).** Let every level of every entry meet the hypotheses of Lemma 2 or Lemma 3. Give the rounds the errors of those lemmas, and also:

- $2/q$ for a sumcheck round, added to the error of Lemma 2 at a fold;
- $d/q$ for a round of degree $d$ in steps 1 to 7;
- $((A-1)(1/\ell+2^{-64}))^t+1/q$ for a round of points, which are 64-bit numbers reduced modulo $\ell$.

Let $\epsilon$ be the largest value of $2^{-\mathsf{g}}$ times a round's error. Then (RB) holds, with the reader below, and it has these consequences.

(a) The bounds of Theorem S2.2 of [the ledger's supplement](../systems/flat-ledger-theorems-details.md) hold. With $Q'$ classical queries to $G'$ in all, the reader fails on some accepted proof with probability at most $Q'\epsilon+2(Q'+1)^22^{-256}$. Except with probability $Q'\exp(-256)$, the honest prover succeeds on every list that fits an entry and whose bodies pass.

(b) Theorem S of the quantum reductions holds. Within its caps on blocks and transactions, it bounds the reader's failure against quantum attackers by $`\big(\Lambda'\sqrt{\epsilon}+8\sqrt{N_1Q^32^{-256}}\big)^2+(4Q+29Q^3)2^{-256}`$. The letters $Q$, $q$ and $N_1$ are that page's, in this part only: the run takes $Q$ steps of one query to each oracle, a list has at most $N_1\le 2^{13}$ records, and $`\Lambda'=2q+\sqrt{q_c+\bar{r}}`$, for $q$ superposed and $q_c$ classical queries to $G'$ and at most $\bar{r}$ rounds on chain.

(c) R can serve as the block proof in Theorems A and B of [the flat ledger](../systems/flat-ledger-theorems.md), in Theorem B1 of [the page on quantum privacy](../quantum-proofs/quantum-ledger-privacy.md), and in the probability bounds of Theorems A1 and A2 of the quantum reductions and Theorem E of [the supplement on set W](../quantum-proofs/quantum-ledger-reductions-set.md). Each keeps its other hypotheses, among them [the ledger's assumptions](../systems/flat-ledger-premises.md). Their clauses against freezing a user's funds assume that the next block's header can meet any rule on timestamps, and that a limit on a block's bytes leaves room for the longest proof that an entry allows (Section 1).

*Proof.* Take the bad sets of Lemmas 2 and 3. Off them, a level's step 0 leaves at most one table in $\Lambda_0$, so the other rounds pay for only one. If that table breaks a constraint or its claim is false, add its bad sets from *Steps* in steps 1 to 7, and two roots at each fold. At the last level, add two roots at every sumcheck round.

For a round of points, take the $G$ in the cells of the next level's table, or $g$ at the last level. If fewer than $A$ columns pass, the tuples of passing columns are bad. At any other tuple of found columns, an invalid $G$ breaks one of the equations of step 8c. The defect of the merged claim is then a nonzero affine function of the weights, and its zeros are bad. After a bad challenge, or a tuple with a column that is not found, all bad sets are empty.

*Descent.* Let a transcript be accepted on found columns, with no bad challenge. Then at least $A$ columns pass at the last level. By Lemma 3, $`\mathrm{pp}\,\varphi^{*}`$ meets the claim that was tested on $h$, and so it meets the merged claim. So the $G$ in its cells is valid. Lemma 2 now gives the table of the level before, with a claim that is true after the folds, and therefore before them and before the switch. Repeat down to level 0, where the claim of step 6 is true. Any table over $F$ unpacks to bits, so these bits meet all the constraints, and Lemma S2.1 of the ledger's supplement turns them into bodies.

The step from (RB) to the random oracle is unchanged: it is the part *Log* of the proof of Theorem S2.2, or Theorem S under (Pl). Honest tables pass at all valid challenges, and an honest proof is a function of the list, the bodies and $G'$. The privacy theorems B and B1 take the block proof as a hypothesis. They ask for an honest prover that succeeds, a deterministic reader, and a bound on its failure that holds even for a program that programs the wallet proofs' oracle. The bound in (a) does, because step 0 hashes whole records, as in Section S2. In B1 all block proofs are made and read before the quantum reader starts, so it needs nothing more. Beyond this, the theorems in (b) and (c) use the reader's cost, the number of rounds and the way that the chain's history is hashed, which we take up below. ∎

Theorem B2 of the page on quantum privacy is a sketch. It also uses Theorem S and Lemma 5 of the quantum reductions, which R keeps, so the sketch reads the same with R.

**The reader.** The reader follows the descent, and never decodes a list. At each level it already knows $G$ or $g$, so it computes the set $S$ of passing columns. It fails if $`|S|<A`$ or a challenge is invalid. At most $`J^{*}`$ columns of $S$ are wrong, so any $`k+2J^{*}`$ of them allow unique decoding; put $`J^{*}=13`$ at the last level. To keep its transforms short, it cuts the domain into pieces of the least size $2^b$ with $`\lceil\ell/2^b\rceil(k+2J^{*}-1)<A`$. Some piece must hold $`k+2J^{*}`$ columns of $S$, and it takes the first. It decodes row by row, treating columns already shown wrong as erasures, and fails if there are more than $`J^{*}`$. At the last level it solves $\Delta U=P$ instead. The table's cells give the $G$ of the level before.

The reader's time counts against the ledger's reductions, so it should not grow. [We estimate](../../code/short-proofs/flat-block-proof/reader.py) $2^{36.5}$ products in $B$ at 1,024 slots, against $2^{36.8}$ for J. The reductions count time in steps of one Keccak call, which is [worth 156 products in word operations, or 41 in gates](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out). For $2^{13}$ slots, of a type with 1.5 times as many lanes as set W's below, we estimate $2^{33.2}$ steps, or $2^{34.9}$ in gates, and $2^{30.8}$ lookups. Sections S3 and S2 of [the supplement on the clock](../quantum-proofs/quantum-ledger-reductions-segments.md) allow $2^{37}$ and $2^{31}$. Codes three times as long would exceed the second.

The other allowances hold too. For the same type, [we scale](../../code/short-proofs/flat-block-proof/limits.out) the lists of Section 5. Reading the fullest chain then takes about $2^{62.0}$ steps, or $2^{63.6}$ in gates, where $2^{70}$ are allowed. If lists mix eight types, it takes $2^{63.8}$ or $2^{65.4}$. In lists of eight or more transactions, a transaction's share of the queries to $G'$, the verifier's tries included, is about $2^{20.5}$, against $2^{20.6}$ for J. So its queries to all oracles stay within the $2^{22.5}$ allowed. A record alone in its proof costs $2^{22.2}$ lookups, against $2^{22.1}$ for J and an allowance of $2^{23}$.

**History.** Theorem A1's reduction reads earlier block proofs out of a digest $zid$ of the chain's history. Several tables may fit the columns under one Merkle root, so $zid$ must hash each block proof's state after its *last* round, as it does for J. The reader is a function of that state and the oracle. So Lemma 5 of the quantum reductions, and the count $\Gamma$ of lookups, stand as they are. A proof has [6 more rounds](../../code/short-proofs/flat-block-proof/figures.out) than J's at 1,024 slots, and 10 fewer at 128, which moves no figure.

The refinement "all or nothing", in Section S12 of [the supplement of options](../quantum-proofs/quantum-ledger-reductions-options.md), asks more: changing one oracle answer must never turn one *good* reading into a different good one. Here we call a reading good if at every level $|S|\ge A$ and some table fits all but $`J^{*}`$ columns of $S$. At the last level we ask for the $(\Delta,P)$ of Lemma 3 on all of $S$. The descent shows that this holds off the bad sets, and the reader then finds that table whichever piece it decodes. Between two good readings, one changed answer leaves the messages, the challenges and its own level's $G$ alone, and one passing set contains the other. So the two tables share $`|S|-2J^{*}\ge k`$ columns, or the two fractions share $k+26$, and they are equal. This is what the refinement asks of a block proof. Whether it carries over to set W's wallet proof is open (Section S14 of the supplement on set W).

## 4. Prices

We price set W at $\epsilon=2^{-134}$, with 32-byte Merkle nodes. Longer codes and more grinding give shorter proofs, so we compare at equal *coding time*, a model of the seconds spent encoding, hashing columns and grinding. [J's level lists](../../code/short-proofs/flat-block-proof/list_levels_time.py) take 11 s in this model for a full block, and 3.8 s for 75 payments. The other columns allow 1.5 and 3 times the first, and a third and a half of the second. Every row, J's included, takes the best levels that its script finds within the column's time. Sizes are means over the choice of points, in kB, and all rows use groups of 16 slots.

| Payments; coding time | 910; 11 s | 910; 17 s | 910; 33 s | 75; 1.3 s | 75; 1.9 s | 75; 3.8 s |
|---|--:|--:|--:|--:|--:|--:|
| [J](../../code/short-proofs/flat-block-proof/list_groups.py) | 173.1 | | | 135.9 | | 115.9 |
| [J retuned](../../code/short-proofs/flat-block-proof/opening.cpp), count (j) | 167.1 | 155.5 | 140.4 | 129.6 | 122.1 | 112.0 |
| J retuned, count (j′) | 152.9 | 142.6 | 128.9 | 118.8 | 111.7 | 102.5 |
| [R](../../code/short-proofs/flat-block-proof/levels.py) | **107.9** | 101.0 | 91.9 | 82.5 | 77.8 | **72.1** |

The scripts count the opening, and take the front's size from fitted constants. On a full block these give 17.5 kB for J, and 15.9 kB for the other rows. The prototype below sends 17.2 and 15.8 kB.

The middle rows estimate how far published bounds alone would go. They are sketched variants of J that borrow R's front and switch, send one outside value at level 0, and allow four folds at later levels. Count (j) of the bad folding challenges is that of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), which J uses. The sharper count (j′) of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) lets the challenges shrink to 192 bits. Challenges of 160 bits need more grinding, and gain only at 33 s, where they give [127.1 kB](../../code/short-proofs/flat-block-proof/opening.out). Both counts are stated in Lemma S16.1 of the supplement on set W.

**Per payment.** A payment keeps 673 bytes of its own on chain, before any memo, plus [its share of the block proof](../../code/short-proofs/flat-block-proof/figures.out). So a shorter proof matters most when blocks are far from full.

| On-chain bytes per payment | J | R |
|---|--:|--:|
| 910 payments per block | 863 | 792 |
| Evenly spread from 257 to 1,024 | 934 | 836 |
| 75 payments per block | 2,218 | 1,634 |

With the 1,168-byte memo that the flat design requires, the saving on a full block is 3.5%.

Without groups, 910 payments take 1,024 slots. The prototype's proof then falls from [178.9 kB](../../code/shared/keccak-block-proof/means.out), on the level lists of Section S16, to 110.8 kB, or from 870 bytes per payment to 795. About half of that saving may be available without traces or quotients. Section S16 sketches a variant, outside its Theorem S16.2, that carries values through 128-bit folds and ends below the Johnson bound, with [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md). At $2^{-134}$ the model there gives it 830 bytes, and J 865.

**A prototype.** [Our prover](../../code/shared/keccak-block-proof/) runs both protocols on real wallet proofs of set W. It takes lists of several payment types, and we measure lists of one. The table gives [mean sizes](../../code/shared/keccak-block-proof/means.out) and [times](../../code/shared/keccak-block-proof/times.out) on one core of a Xeon Platinum 8488C, the median of three runs for proving and the least of nine for verifying. For J it takes the level lists of Section S16, which have no groups. Under R it makes no copies, and runs the closing at depth 1 down to one term, as Section S2 does. Verifying includes deriving the records. The stream of nonces always has a two-byte length field. In [its tests](../../code/shared/keccak-block-proof/cheats.out), each check of R, apart from the bounds, the test of a record's type and the test for $F^{\circ}$, is the only one to refuse some cheat.

| Payments | 910 | 75 | 16 |
|---|--:|--:|--:|
| Size in kB, J / R | 178.9 / 107.8 | 129.3 / 72.0 | 122.7 / 69.4 |
| Proving in seconds, J / R | 34.4 / 34.2 | 6.0 / 6.7 | 0.91 / 0.93 |
| Verifying in ms per payment, J / R | 0.33 / 0.33 | 0.38 / 0.39 | 0.50 / 0.55 |

A proof for a single payment takes 2.7 ms to verify under J and 3.4 ms under R, or [3.7 and 5.5 ms with only AVX2](../../code/shared/keccak-block-proof/times-avx2.out). On groups, J comes to 116.3 kB for 75 payments. For 910 it comes to 170.8 kB on levels with four folds, against which R saves 37%.

**Security.** R has the same $\epsilon$ as J, about as many rounds, and a reader within the same limits. So set W keeps its figures on any level list whose entries all have this $\epsilon$, and they now also rest on the three tests that R uses. The figures allow chains that reach $K=1{,}022$, and lists of up to $2^{13}$ payments and eight types. Section 5 computes W's $\epsilon$ only for one type at $K=256$, with up to 1,024 slots. The Keccak calls of Section 1 make up TurboSHAKE, and we assume the security that its designers, [Bertoni et al.](https://eprint.iacr.org/2023/342), claim for it. With ideal oracles, our classical bound on creating value reaches 1/2 at about $2^{120}$ work. The quantum bound does so near $2^{63}$ queries, for an ideal hash and estimated running times. That figure leaves out wallets' scans and mining, which [can lower it or make it vacuous](../quantum-proofs/flat-ledger-quantum-variants.md).

Each further bit of $\epsilon$ costs about 0.7 kB on a full block, and doubles the grinding in nearly every round. We put the practical limit near $2^{-138}$, where each fold would grind 20 to 22 bits, four more than in [set W's list](../../code/short-proofs/flat-block-proof/levels.out). [By themselves](../../code/short-proofs/flat-block-proof/limits.out) such bits buy little. At $2^{63}$ quantum queries the bound in Theorem R(b) is $2^{-6}$, beside $2^{-1.5}$ from the wallet proof's error (Section S13 of the supplement on set W). In Theorem R(a), the term for 32-byte digests overtakes $Q'\epsilon$ at $Q'=2^{121}$, and alone reaches 1/2 at $2^{127}$. In the other direction, $\epsilon=2^{-132}$ gives 106.5 kB and raises the $2^{-6}$ to $2^{-4}$.

## 5. Level lists

We give 15 entries for each of three parameter sets, all for one payment type, whose wallet proof covers twenty years of history ($K=256$). Set W commits to 72,411 Keccak lanes of 64 bits per payment, for 3,163 calls. [Sets A and U](../systems/flat-parameter-set.md) need fewer, [depending on the signature](../../code/systems/flat-parameter-set/uploads.out), and we size their lists for 43,391 and 32,866 lanes. Lanes are committed in units of 1,024, so the entries have room for 44,032 and 33,792. The first holds the prototype's program for A with our own hash-based signer, of 43,886 lanes for 1,940 calls. The second holds U with keyed trees and ML-DSA, at a computed 30,504 to 32,979 lanes. We compute the $\epsilon$ of Theorem R as $2^{-134}$ on every entry of W, and $2^{-133}$ on every entry of A and U. Any other entry needs its own computation.

| Slots | Coding time (s) | W (kB) | A (kB) | U (kB) |
|--:|--:|--:|--:|--:|
| 16 | 0.2 | 69.4 | 60.1 | 57.4 |
| 32 | 0.4 | 74.9 | 64.8 | 61.1 |
| 48 | 0.8 | 76.3 | 66.2 | 62.7 |
| 64 | 0.8 | 82.8 | 70.9 | 66.4 |
| 80 | 3.8 | 72.1 | 63.8 | 60.8 |
| 96 | 3.8 | 75.6 | 66.4 | 62.9 |
| 128 | 3.8 | 81.3 | 70.7 | 66.6 |
| 192 | 2.6 | 94.7 | 82.7 | 76.7 |
| 256 | 2.6 | 101.5 | 88.9 | 82.8 |
| 384 | 5.4 | 98.6 | 87.3 | 83.2 |
| 512 | 5.4 | 105.7 | 92.6 | 87.6 |
| 640 | 11.1 | 99.0 | 88.5 | 84.3 |
| 768 | 11.1 | 103.3 | 91.5 | 87.1 |
| 912 | 11.1 | 107.9 | 94.9 | 90.0 |
| 1,024 | 11.1 | 110.9 | 97.4 | 92.1 |

Each entry is allowed about the coding time of J's list for that many payments. That budget moves in steps, which is why the sizes do not rise steadily. With SLH-DSA-128f, we compute 58,034 lanes for set A, if idle slots of a column are not hashed. A further list of 15 entries, also at $2^{-133}$, gives it 101.2 and 67.9 kB for 910 and 75 payments ([more prices](shorter-proofs-priced.md)). The prototype hashes them, so its program has 61,337 lanes, and its proofs take 102.6 and 68.8 kB.

[The full lists](../../code/short-proofs/flat-block-proof/levels.out) give every level's parameters, with the values of $A$, $a$, $j$, $D$, $j_1$ and $r$ for the lemmas. In the three lists of the table, every inner level has $R=4$, $\tau=R+3$, $e=9$ and $\tau'=8$ or 9. At level 0, the agreement $a$ lies 0.36% to 1.7% above the Johnson bound.

With $\epsilon=2^{-\lambda}$, a round of degree $d$ grinds $\max(4,\lambda-128)+\lceil\log_2d\rceil$ bits in steps 1 to 7, in the merging of step 8a, and in the sumcheck rounds other than inner folds. A quadratic round counts as degree 3 if the prover divides by its challenge, which ours never does. An inner level's samples grind as its folds do. The last level grinds 10 bits at its samples, 9 to 12 at $\zeta$ and 10 at $\gamma$. The other rounds' bits are in the lists, and no margin is added.

For Lemma 2 we split what the grinding of step 8b leaves between $\varepsilon'$ and $\varepsilon''$, in the ratio 5 to 1. For Lemma 3 the free parameters of Theorem 1G are $\varepsilon'=2^{9-\lambda}$, $\varepsilon''=2^{7.3-\lambda}$, and the better of $`j_{\nu}=\nu+2`$ and $`j_{\nu}=\min(\bar A,2\nu+25)`$, in that theorem's letters.

## 6. Lean and related work

Lean proves the soundness of the opening as an interactive oracle proof, with uniform challenges and a classical prover. [The single steps](../../lean/short-proofs/random-modulus-rows) are the switch and closing (`switch_sound`, `switch_complete`, `BlockRowFolds.closing`), Lemmas 2 and 3 (`inner_level_sound`, `last_level_test`), and the descent through any number of levels to the claim of step 6 (`descent_step`, `tower_sound`). The lemmas and the descent take as a hypothesis what the samples achieve. That is proved for uniform and coded samples at inner levels (`kills_uniform`, `kills_coded`), and from Theorems 1G and 4 on projected quotients at the last level (`last_names`). The rest of the front, nonces, copies, hashing and the reader as an algorithm are argued on paper, and so are (RB) and Theorem R.

The kernel evaluates the conditions and errors of the lemmas on the 66 inner levels and 45 last levels of the table in Section 5 (`levels_hold`, `last_levels_hold`). [Joining these](../../lean/short-proofs/flat-block-proof) leaves no hypothesis on the codes: any stack of levels listed for one $\lambda$, in any bases and on any distinct points of $B$, is sound round by round with error $2^{\mathsf{g}-\lambda}$ at the listed grinding (`listed_sound`, `listed_claim`). The claim may come from any rounds that run after the root and samples of step 0, as steps 1 to 6 do, provided that, off bad sets of their own, they leave a false claim on each table outside the relation. Those rounds keep their own errors. Each of the 45 entries has such a stack, which accepts every true claim (`entry_exists`), and rounds for a product of two sums of bits meet the proviso (`entry_front`).

For the last levels Lean picks its own $\varepsilon'$, $\varepsilon''$, $`j_{\nu}`$ and $r$, and in eight entries its $r$ differs from the list's by one. These enter only the analysis, so both choices certify the same protocol. The list for SLH-DSA-128f is computed only.

The levels follow the shape of Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), and WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586). Singling out one polynomial by a value outside the domain, and checking it with a quotient, is the DEEP technique of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Step 7 does the job of the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504). Like step 7 of Section S2, it uses powers of the Frobenius map, after Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster). Interleaving folds with sumcheck rounds comes from BaseFold, by [Zeilberger, Chen and Fisch](https://eprint.iacr.org/2023/1705), and $X_I$ is a case of the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458). [Herold et al.](https://eprint.iacr.org/2026/016) give a general analysis of grinding.

[The code](../../code/short-proofs/flat-block-proof) holds the size and error calculations, and runs the protocol's identities over the true fields at small sizes. The prover and verifier, with tests on altered proofs and false bodies, are in [a shared folder](../../code/shared/keccak-block-proof/).
