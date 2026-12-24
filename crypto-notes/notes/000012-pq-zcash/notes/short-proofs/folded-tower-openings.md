# Folded Reed–Solomon proofs are sound when close tables lie on few lines

A [hash-based proof](../../06-short-proofs.md) can be kept short by *folding*. The prover commits to a table whose rows are Reed–Solomon codewords. The verifier's random challenges combine the rows into one, and the prover commits to that row as a new, smaller table. After a few such *levels*, what is left is small enough to send. This is the design of Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), and we call such a chain of levels a *folded tower*. At each level the verifier opens some columns of the table, and every column adds to the proof. How few are enough, when the challenges come from a field of only 128 bits?

We prove a folded tower sound from one property of each fold: apart from a few challenges, every table that is close to the folded commitment, and agrees with what the prover has said, lies on one of a few lines fixed before the challenge. We give three ways to get that property. In the most useful, the prover evaluates its table at a few random points and carries those values through every fold, at a cost of 0.4 to 2 kB per level.

We apply this to our [tower design](../systems/tower-specification.md), which stacks four fixed kinds of proof to do the work of [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol. Its folded proofs have three or four levels each, and most levels carry values. With an ideal hash those levels have 132 bits of soundness per round, where our analysis without the values reaches only 113 to 119.

The theorem is about the interactive protocol, with one opening of each commitment and an extractor that reads the committed tables in full. It takes as given a sound protocol that reduces the statement to a linear claim, and it does not cover hiding. All figures are for classical attackers.

## 1. The idea

### A table is a line

Take a table with two rows. The prover commits to two *words* $W$ and $W'$, each a list with one field element for each of $n$ points. They should be the evaluations of polynomials $f'$ and $f''$ of degree below $k$. The verifier draws a challenge $y$, and the prover answers with a polynomial $g$, which should be $f'+yf''$. As $y$ varies, the honest answers trace out a line in the space of polynomials, and to know that line is to know the table.

The verifier compares $g$ with $W+yW'$ at $t$ random points. If the two agree at fewer than $A$ of the $n$ points, then $g$ passes with probability below $(A/n)^t$. So the lower we can set $A$, the fewer columns are opened. We aim for the *Johnson bound*, $A\approx\sqrt{kn}$, above which a simple count limits the number of polynomials that are close to any word.

Suppose now that $g$ agrees at $A$ points or more. We would like to conclude that it came from a table that was fixed before $y$ was drawn. Two things could go wrong.

**The close polynomials might not lie on a line.** A cheating prover might have a close polynomial for each of many challenges, with no one table behind them. To prevent this, the verifier draws a random *sample* $z$ from the field, after the commitment and before $y$, and asks for $f'(z)$ and $f''(z)$. The prover has then announced $g(z)$ for every $y$, as an affine function of $y$.

Say that the field is a large prime field, and that the challenges 0, 1 and 2 have close polynomials $g_0$, $g_1$ and $g_2$. These lie on a line exactly when their *defect* $g_0-2g_1+g_2$ is zero. If all three take the announced values, the defect vanishes at $z$. But the commitment fixed all the close polynomials, and so all their defects, before $z$ was drawn, and a nonzero defect is unlikely to vanish at a random point. There are a great many triples, so the verifier draws several samples. With enough of them, it is very likely that the close polynomials with the announced values lie on one line, at all but a few challenges.

For one fold and one sample, this is the argument of DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). We carry the same samples through several folds, as in [our proofs with one row per level](multilevel-reed-solomon-rows.md).

A table of $2^R$ rows is folded $R$ times, each fold halving the number of rows. To evaluate every row would cost $2^R$ numbers per sample. Instead we read the whole table as one multilinear polynomial, with a variable for each fold and further variables that index a row's coefficients. A sample then has a coordinate for each variable, and the table has a single *value* there. That value is affine in each coordinate, so by sending its *slope* before a fold, the prover announces the new value for every challenge. This takes $R+1$ numbers per sample: 5 in place of 16, for four folds.

**Errors might cancel.** Even on the line, $g$ can agree with $W+yW'$ at a point where the table disagrees with $W$ and $W'$. The error at such a point is affine in $y$, so it cancels for at most one challenge. But a prover can make each error cancel at a different challenge, which spoils up to about $n$ challenges. So we allow a *slack* of $j$ lucky points per fold, which the extractor will correct. A challenge is then bad only if more than $j$ errors cancel at once, and at most about $n/j$ challenges do that.

### What it gives

We measure a round of challenges in *bits*, which are $-\log_2$ of its error. The figure includes *grinding*, a proof of work that makes the prover pay $2^{\mathsf{g}}$ hashes for each challenge that it tries, and so adds $\mathsf{g}$ bits. Counting grinding treats the hash as an ideal oracle. The errors before grinding do not depend on the hash.

The proof that the tower design puts in a block comes in seven sizes, called formats 0 to 6. Our running example is level 1 of format 5 (Appendix A). It has 16 rows with $k=44{,}288$ and $n=2^{21}$, over a field of $2^{128}$ elements, so $\sqrt{kn}$ is about 304,760. It uses seven samples, whose values and slopes take 560 bytes. With a slack of $j=284$, our analysis holds at $A=305{,}704$, within a third of a percent of the Johnson bound. Each column is then worth 2.78 bits, against 0.97 at the agreement that unique decoding needs. So 40 columns give 111 bits, and 21 bits of grinding make 132. Each fold has fewer than $2^{13}$ bad challenges. That is 115 bits, and 17 bits of grinding make 132 there too.

Without the values we can still count the bad challenges, but at the same agreement our count exceeds $2^{48}$. Raising $A$ lowers the count and makes each column worth less, and the two meet at 116 bits. These figures come from [a script](../../code/short-proofs/folded-tower-openings/level_bits.py) that checks each level in exact arithmetic, and [its folder](../../code/short-proofs/folded-tower-openings/README.md) also tests the lemmas over small fields.

The tower design uses all three ways to few lines. Counting all seven sizes of the block proof, it has 31 levels, of which one block relies on 10 or 11. Two of the ways, values and unique decoding, leave at most one candidate for the committed table. With the count, close tables may lie on several lines, so the commitment leaves a list of candidates, and the errors of several later rounds grow with its length.

| Way | Agreement needed | Candidate tables | Levels | Field | Bits per round |
| --- | --- | --- | --- | --- | --- |
| (i) Values | above about $\sqrt{kn}$ | one | 27 | 128 bits | 132 |
| (ii) Unique decoding | $(n+k)/2$ | one | 1 | 128 bits | 132 |
| (iii) The count | above about $\sqrt{kn}$ | a list | 3 | 192 bits | 140 |

All 27 levels on way (i) have $`A<1.09\sqrt{kn}`$, and their rounds use 5 to 22 bits of grinding. The 113 to 119 bits quoted above are what way (iii) gives on these levels, with its parameters tuned and before that cost of its lists is counted. That is a weaker guarantee for the same columns and grinding.

Ways (ii) and (iii) restate published bounds in terms of lines. The bound for unique decoding is due to [Ben-Sasson et al.](https://eprint.iacr.org/2025/2055), who have a better constant, and the count follows [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). Section 6 gets the same 132 and 140 bits on those four levels from their bounds directly.

## 2. The setting and the protocol

### Tables and folds

Let $B\subseteq F$ be finite fields with $|F|=q$, and let the domain $\mathcal{D}\subseteq B$ have $n$ points. Let $`2\le k<n`$ and $k\le 2^{\nu}$, and fix a basis $`X_0,\ldots,X_{k-1}`$ of the polynomials over $B$ of degree below $k$. A *row* is a vector $g\in F^k$. We read it both as the polynomial $\sum g_IX_I$ and as its multilinear extension $\tilde{g}$ in $\nu$ variables. For the extension, a fixed injective $F$-linear map, such as padding with zeros, turns the $k$ entries into the values at the $2^{\nu}$ points of the cube.

A *table* $f$ of *height* $h$ has $2^h$ rows. They are the coefficients of a multilinear polynomial in $h$ *row variables*, in either the monomial or the Lagrange basis. The *column* $f(x)\in F^{2^h}$ evaluates every row at the point $x$. The *value* $\tilde{f}(z)$ at $z\in F^{h+\nu}$ puts the first $h$ coordinates of $z$ in the row variables, and the other $\nu$ in the rows' multilinear extensions. So $\tilde{f}$ is a multilinear polynomial that depends linearly on $f$, and is nonzero if $f\ne 0$.

The prover commits to an *oracle* of height $h$, which is any map $U:\mathcal{D}\to F^{2^h}$. A table $f$ *fits* $U$ on the set $`S(f,U)=\{x:f(x)=U(x)\}`$.

*Folding* at $y\in F$ puts $y$ in the first row variable, which gives a table $f_y$ and an oracle $U_y$ with half as many rows. In either basis $f_y=f'+yf''$, so a table of height $h+1$ is a *line* of tables of height $h$. Two pairs $(y,g)$ and $(y',g')$ with $y\ne y'$ lie on exactly one line. Folding keeps every point that fits: $S(f,U)\subseteq S(f_y,U_y)$. A point outside $S(f,U)$ lies in $S(f_y,U_y)$ for at most one $y$.

**Lists.** Two distinct tables fit $U$ together on fewer than $k$ points. If $\mathcal{N}$ tables fit on $a$ points each, the Cauchy–Schwarz inequality gives $(\mathcal{N}a)^2/n\le\mathcal{N}a+\mathcal{N}(\mathcal{N}-1)(k-1)$. So if $a^2>n(k-1)$, we have Johnson's bound on the list:

```math
\mathcal{N}\le\mathcal{J}=\left\lfloor\frac{n(a-k+1)}{a^2-n(k-1)}\right\rfloor.
```

**Formats.** A table often has structure: its rows lie over the small field $B$, or some are absent and read as zero, or some are equal. To cover these cases, let the verifier parse any string as a column in a fixed $B$-subspace $\mathcal{W}\subseteq F^{2^h}$. A table is *in format* if its $k$ coefficient vectors lie in $\mathcal{W}$. Interpolation is $B$-linear, so a table that fits the parsed oracle on $k$ points is in format.

### One level

A level has its own $n$, $k$ and $\nu$, with $R\ge 1$ folds, $t\ge 1$ opened columns and $\tau\ge 0$ samples. Its table has $l=R+\nu$ variables. A superscript $+$ marks the next level.

1. **Commit.** The prover sends an oracle $U$ of height $R$, honestly the columns of its table $f$. The verifier draws *samples* $`z_1,\ldots,z_{\tau}\in F^l`$, independent and uniform, or *coded* as in Section 4. The prover sends the *values* $v_p=\tilde{f}(z_p)$, and their *slopes* $s_p$ in the first row variable.
2. **Claim.** The two run a *claim protocol* $\Pi$, which is public-coin, with its messages in the clear. Among its rounds are $R$ *folds*, whose challenges $y_1,\ldots,y_R$ are uniform in $F$. Before $y_i$ the prover has sent the slopes $s_p$ in variable $i$, and after it each value $v_p$ becomes $`v_p+(y_i-z_{p,i})s_p`$. The protocol ends at $y_R$, with some checks and a linear claim $\langle w,g\rangle=v$ about the row $`g=f_{\mathbf{y}}`$ that is left after all $R$ folds.
3. **Hand down.** A fixed $F$-linear bijection writes rows as the tables in the next level's format, which must be an $F$-space. That level runs step 1 on $g$. If its analysis leaves more than one candidate table ($\mathcal{L}^{+}>1$ in Section 3), the verifier then draws a uniform $\zeta\in F$, and the prover sends the *extra value* $g(\zeta)$. The last level instead sends $g$ in the clear.
4. **Test.** This step is the next level's claim protocol, $\Pi^{+}$. In one round, the verifier draws $t$ points $x$ and independent *merging challenges*. It now has several linear equations on $g$: the claim, the $t$ equations $`g(x)=U_{\mathbf{y}}(x)`$, the $\tau$ values at the last $\nu$ coordinates of the samples, and any extra value. It adds them up, giving the claim weight 1 and taking the other weights from the merging challenges. Then $R^{+}$ quadratic sumcheck rounds on the sum are the next level's folds. If $g$ was sent in the clear, the rounds run over all its variables, and the verifier checks the final claim itself.

The weights from the merging challenges are of one of two kinds. Either they are independent and uniform in $F$, and we put $m=1$, or they are distinct positive powers of one uniform challenge, and $m$ is the highest power. The sum is a linear form on tables in format, and it may be extended to all tables in any way that is fixed before the rounds that follow.

In a sumcheck round the true polynomial is $\langle w_Y,f_Y\rangle$, of degree 2 in $Y$, with the weights $w$ folded to match the table. In the Lagrange basis the claim is its sum over $`\{0,1\}`$. In the monomial basis $w_Y=Yw'+w''$, and the claim is its middle coefficient. Either way, the claim fixes one coefficient of the prover's message. Honest tables pass every check.

The points are independent, and are either uniform in $\mathcal{D}$ or *stratified*. Stratified points come in sets, each with one uniform point from every part of a partition of $\mathcal{D}$ into equal *strata*. In both cases all $t$ fall in a fixed set of $\Theta$ points with probability at most $(\Theta/n)^t$. For strata, this is the inequality of arithmetic and geometric means.

### Soundness

A folded tower is a chain of levels, starting at level 0. What it proves is up to the claim protocol of level 0. To be a *witness* is to satisfy some predicate on tables of level 0, which may read any data fixed before the first challenge of $\Pi$.

We call $\Pi$ *sound for tables* if, for each table $f$ in format that is not a witness, each round $i$ has a *bad set* of challenges, which depends on the transcript so far and has density at most $\epsilon_i^{\Pi}$. These sets must ensure that, if no challenge is bad, a check fails or $`\langle w,f_{\mathbf{y}}\rangle\ne v`$.

Our goal is *round-by-round knowledge*, as in Definition 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), with one error for each round. It asks us to call some prefixes of the transcript *doomed*. The empty prefix is doomed, a doomed prefix stays doomed after any message from the prover, and a doomed complete transcript is rejected. If a fresh challenge rescues a doomed prefix and message with probability above the round's error, then a polynomial-time extractor must output a witness from them. Here the statement may be chosen after step 1 of level 0, since that step's bad set will not depend on it.

## 3. From lines to towers

For each level, fix an integer *slack* $j\ge 0$ and an integer *agreement* $a$ with $k+(R+1)j\le a\le n$. They belong to the analysis, and the verifier never computes with them. Put

```math
A=a+(R-1)j,\qquad c=1+\left\lfloor\frac{n-a}{j+1}\right\rfloor.
```

We will start from a row that fits on $A$ points, and undo the folds one at a time. Each step loses at most $j$ points, so every step starts with at least $a$.

At fold $i$, let $U'$ be $U$ folded $i-1$ times. A *survivor* is a pair $(y,g)$ such that the table $g$ fits $`U'_y`$ on at least $a$ points and has the announced values $`v_p+(y-z_{p,i})s_p`$ at the remaining coordinates of the samples. So $g$ is a table that the prover could go on with, if the challenge were $y$.

The fold is *$`(\lambda,D)`$-lined* if, for all values and slopes, there are at most $\lambda$ lines and at most $D$ exceptional challenges such that every survivor at any other challenge has $g=\ell_y$ for one of the lines $\ell$. We fix a choice of lines and exceptions as a function of $U'$, the samples, the values and the slopes. The pair $(\lambda,D)$ may depend on $U'$. Throughout, once a challenge has been bad, we take all later bad sets to be empty.

First we count the challenges at which too many errors cancel.

**Lemma 1 (one line).** For any line $\ell$, there are at most $c$ challenges $y$ such that $\ell_y$ fits $`U'_y`$ on at least $a$ points, more than $j$ of them outside $S(\ell,U')$.

*Proof.* Let $s=|S(\ell,U')|$. Each of the other $n-s$ points fits for at most one challenge, and each challenge that we are counting uses up at least $\max(j+1,a-s)$ of them. If $a-s\ge j+1$, the count is at most $(n-s)/(a-s)=1+(n-a)/(a-s)$. Otherwise it is at most $(n-s)/(j+1)$, and $`n-s<n-a+j+1`$. Both quotients are at most $1+(n-a)/(j+1)$. ∎

Next we chain the folds of a level. A survivor of the last fold lies on a line. That line is itself a table, and is a survivor of the fold before, and so on back to the commitment. We say that a row $g$ *has the last values* if, at the last $\nu$ coordinates of each sample $z_p$, its extension $\tilde{g}$ equals $v_p$ as it stands after the last fold.

**Lemma 2 (chain).** Let every fold be $(\lambda,D)$-lined when it is reached. Let $\Lambda$ be the set of the first fold's lines that fit $U$ on at least $a-j$ points. It is fixed after step 1, and its members are in format. Each fold has a bad set of at most $D+\lambda c$ challenges, and if no challenge is bad, the following holds. Let $g$ be a row that has the last values, and whose set $`S=S(g,U_{\mathbf{y}})`$ has at least $A$ points. Then $g$ is the fold of some $f\in\Lambda$ that fits $U$ on all but at most $Rj$ points of $S$, and unique decoding of each row on $S$ finds $f$.

*Proof.* The $D$ exceptional challenges are bad, and each line $\ell$ adds at most $c$ more. Both the values of $\ell_y$ and the announced values are affine in $y$. If they are different functions, at most one challenge has a survivor on $\ell$, and we call it bad. If they are the same, we call the challenges of Lemma 1 bad. In that case, putting $`y=z_{p,i}`$ shows that $\ell$ has the values from before the fold.

We show by induction on $i$ that a table that has the values after fold $i$, and fits on at least $a+(i-1)j$ points, is the fold of some $f\in\Lambda$ that fits all but $ij$ of those points. Such a table is a survivor, and $y_i$ is not bad. So it is $`\ell_{y_i}`$ for a line $\ell$ that has the earlier values and fits all but $j$ of its points. If $i=1$, then $\ell\in\Lambda$. Otherwise the induction hypothesis applies to $\ell$.

Finally $|S|-2Rj\ge a-(R+1)j\ge k$, so unique decoding on $S$ corrects $Rj$ errors. ∎

The members of $\Lambda$ are the level's candidate tables. Section 4 gives three ways to meet the lemma's hypothesis, with at most $\mathcal{L}$ candidates, an error $\eta$ at the samples and an error $\epsilon$ at each fold. All three need $a^2>n(k-1)$, which in way (ii) follows from $2a\ge n+k$, and $\mathcal{J}$ is Johnson's bound at $a$.

- **Way (i), values.** Take an integer $D\ge 1$. Then $\mathcal{L}=1$ and $\epsilon=(D+c)/q+\eta$, where $`\eta=\sum_{i=1}^{R}\big((q\mathcal{J}/D)^3((l-1)/q)^{\tau}\big)^{1/i}`$. For coded samples, $\tau-3$ replaces $\tau$.
- **Way (ii), unique decoding.** Take $\tau=0$ and $2a\ge n+k$. Then $\mathcal{L}=1$, $\eta=0$ and $\epsilon=\max\big(c,\lfloor 3n/(2a-n-k+1)\rfloor\big)/q$.
- **Way (iii), the count.** Take $\tau=j=0$, and $d_1$ and $N_0$ as in Lemma 5. Then $\mathcal{L}=\mathcal{J}$, $\eta=0$ and $\epsilon=(N_0+d_1c)/q$.

It remains to chain the levels. Call a row $g$ *valid* if $\langle w,g\rangle=v$, it has the last values, and $`|S(g,U_{\mathbf{y}})|\ge A`$. Each level turns a valid row into a witness, and the next level's witnesses are this level's valid rows.

**Theorem 1 (folded towers).** Let each level use one of the three ways, and let the claim protocol of level 0 be sound for tables. Then each prefix has a bad set of challenges, and an extractor maps every accepted transcript with no bad challenge to a witness. The tower has round-by-round knowledge, with these densities of the bad sets as its errors.

| Round | Error |
| --- | --- |
| The samples | $\eta$ |
| Round $i$ of $\Pi$ at level 0 | $\mathcal{L}\epsilon_i^{\Pi}$, plus $\epsilon$ if it is a fold |
| A fold at a later level | $2\mathcal{L}/q+\epsilon$ |
| The challenge $\zeta$ | $\binom{\mathcal{L}^{+}}{2}(k-1)/q$ |
| The points and merging challenges | $((A-1)/n)^t+\mathcal{L}^{+}m/q$, with $\mathcal{L}^{+}=1$ at the last level |
| A sumcheck round on the row sent in the clear | $2/q$ |

The extractor works from the row sent in the clear back to level 0. At each level it finds the set $S$ of Lemma 2 by evaluating the row on $\mathcal{D}$ and folding the oracle, with fewer than $2^Rn$ multiplications for the folds. It then makes $2^R$ unique decodings. Any $k+2Rj\le A$ points of $S$ are enough for these, since they hold at most $Rj$ errors. On an accepted transcript with no bad challenge, its output lies in the set $\Lambda$ of level 0. That set is fixed by the messages and challenges of step 1, and in ways (i) and (ii) it has at most one member.

*Proof.* Section 4 gives the hypothesis of Lemma 2, with $|\Lambda|\le\mathcal{L}$ and the errors $\eta$ and $\epsilon$.

(a) *A valid row gives a witness.* For each $f\in\Lambda$ that is not a witness, add the bad sets of $\Pi$ for $f$. Suppose that no challenge is bad and the checks hold. By Lemma 2, a valid $g$ is the fold of some $f\in\Lambda$. The final claim is true of $f$, so $f$ is a witness.

(b) *The test catches rows that are not valid.* The members of $\Lambda^{+}$ are in format, so each is a row of this level. Two distinct rows have the same value at fewer than $k$ points $\zeta$, and we call $\zeta$ bad if two members agree there. Otherwise at most one member $g$ has the extra value. (If $\mathcal{L}^{+}=1$, there is at most one member to begin with.) If $g$ fits $`U_{\mathbf{y}}`$ on fewer than $A$ points, call the $t$ points bad when they all lie in $`S(g,U_{\mathbf{y}})`$. So only one member is charged for the points.

If they are not bad, every member that is not valid fails one of the merged equations. Its error in the sum is a nonzero polynomial of degree at most $m$ in the merging challenges, whose roots we call bad. Here every member is charged. In a sumcheck round on a false claim, the polynomial sent differs from the true one, and the two agree at no more than two challenges. These are the bad sets that (a) needs at the next level, with "valid" as its predicate.

(c) *The whole tower.* For the row $g$ sent in the clear, use (b) with $`\Lambda^{+}=\{g\}`$. If no challenge is bad and the verifier accepts, then $g$ is valid. Then (a) gives a valid row of the level before, and so on back to a witness at level 0.

Finally we say which prefixes are doomed. Up to and including the message $g$, a prefix is doomed if no challenge has been bad, whether the prover is honest or not. From the next challenge on, we also require that $g$ is not valid or that an earlier check has failed. So a challenge that is not bad rescues a prefix only when $g$ is valid and the checks have passed. The extractor then finds a witness, since it reads nothing later. ∎

An oracle that is recovered from a Merkle tree may have *erased* columns, which the verifier rejects if it opens them. The theorem still applies: read those columns as zero, and an accepted transcript stays accepted.

## 4. Three ways to few lines

### Values

The argument of Section 1 needs one more step for the later folds. Their close tables depend on earlier challenges, which are drawn after the samples. But the two are independent, so we can bound the probability of failure as if the samples came last, and then share it out among the rounds.

**Lemma 3 (values).** Let $a^2>n(k-1)$, and let $D\ge 1$ be an integer. Suppose that each nonzero multilinear polynomial in the last $l-1$ coordinates vanishes at all the samples with probability at most $\kappa$. Put

```math
\eta_1=(q\mathcal{J}/D)^3\kappa,\qquad\eta=\sum_{i=1}^{R}\eta_1^{1/i}.
```

Then the samples and each fold have bad sets of density at most $\eta$, and if no challenge is bad, every fold is $(1,D)$-lined. Independent uniform samples have $\kappa=((l-1)/q)^{\tau}$.

*Proof.* At fold $i$, at most $q\mathcal{J}$ pairs $(y,g)$ fit on $a$ points or more. Take three of them, $(y,g)$, $(y',g')$ and $(y'',g'')$, with $y\ne y'$. Their *defect* is $`g''-\ell_{y''}`$, where $\ell$ is the line through the first two. Let $E_i$ be the event that more than $D^3$ triples have a nonzero defect whose value is zero at every sample.

Suppose that the fold is not $(1,D)$-lined. Then for some values and slopes, every line has survivors off it at more than $D$ challenges. Choose a survivor, a second at another challenge, and a third off their line. There are at least $(D+1)D(D+1)$ ways to do this. The announced values are affine in the challenge, so each of these defects has value zero at every sample, and $E_i$ holds.

The event $E_i$ depends only on $U$, the samples and $`y_1,\ldots,y_{i-1}`$. These $i$ rounds of challenges are independent, so we may fix the folds first. Markov's inequality then gives $\Pr[E_i]\le\eta_1=\theta^i$, where $\theta=\eta_1^{1/i}$. Now take the rounds in their real order, and call the challenge of round $r$ bad if it raises the conditional probability of $E_i$ to $\theta^{i-r}$ or more. By Markov's inequality again, each of these bad sets has density at most $\theta$. After $i$ rounds with no bad challenge, the conditional probability is below 1, so $E_i$ fails. Summing over $i$ gives $\eta$. The value of $\kappa$ for uniform samples is the Schwartz–Zippel lemma. ∎

The sharing is what sets the number of samples. As a function of the field, $\eta_1$ is proportional to $q^{3-\tau}$, and $\eta$ is about its $R$-th root. So $\tau=R+3$ samples bring $\eta$ down to a multiple of $1/q$. The running example has four folds and seven samples, with $a=304{,}852$, $\mathcal{J}=9{,}393$ and $D=776$. Counting the two roots of its sumcheck round, the number of bad challenges in a fold is at most

```math
D+c+2+q\eta<776+6{,}289+2+1{,}123<2^{13}.
```

**Coded samples** save the prover time by fixing two coordinates of each sample, and they cost three more samples. Let $\tau\ge 3$ and $\nu\ge 2$, and fix distinct $`x_1,\ldots,x_{\tau}\in F`$. In each $z_p$, let the same two of the last $\nu$ coordinates be $(x_p,x_p^2+x_p)$, and let all the others be independent and uniform. The four multilinear monomials in these two coordinates have degrees 0, 1, 2 and 3 in $x_p$. So for all but at most three of the $x_p$, a nonzero multilinear polynomial stays nonzero in its other variables. Lemma 3 therefore holds with $\kappa=((l-1)/q)^{\tau-3}$.

### Unique decoding

When $2a\ge n+k$, each challenge has at most one close table, and no samples are needed. The proof runs the Berlekamp–Welch decoder on all the challenges at once, with the challenge as a variable $Y$.

**Lemma 4 (unique decoding with slack).** Let $\tau=0$, $2a\ge n+k$ and $G=\lfloor 3n/(2a-n-k+1)\rfloor$. If more than $G$ challenges have a survivor, then all survivors lie on one line. So a fold is $(0,G)$-lined or $(1,0)$-lined, and at most $\max(G,c)$ challenges are bad.

*Proof.* It is enough to treat each row of the fold separately. So take words $W$ and $W'$, and suppose that for more than $G$ challenges $y$, a polynomial $P_y$ of degree below $k$ fits $W+yW'$ on at least $a$ points. Put $b=n-a$ and $e=a-k$, so that $e-b=2a-n-k\ge 0$ and $e\ge 1$. Put $u=\lfloor b/(e-b+1)\rfloor$, so that $(e+1)(u+1)>b(u+2)$.

*Locate the errors.* Look for polynomials $E_1$ and $E_0$, of degrees at most $(e,u)$ and $(a-1,u+1)$ in $(X,Y)$, such that

```math
E_1(x,Y)\,\big(W(x)+YW'(x)\big)=E_0(x,Y)\quad\text{for all }x\in\mathcal{D}.
```

The $(e+1)(u+1)+a(u+2)$ unknowns outnumber the $n(u+2)$ equations, so there is a nonzero solution. It has $E_1\ne 0$, since otherwise $E_0$ would vanish too. So the points $x$ where $E_1(x,Y)$ is the zero polynomial lie in some set $`\mathcal{D}_0`$ of $e$ points. The polynomial $E_1(X,y)P_y-E_0(X,y)$ has degree below $a$ and has $a$ roots, so it is zero. Hence $E_1(x,y)=0$ wherever $P_y$ misses.

*Find a line.* Each of the $b+k$ points outside $`\mathcal{D}_0`$ is therefore missed at no more than $u$ challenges. So at most $3(b+k)/(e-b+1)$ challenges miss more than $b/3$ of these points, and we discard them. As $n=b+k+e$, more than $3e/(e-b+1)\ge u+1$ challenges remain. Any three of their $P_y$ fit together on at least $n-e-b=k$ points. Their defect vanishes there, so it is zero, and all the remaining $P_y$ lie on one line $\ell$.

*Show that it holds every survivor.* Take $u+2$ of the remaining $P_y$. A point that $\ell$ misses is missed by at least $u+1$ of them, and each misses at most $b$ points. So $\ell$ misses at most $`b(u+2)/(u+1)<e+1`$ points. Any polynomial of degree below $k$ that fits $W+yW'$ on $a$ points therefore meets $\ell_y$ on at least $a-e=k$ of them, and equals $\ell_y$. ∎

### The count

Near the Johnson bound and without samples, close tables can lie on several lines, and we have to allow far more exceptions. The proof runs the Guruswami–Sudan list decoder, again with the challenge as a variable. This gives one polynomial of which every close pair is a root. We then show that each of its irreducible factors either describes a line or accounts for a bounded number of challenges. The lemma holds in every characteristic, which matters because our fields are binary.

**Lemma 5 (count).** Let $\tau=0$ and $d_0=k-1$. Take integers $\omega\ge 1$, $d_1\ge 1$ and $d_2\ge\max(d_1,\omega-1)$, with $\omega a>d_0d_1$ and

```math
(\ast)\qquad\sum_{i=0}^{d_1}(\omega a-d_0i)(d_2+1-i)>n\sum_{i=0}^{\omega-1}(\omega-i)(d_2+1-i).
```

Then every fold is $(d_1,N_0)$-lined, where

```math
N_0=2d_1d_2+d_1(1+4d_0d_2)\frac{n-d_0}{a-d_0}.
```

If $j=0$ and $a^2>n(k-1)$, then also $|\Lambda|\le\mathcal{J}$.

*Proof.* Read the $2^h$ rows of the fold as the coordinates of one row over an extension $F'$ of $F$ of degree $2^h$. The points and challenges lie in $F$, so this preserves fits and lines. So take words $W$ and $W'$ over $F'$, and call a pair $(y,P)$ *close* if $\deg P\le d_0$ and $P$ fits $W+yW'$ on at least $a$ points.

(1) *Interpolation.* Look for a polynomial $E(X,Y,Z)$ in the monomials $X^rY^uZ^i$ with $`r+d_0i<\omega a`$, $i\le d_1$ and $u+i\le d_2$. We ask that it vanish to order $\omega$ on the words: for each $x\in\mathcal{D}$, the polynomial $E(x+T,Y,W(x)+YW'(x)+V)$ should have no term $T^rV^i$ with $`r+i<\omega`$. The coefficient of such a term has degree at most $d_2-i$ in $Y$. So $(\ast)$ says that the unknowns outnumber the equations, and there is a solution $E\ne 0$.

For a close pair, $E(X,y,P)$ has degree below $\omega a$ and has $a$ roots of order $\omega$. It is therefore zero, so some irreducible factor of $E$ vanishes at the pair. We count for each factor separately, since degrees add over the factors. A factor without $Z$, of degree $\delta_2$ in $Y$, accounts for at most $\delta_2$ challenges.

(2) *One factor.* Write any other factor as $\Phi(X,Y,Z^{\varpi})$, where $\varpi$ is the largest possible power of the characteristic. Let $\Phi$ have degree $\delta_2$ in $Y$ and degree $\delta_1\ge 1$ in its last variable $\mathsf{Z}$. Then $\Phi'=\partial\Phi/\partial\mathsf{Z}$ is nonzero. Also $\Phi$ is irreducible, and by Gauss's lemma it stays so over $F'(X,Y)$. A close pair on this factor gives a zero $(y,P^{\varpi})$ of $\Phi$ over $F'[X]$.

Our tool is the resultant. If $\Phi$ does not divide a polynomial $M$, their resultant in $\mathsf{Z}$ is nonzero, and it vanishes at the $y$ of every common zero. Its degree in $Y$ is at most $`\delta_2\deg_{\mathsf{Z}}M+\delta_1\deg_YM`$, which therefore bounds the number of challenges with a common zero. Taking $M=\Phi'$, we discard the at most $2\delta_1\delta_2$ challenges at which $\Phi$ and $\Phi'$ have a common zero.

(3) *Lifting.* At the remaining pairs the root is simple, so $\Phi$ determines its whole Taylor series. We use this to write "$`P`$ fits at $x$" as a polynomial equation $M_x=0$ that is the same for every pair. Expand

```math
\Phi(X+T,Y,\mathsf{Z}+V)=\sum_{u,i}\Phi_{u,i}T^uV^i,\qquad P(X+T)^{\varpi}=P^{\varpi}+\sum_{r=1}^{\varpi d_0}\gamma_rT^r,
```

so that $`\Phi_{0,1}=\Phi'`$. Substituting the root gives zero. Its coefficient of $T^r$ is $\Phi'\gamma_r$ plus terms $`\Phi_{u,i}\gamma_{r_1}\cdots\gamma_{r_i}`$, with $2u+i\ge 2$, all $`r_s<r`$ and $\sum r_s=r-u$. Multiply this by $`\Phi^{\prime\,2r-2}`$. By induction on $r$ we get $`\Phi^{\prime\,2r-1}\gamma_r=\Gamma_r(X,y,P^{\varpi})`$, for a polynomial $\Gamma_r$ that depends only on $\Phi$. It is a signed sum of products, each of $1+(2u+i-2)+\sum(2r_s-1)=2r-1$ of the polynomials $`\Phi_{u,i}`$, and these have degrees at most $(\delta_2,\delta_1)$ in $(Y,\mathsf{Z})$. With $\beta=2\varpi d_0-1$, put

```math
M_x=\Phi^{\prime\,\beta}\big(\mathsf{Z}-W(x)^{\varpi}-Y^{\varpi}W'(x)^{\varpi}\big)+\sum_{r=1}^{\varpi d_0}\Gamma_r\Phi^{\prime\,\beta-2r+1}(x-X)^r.
```

Its degrees are at most $(\beta\delta_2+\varpi,\beta\delta_1)$. Putting $T=x-X$ in the series shows that its value at $(y,P^{\varpi})$ is $`\Phi^{\prime\,\beta}\big(P(x)-W(x)-yW'(x)\big)^{\varpi}`$, which is zero exactly when $P$ fits at $x$.

(4) *A line, or few challenges.* Let $I$ be the set of points $x$ for which $\Phi$ divides $M_x$. Every remaining pair on this factor fits on $I$. If $|I|>d_0$, they all lie on the line that interpolates $W$ and $W'$ at $k$ points of $I$.

Otherwise, fix one pair for each challenge. Each fits at least $a-|I|$ of the $n-|I|$ points outside $I$. By the resultant, such a point fits for at most $2\beta\delta_1\delta_2+\delta_1\varpi\le\delta_1\varpi(1+4d_0d_2)$ challenges. So the factor has at most $(n-d_0)/(a-d_0)$ times that many challenges. Summing over the factors, with $\sum\delta_1\varpi\le d_1$ and $\sum\delta_2\le d_2$, gives at most $d_1$ lines and $N_0$ exceptions.

For the last claim, the members of $\Lambda$ fit $U$ on at least $a-j=a$ points, so Johnson's bound applies. ∎

We call the integers $(\omega,d_1,d_2)$ a *certificate*. We find good ones by search, but there is also a closed form, after Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). If $a\ge(1+\frac{1}{2\omega})\sqrt{nd_0}$, put $\chi=(\omega+\frac{1}{2})\sqrt{n/d_0}$, which is at most $\omega a/d_0$. Then $d_1=\lceil\chi\rceil-1$ and $d_2=\lceil\chi^2/3\rceil$ complete a certificate, because the sums over $0\le i\le d_1$ satisfy $\sum(\chi-i)\ge(\chi^2+\chi)/2$ and $\sum i(\chi-i)\le\chi^3/6$. At low rates $k/n$, this makes $N_0$ at most about $\frac{4}{3}(\omega+\frac{1}{2})^3n^2/k$. Way (i) has about $D+n/j$ bad challenges instead, which is why it can make do with a smaller field.

## 5. Applying the theorem to the tower design

The tower design has four kinds of proof, which [the page on its block proof](short-tower-block.md) describes. A wallet makes two *wallet proofs*, V for value and S for spend authority. V verifies a *history proof*, which shows that a note was not spent in the part of the chain that validators have pruned. A *batch* verifies 1,024 pairs of wallet proofs, and the *block proof* verifies up to 64 batches. One *circuit file*, identified by its hash, holds their circuits and sizes.

The history proof, batch and block proof are folded towers, and the wallet proofs use a different test. The values of way (i) single out one candidate table, so they are the *pins* of that page. Some of these proofs are masked, for zero knowledge, and all are made non-interactive with a hash.

### Masks

The block proof's masks all fit inside its table's format and its claim protocol, so Sections 3 and 4 never see them. Some masks are uniform blocks inside the rows, and these are simply part of the table. There is also one uniform row $P$ over $F$, committed beside the 128 rows over $B$. We read it as 128 equal rows, which double the table along a new row variable that is folded last. This is a format, and in the Lagrange basis the equal rows fold to $P$.

Up to the seventh fold, most field elements that the prover sends carry *pads*, which are read from the table. Only the values, the slopes and 34 other elements go without. Once the table is fixed, a padded element plus its pad is a message of the unmasked protocol. The verifier cannot run a check on padded elements, so the check becomes a *residual*: the difference of its two sides, which the prover must show to be zero. The early pads are dealt with by one of the claims inside $\Pi$.

After the seventh fold, one claim and three residuals remain, and they are affine in $P$. Powers of one challenge merge them, with three bad challenges, into $\langle w',f'\rangle+\langle w'',P\rangle=v$, where $f'$ is the fold of the rows over $B$. This is a sum over the last row variable, so the eighth fold is an ordinary quadratic round. Theorem 3 of [the page on the inner protocols](tower-inner-protocols.md) covers this claim protocol.

### Cosets and reading rules

For the sake of hiding, a wallet proof stores a column $u$ as $(s,u+Hs)$, with a salt $s$ and a matrix $H$ that is sent before the first challenge. So a column is represented by any member of a *coset* of the graph of $H$. Level 0 of the block proof does the same. The history proof reads the point $x$ at a position that depends on a message sent before its Merkle roots (Lemma 6 of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md)). In both cases $U$ is a fixed function of data that precede the level's first challenge, so no error changes. Proposition 4 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) makes the same argument for cosets.

### Wallet proofs

In place of folds, the wallet proofs use [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), which lets them go below the Johnson bound. It combines the rows with weights that are polynomials, sends the result in the clear, and extracts the rows as fractions. We quote what Section 6 needs, in that page's letters.

The rows $U_1,\ldots,U_w$ are words over $B$, and an *offset* $U_0$ is a word over a field $K\supseteq B$. The weights are $`z_i=\sum_{j=0}^{r}\xi_j\alpha_j^{i-1}X_j`$, where the *seeds* $\xi_j,\alpha_j\in K$ are uniform and $X_0,\ldots,X_r$ is a fixed basis of the polynomials over $K$ of degree at most $r$. Let $A\ge\max(k+2r+1,k+3r)$. Theorem 1(b) of that page says that, except with probability

```math
(w/|K|)^{r+1}\binom{n}{k+2r+1}\Big/\binom{A-r-1}{k+r}
```

over the seeds, the following holds. If a response $g$ of degree below $k+r$ equals $U_0+\sum z_iU_i$ on $A$ or more points, then $DU_i=P_i$ at those points, for polynomials with $D\ne 0$, $\deg D\le r$ and $`\deg P_i<k+r`$. The fractions $P_i/D$ are unique.

Its Theorems 2 and 3, with $B_0=B$ and $\beta=1$, turn this into a protocol. The prover sends $g$, runs an inner protocol that is sound for fixed arrays (the counterpart of being sound for tables), and sends a polynomial $h$ of degree below $H$. The verifier draws $\zeta$ from a set $F^{\circ}$, the prover sends $g_2$ of degree below $k_2$, and the verifier tests $t$ points. The seeds have the error above, and the inner protocol keeps its own errors. The error is $(H+r-1)/|F^{\circ}|$ at $\zeta$, and $((\max(A,k_2+r)-1)/n)^t$ at the points, where a merging challenge adds its own error.

In the wallet proofs, $B$, $K$ and $F$ have $2^{16}$, $2^{64}$ and $2^{128}$ elements, and $F^{\circ}=F\setminus K$, since a $\zeta$ in $K$ is refused. They take $H=k/16$ and $k_2=k+127$, in the test's dual form, and their merging error is $t/|F|$. Their 25 points come from 25 strata of $2^{11}$ points.

### Last levels

The block proof, batch and history proof all end by sending a row in the clear, as in Theorem 1. In outline, that row can also be replaced by the protocol in Sections 4 and 5 of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md). Its witnesses are then the valid rows, its inner protocol is $\Pi^{+}$, and its response is sent before the points are drawn. Theorem 2 of [our masked proof over many wallet proofs](../recursion/masked-wallet-aggregation.md) writes out one such level.

### Hashing

When a hash supplies the challenges, a round with error $\epsilon$ and $\mathsf{g}$ bits of grinding fails with probability at most $2^{-\mathsf{g}}\epsilon$ for each query to the hash, modeled as a random oracle (Theorem 5 of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md)). Challenges that Section 2 draws together form one round with one bad set, and must be derived from all the earlier messages. From the first challenge of $\Pi$ on, they must also be derived from the statement and any other data that the witness predicate reads, since the bad sets of $\Pi$ depend on these.

The theorem just cited is stated for one Merkle root, but its proof covers any number, with at most one in each message. Take its hash format with $\mathsf{L}$-bit digests, a predicate that does not call the hash, and $\mathcal{Q}$ classical queries by attacker and verifier together. If every round has error at most $\bar{\epsilon}$ after grinding, then the probability that the verifier accepts and the extractor, given the queries, finds no witness is at most $\mathcal{Q}\bar{\epsilon}+3\mathcal{Q}^2/2^{\mathsf{L}+1}$. Section 7 says what Lean proves of this bound.

[The page on extraction in the tower design](../recursion/short-proof-tower.md) builds on such errors, with one hash ideal at a time, and covers quantum attackers too. The first of the three conditions in its Section 4 asks for bad sets for the whole proof, with the claim protocol and erased columns included. Given a claim protocol that is sound for tables, our Theorem 1 supplies them. That page treats the way in which the block proof uses its hash.

Theorem 5 of [the page on the inner protocols](tower-inner-protocols.md) treats the other three proofs against classical attackers, with each proof's hash ideal on its own tagged inputs. The batch and the history proof use keyed BLAKE3 under public keys and counters, so their figures [assume that such calls act as a random oracle](../systems/hash-modes.md).

## 6. The levels of the tower design

Theorem 1 turns the soundness of a level into arithmetic. Given the level's sizes, we choose $a$, $j$ and $D$, and compute the error of each round. We do this for the tower design, and then ask how much of the result could have been had from published bounds.

### The 31 levels

The batch has four levels, and the history proof has three. The block proof's formats 0 to 6 have three or four each, which makes 31 in all.

The sizes are those of the main circuit file (Appendix F of [the page on the block proof](short-tower-block.md)), and for the history proof those of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md). All 31 [match the levels read from that file](../../code/systems/proof-tower-machine-checks/rounds.out). We assume that each level sends its messages in the order of Section 2, which the counts of words before each challenge there bear out. The second Lean development of Section 7 analyzes its own text of the design's verifiers, with its own agreements (the output linked above lists $A=1{,}886$ for V, where this page uses 1,878) and weaker constants.

All three proofs place the domain and the 128 level-0 rows over $B=\mathrm{GF}(2^{32})$, and each point is read from challenge bits that no other point uses. For the block proof and the batch, $q=2^{128}$. Their domains have power-of-two sizes, and their points are stratified, with a set of $2^i$ points for each set bit $i$ of $t$. They fold in the Lagrange basis and merge with independent weights. The history proof samples one point per stratum from $t$ strata, which hold $2^{15}$, $2^{14}$ and $2^{13}$ points at its three levels. It uses $q=2^{192}$, folds in the monomial basis, and merges using powers of a single challenge, with $m=t+1$. Its 128 rows are committed two at a time over $\mathrm{GF}(2^{64})$, and only 13 of its 16 rows are present at level 1.

The target is 132 bits per round, or 140 for the history proof. An attacker making $2^{128}$ queries to an ideal hash then hits a bad challenge with probability at most $2^{-4}$ or $2^{-12}$, respectively. At that query count, the larger term is the one for collisions among 256-bit digests. Once that term is included, the Lean-checked hashing bound remains under 1/2 up to $2^{127}$ queries and gives no guarantee at $2^{128}$.

Every level meets its target. The table shows the fewest bits in each group of levels, rounded down, as [our script](../../code/short-proofs/folded-tower-openings/level_bits.py) computes them in exact arithmetic. The figure for a fold includes the two roots of its sumcheck round. Appendix A lists the levels one by one.

| Group | Levels | Way | $R$ | $\tau$ | Bits at the samples or $\zeta$ | Bits at the folds | Bits at the points |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Block proof, level 0 | 7 | (i) | 8 | 14, coded | 135.91 | 132.00 | 133.09 |
| Block proof, later levels | 17 | (i) | 3 or 4 | 6 or 7 | 134.24 | 132.00 | 132.12 |
| Batch, level 0 | 1 | (ii) | 7 | 0 | – | 132.00 | 132.91 |
| Batch, later levels | 3 | (i) | 4 | 7 | 134.37 | 132.00 | 132.83 |
| History proof | 3 | (iii) | 7, 4, 4 | 0 | 165.2 | 158.1 | 140.29 |

In the block proof and the batch, the folds stand at 132.00 because we take the slack as small as that target allows. This keeps $A$ low, and whatever margin a level has shows at the points. On five of these 28 levels, it is enough to open one column fewer. The sumcheck rounds on the row sent in the clear have error $2/q$, and 5 bits of grinding bring them to 132 as well.

[We also compute](../../code/short-proofs/folded-tower-openings/totals.py) some totals. Without grinding, the weakest round at the samples, folds and points of the 28 levels has 111.1 bits, and the errors of these rounds add up to at most $2^{-109.6}$ for one block proof or batch. Grinding in them costs the honest prover $2^{21.0}$ hashes on average for a batch, and $2^{21.6}$ to $2^{23.2}$ for a block proof. On any of the 31 levels the extractor decodes from at most 1,438,672 points, of an oracle of at most 8.9 GB before salts. Appendix A of [the page on the block proof](short-tower-block.md) states what we assume of the decoder's cost.

The values and their slopes take $\tau(R+1)$ field elements. That is 2,016 bytes at level 0 of the block proof, and 384 or 560 bytes at a later level.

The history proof draws no samples, and relies on its larger field instead. Its lists call for an extra value at each of its first two levels, and it grinds only at the points. The table uses the agreements chosen on the page on pruned epochs, which leave the folds with bits to spare. Lowering $a$ trades some of them for bits at the points, and every round then has at least 143.7.

The wallet proofs meet the target too. The formulas of Section 5 give both at least 132.46 bits at the seeds, 132.91 at $\zeta$ and 132.16 at the points.

### The claim protocols

It remains to supply the claim protocol of each level 0, and the inner protocol of the wallet proofs. We import their soundness from Theorems 1 to 4 of [the page on the inner protocols](tower-inner-protocols.md). Each of their bad sets is the set of roots of a polynomial, whose degree $\Delta$ is given in Section 7 or Appendix A there. The folds have $\Delta=2$, which the figures above already count.

In the block proof, the batch and the wallet proofs, each of the remaining rounds has at least $\lceil\log_2\Delta\rceil+4$ bits of grinding, which brings it to 132. The history proof must follow all its $\mathcal{L}=33$ candidate tables. Its worst round has $\Delta=2^{31}$, so the error is $33\cdot 2^{31}/2^{192}$, which leaves 155.9 bits.

### Folded levels under published bounds

Keep each level's columns and grinding, and replace the lemmas of Section 4 by published bounds. On ways (ii) and (iii), the levels still meet their targets.

For level 0 of the batch, the bound of $n$ bad challenges by [Ben-Sasson et al. (2020)](https://eprint.iacr.org/2020/654) gives 121.9 bits. The later bound of [Ben-Sasson et al. (2025)](https://eprint.iacr.org/2025/2055) allows for slack, and can stand in for Lemma 4. We use it as stated in Theorem 4.9(2) of [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680), which here needs $2a>n+k$ and $3(n-a)>n-k$. If more than

```math
\frac{n(a-k)}{(n-a)(2a-n-k)}
```

challenges have a survivor, it gives each row of the fold a line that misses at most $a-k$ points. Every survivor meets that line on $k$ points, and so lies on it. At our sizes this threshold is about a third of Lemma 4's $G$. The folds keep 132.00 bits, and the points rise from 132.91 to 133.1.

For the history proof, Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) can stand in for Lemma 5. Apply it over the extension $F'$ from that lemma's proof. Outside the theorem's exceptional challenges, every survivor is the fold of a table that fits on $a$ points, so $\mathcal{J}$ lines suffice. We use the exact form of their count, which is written out in Section 2 of [the page on a self-verifying proof's coding step](self-verifying-proof-coding.md). The folds have 156.5 bits in place of 158.1, and the points keep 140.29. With $a$ tuned, every round has at least 143.8. That is above the 143.7 under Lemma 5 only because our search there stops at a larger $a$. At the same $a$ on the weakest level, Lemma 5 gives the folds 145.3 bits in place of 143.8.

Way (i) is where our analysis gains. Theorem 5.12 and Lemma 5 make no use of the values. With $a$ chosen to balance the folds against the points, they give the weakest level of each group the following bits.

| Group | Theorem 5.12 | Lemma 5 alone | Way (i) |
| --- | --- | --- | --- |
| Block proof, level 0 | 111.7 | 113.8 | 132.0 |
| Block proof, later levels | 108.9 | 114.8 | 132.0 |
| Batch, later levels | 114.8 | 116.0 | 132.0 |

Over all 27 levels, Theorem 5.12 gives 108 to 115 bits, and Lemma 5 gives 113 to 119. Lemma 5 is ahead only because we search for its certificates. With the same certificates, Lemma 5.3 of their paper agrees with it to within 0.1 bit. So way (i) adds 12 to 18 bits to a tuned count.

These figures charge nothing for lists in the claim protocol, in the merging or at $\zeta$. At the list sizes that Lemma 5 leaves, a $\zeta$ without grinding would have only 102 to 109 bits.

### Wallet proofs under published bounds

The gap is much wider for [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md). In the wallet proofs, its seeds come from a field of only $2^{64}$ elements, without grinding, and its agreement is far below the Johnson bound. For V it is 1,878 points, against $\sqrt{n(k+r)}\approx 8{,}700$ for a response of degree below $k+r$. Theorem 1(b) of that page reaches 132 bits there by using all $r+1$ pairs of seeds $(\xi_j,\alpha_j)$ together.

To apply published bounds, we raise $A$ and look at a single pair. The powers of $\alpha_j$ combine the words $X_jU_i$, and $\xi_j$ adds the result to everything else. Both steps are ordinary random combinations, which have *mutual correlated agreement*: apart from a few bad challenges, if the combination is a codeword on a large set, then so is each of its parts. One good $\alpha_j$ is enough, and we may look for it among $s$ pairs.

**Lemma 6 (seed pairs).** Take the letters of "Wallet proofs" in Section 5, with a domain $\mathcal{D}\subseteq B$ of $n$ points. Put $Q=|K|$ and $N=k+r$, and let $w\ge 2$ and $`k+2r<A\le n`$. A word $\mathcal{D}\to K$ is a *codeword on* $T\subseteq\mathcal{D}$ if it equals a polynomial of degree below $N$ there. Call $\theta\in K$ *bad* for words $W_0,\ldots,W_d$ if $\sum\theta^iW_i$ is a codeword on a set of $A$ or more points on which some $W_i$ is not. Let $E_d$ bound the number of bad $\theta$ for all such words.

Then for each $s$ with $1\le s\le r+1$, the conclusion of the test's Theorem 1(b) holds, with $D$ and the $P_i$ over $B$, except with probability

```math
E_1/Q+(E_{w-1}/Q)^s.
```

So the test's Theorems 2 and 3 hold with this error at the seeds.

*Proof.* Let $`\mathcal{B}_j`$ be the bad set of the words $X_jU_1,\ldots,X_jU_w$, with products taken point by point. It is fixed before the seeds. The $\alpha_j$ are independent, so the probability that $`\alpha_j\in\mathcal{B}_j`$ for all $`j<s`$ is at most $`(E_{w-1}/Q)^s`$. Otherwise, let $j$ be least with $`\alpha_j\notin\mathcal{B}_j`$. This choice depends on no $\xi$, so $\xi_j$ stays uniform when we fix all the other seeds. Then $U_0+\sum z_iU_i=W+\xi_jW'$, for fixed words $W$ and $W'=\sum_i\alpha_j^{i-1}X_jU_i$.

Suppose that $\xi_j$ is none of the at most $E_1$ bad values for $W,W'$, and let the response $g$ equal $W+\xi_jW'$ on a set $T$ of at least $A$ points. Then $W'$ is a codeword on $T$. So is each $X_jU_i$, because $`\alpha_j\notin\mathcal{B}_j`$. Hence the equations $DU_i=P_i$ on $T$ have a solution over $K$, with $D=X_j$.

These equations are a homogeneous linear system over $B$. So we can write the solution in a $B$-basis of $K$, and any component with $D\ne 0$ is a solution over $B$. For two solutions, $`D'P_i-DP'_i`$ has degree below $k+2r$ and vanishes on $T$, so the fractions are unique. Theorems 2 and 3 use Theorem 1(b) only through this conclusion. ∎

Two bounds supply $E_d$.

- **(U), unique decoding.** If $2A>n+N$, we can take $E_d=nd$. This is Corollary 4.11 of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), who derive it from Theorem 6.1 of [Ben-Sasson et al. (2020)](https://eprint.iacr.org/2020/654). It is also Lemma 3 of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), with $N$ for $k$ and $r'=n-A$.
- **(J), up to the Johnson bound.** [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) prove such a bound in their Lemma 5.3. We take its slightly looser form $E$ from Part 1 of the theorem in [our short proof](johnson-correlated-agreement.md), for polynomials of degree at most $N-1$, agreement $A$ and $d+1$ words.

We apply them to eight uses of the test. V and S are the tower design's wallet proofs. The other six belong to our recursive design, which checks payments inside proofs that anyone can merge. V′ and S′ are the wallet proofs of its bounded-depth variant (Theorem 3 of [the page on its inner proofs](recursive-inner-proofs.md)). The last four are the shapes of proof in its 81 kB variant (Theorem 1 of [the page on the self-verifying proof](../recursion/self-verifying-proof-format.md)): Pool is the mergeable proof, Seal is the block proof, Big merges many proofs at once, and Mid leads from Big back to Pool. They run the test as their last level, with $|F|=2^{192}$, $U_0=0$ and that page's $k^{+}$ for $k_2$. The two theorems just cited use Theorem 1(b) only through its conclusion, so Lemma 6 can replace it.

Only the seeds and the points depend on $A$, and every other round keeps 132 bits or more. The seeds have $Q=2^{64}$ and no grinding. We always have $A\ge k_2+r$, so with $\mathsf{g}$ bits of grinding the points have $\mathsf{g}-\log_2\big(((A-1)/n)^t+t/|F|\big)$ bits.

Under (U) we take $s=1$ and $A=\lfloor(n+N)/2\rfloor+1$, and show the bits of both rounds. Under (J) we choose $A$ to balance the two, and show the weaker. A dash means that we found nothing better than (U). [A second script](../../code/short-proofs/folded-tower-openings/seed_pairs.py) lists the agreements and certificates, and computes the table in exact arithmetic.

| Proof | $n$ | $N$ | $w$ | $t$ | $\mathsf{g}$ | (U), seeds | (U), points | (J), $s=1$ | (J), $s=2$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| V | 51,200 | 1,472 | 644 | 25 | 13 | 39.0 | 36.9 | 37.2 | 45.6 |
| S | 51,200 | 1,578 | 596 | 25 | 15 | 39.1 | 38.9 | – | 45.8 |
| V′ | 53,248 | 1,792 | 644 | 26 | 17 | 38.9 | 41.7 | – | 46.1 |
| S′ | 55,296 | 1,930 | 596 | 27 | 15 | 39.0 | 40.6 | – | 46.0 |
| Pool | 131,072 | 597 | 96 | 16 | 16 | 40.4 | 31.8 | 38.8 | 44.6 |
| Seal | 229,376 | 608 | 48 | 14 | 20 | 40.6 | 33.9 | 39.3 | 44.2 |
| Big | 16,384 | 1,057 | 48 | 32 | 14 | 44.4 | 43.1 | – | 47.3 |
| Mid | 43,008 | 738 | 96 | 21 | 16 | 42.0 | 36.4 | 40.2 | 46.0 |

So from one pair of seeds, published bounds guarantee the wallet proofs 37 to 39 bits per round. They guarantee the four last levels 38 to 43, or 31 to 43 by (U) alone. Taking $s=2$, which we call the *product over seed pairs*, gives the wallet proofs 45 to 46 bits and the last levels 44 to 47. More pairs do not help, because the term $E_1/Q$ then dominates. Allowing some slack in the step with $\xi_j$ reaches 52 to 55 bits, for an extractor that list-decodes (Appendix F of [the page on the graded tower](graded-tower-seal.md)).

These are all weaker guarantees for the same protocols. With the same grinding counted, the test's own Theorem 1(b), which is [proved in Lean](../../lean/short-proofs/reed-solomon-polynomial-multipliers) (`basic_powers_form`), gives each of the eight at least 132 bits in both rounds, at the agreements that Appendix A and the two theorems cited above choose.

### Other folded levels

The recursive design's 81 kB variant also folds, by way (iii) with $q=2^{192}$ (Section 4 of [the page on the self-verifying proof](../recursion/self-verifying-proof-format.md)). At level 0 of Pool and Seal, the points have 132.00 bits. Lemma 5 gives their folds 144.6 and 152.1 bits with the certificates listed there, and 144.8 and 152.3 with the best that our script finds, (294, 1465, 289712) and (38, 331, 8904).

Two options of the tower design use way (i) on levels that are not among the 31. One puts a single proof over the wallet proofs, in place of batches and block proof. Its plain form ends with a row in the clear, and the last level of its masked form follows the outline in Section 5. Appendix B of [the page on the block proof](short-tower-block.md) describes it under "The seal", and for the masked form assumes that its commitment levels meet $2^{-132}$. The other uses *ranked merges*, which are merge proofs stacked to a fixed depth (Section 20 of [the specification](../systems/tower-specification.md)). Their round errors are part of Assumption RN in Section 2 of [the page on a short block proof over three back ends](../recursion/terminal-proof-joins.md).

## 7. Uniform points, Lean and prior work

### Uniform points

Theorem 1 needs points that are exactly uniform, in the domain or in their strata. A 64-bit number reduced modulo $n$ is uniform only if $n$ is a power of two. The 31 levels and the wallet proofs avoid such reductions. Our [masked proof over many wallet proofs](../recursion/masked-wallet-aggregation.md) does draw its points in this way, and Theorem 2 of its page covers them.

The bias is tiny. Each point has probability at most $1/n+2^{-64}$, so the error at the points grows by a factor of at most $(1+n/2^{64})^t$. For $n\le 2^{25}$ and $t\le 2^8$, that costs less than $10^{-9}$ of a bit.

### Lean

Lemmas 1 to 5 and Theorem 1 are [proved in Lean](../../lean/short-proofs/folded-tower-openings/README.md), with the constants given here and without running times. Theorem 1 is proved for any depth, any mix of ways, formats and bases, and any claim protocol that is sound for tables. Lemma 2 has one bound for all the folds of a level, and Lemma 3 is for distributions with rational probabilities. Lean also checks the arithmetic of the 31 levels, and constructs towers of those sizes that meet the hypotheses, with plain sumcheck as the claim protocol and no strata. It joins these towers to the bound for hashing in Section 5, for an abstract hash format that is shown to exist but is not the design's (`tower_rbr_hashed`). It does not cover Lemma 6, the published bounds, the pads or the tower design's own claim protocols.

Given Theorem 1(b) of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), Lean proves that the outline for last levels in Section 5 is sound, provided that the sumcheck gives each committed symbol a position of its own. The recursive design instead reads three 64-bit symbols as one 192-bit element. Its last levels, and the wallet proofs' merged check, have their own Lean statements in Section 10 of the test's page.

[A second Lean development](../../lean/short-proofs/tower-inner-protocols/README.md) includes the claim protocols, and is tied to the circuit file and its hash modes (Appendix D of [the page on the block proof](short-tower-block.md)). Its hypothesis is a mechanical check of that file, which runs as compiled code and [passes](../../code/systems/proof-tower-machine-checks/test.out) ([the page on the machine checks](../systems/proof-tower-machine-checks.md)). It has weaker constants, so it analyzes the levels with other choices of $a$, $j$ and $D$. It too reaches an error of $2^{-132}$ per round for the block proof, the batch and the wallet proofs. For the history proof it reaches $2^{-140}$, with a witness among the at most 33 candidate tables.

### Prior work

The recursion from level to level is that of Ligerito, in Section 6 of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). Taking a sumcheck's challenges as the folds is the idea of BaseFold, by [Zeilberger, Chen and Fisch](https://eprint.iacr.org/2023/1705), and [Haböck](https://eprint.iacr.org/2024/1571) analyzes it for Reed–Solomon codes up to the Johnson bound. [Goyal and Guruswami](https://eprint.iacr.org/2025/2054) also derive proximity gaps from a property about lines, which they call line decodability. We use lists and out-of-domain values as [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) do in WHIR, and as [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) do for interleaved codes. The extra value is Lemma 4.5 of STIR, also by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). Extracting from the last level backward follows [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753).

Way (i) owes most to DEEP-FRI. For one fold and one value, the count in Lemma 3 is that of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), in their Theorem 4.1 and Lemma 4.6. At a slack of $\varepsilon n$, their error is $\max\big(2\mathcal{J}(k/q+\varepsilon)^{1/3},4/(\varepsilon^2q)\big)$, and their Remark 4.2 improves it with a sample from an extension field. Their Lemma 3.1 needs no values and has only $2/\varepsilon^2$ bad challenges, but it asks for an agreement of about $n(k/n)^{1/3}$. On our 27 levels, that leaves the points 94 to 100 bits at best. [Guo et al.](https://eprint.iacr.org/2024/1595) fold with out-of-domain values in DeepFold, drawing a new point in each round. In ReedWeave, [Jia et al.](https://eprint.iacr.org/2026/2147) draw one point after the commitment, as we draw our samples, and their Lemma 5 and Theorem 5 carry its value through the folds, given mutual correlated agreement.

Way (ii) is the bound of [Ben-Sasson et al. (2025)](https://eprint.iacr.org/2025/2055) with a weaker constant. Theirs is a maximum of two terms. One is the threshold shown in Section 6, and the other, for a line that may miss $n-a+j+1$ points, is our $c$ before rounding.

Way (iii) follows Lemma 5.3 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and both descend from [Ben-Sasson et al. (2020)](https://eprint.iacr.org/2020/654). In closed form, Theorem 5.12 of Dao, Kominers and Thaler gives fewer than $\frac{8}{3}n^2(\omega+\frac{1}{2})^3/(k-1)$ bad challenges over any field, for $\omega\ge 3$ and $a\ge(1+\frac{1}{2\omega})\sqrt{n(k-1)}$. The mutual form of correlated agreement up to the Johnson bound is due to [Haböck](https://eprint.iacr.org/2025/2110) and to [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051). [Jo](https://eprint.iacr.org/2026/891) shows that such bounds pass from one row to many without loss. Earlier, [Diamond and Gruen](https://eprint.iacr.org/2024/1351) showed that proximity gaps do so within unique decoding, where [Diamond and Posen](https://eprint.iacr.org/2023/630) had analyzed combining $2^R$ rows with $R$ challenges.

Within these notes, Theorem 1 is modeled on Theorem 1, Proposition 1 and Corollary 1 of [the page on small-field rows](multilevel-reed-solomon-rows.md). Its Lemma 4 is way (i) with the first slopes sent later, and its Section 6 also uses coded samples.

## Appendix A. The levels one by one

These tables are computed by [the script of Section 6](../../code/short-proofs/folded-tower-openings/level_bits.py), with bits rounded down.

**The batch and the block proof.** "Block 5.1" is level 1 of the block proof in format 5. Level 0 of the batch uses way (ii), and has no samples. Every other level has $R+3$ samples, except that level 0 of the block proof has $R+6$ coded ones. The two figures under $\mathsf{g}$ are the bits of grinding at the samples and folds, and then at the points. Every fold has at least 132.00 bits. The last column balances the folds against the points under Lemma 5 alone, as in Section 6.

| Level | $R$ | $l$ | $\log_2n$ | $k$ | $t$ | $\mathsf{g}$ | $a$ | $j$ | $D$ | $\mathcal{J}$ | Bits at the points | Bits by Lemma 5 alone |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| batch 0 | 7 | 27 | 21 | 753,664 | 204 | 15, 20 | 1,426,945 | 327 | – | – | 132.91 | – |
| batch 1 | 4 | 20 | 19 | 47,104 | 67 | 15, 17 | 157,355 | 270 | 294 | 888 | 132.83 | 116.0 |
| batch 2 | 4 | 16 | 17 | 2,944 | 43 | 15, 17 | 19,688 | 77 | 256 | 1,172 | 133.88 | 118.0 |
| batch 3 | 4 | 12 | 15 | 184 | 32 | 15, 16 | 2,458 | 19 | 194 | 1,648 | 134.53 | 119.6 |
| block 0.0 | 8 | 25 | 20 | 23,040 | 42 | 17, 19 | 155,447 | 118 | 168 | 24,672 | 134.34 | 117.2 |
| block 0.1 | 4 | 17 | 20 | 1,440 | 24 | 17, 19 | 38,899 | 152 | 675 | 9,283 | 132.65 | 117.0 |
| block 0.2 | 3 | 13 | 16 | 180 | 28 | 15, 16 | 3,456 | 48 | 337 | 1,008 | 133.76 | 118.9 |
| block 1.0 | 8 | 25 | 21 | 44,800 | 41 | 17, 21 | 306,561 | 236 | 147 | 18,713 | 134.42 | 116.4 |
| block 1.1 | 4 | 17 | 19 | 2,800 | 31 | 17, 19 | 38,334 | 73 | 588 | 9,253 | 135.72 | 118.3 |
| block 1.2 | 4 | 13 | 19 | 175 | 20 | 17, 18 | 9,570 | 75 | 588 | 13,730 | 132.84 | 117.6 |
| block 2.0 | 8 | 25 | 22 | 88,320 | 41 | 17, 21 | 608,719 | 475 | 168 | 21,381 | 134.84 | 115.7 |
| block 2.1 | 4 | 17 | 20 | 5,520 | 30 | 17, 19 | 76,118 | 149 | 675 | 10,792 | 132.26 | 116.7 |
| block 2.2 | 4 | 13 | 18 | 345 | 24 | 17, 18 | 9,507 | 36 | 445 | 11,687 | 132.45 | 118.4 |
| block 3.0 | 8 | 26 | 22 | 176,384 | 50 | 17, 20 | 860,186 | 445 | 168 | 24,717 | 134.02 | 115.6 |
| block 3.1 | 4 | 18 | 21 | 11,024 | 30 | 17, 19 | 152,146 | 299 | 675 | 9,395 | 132.29 | 116.0 |
| block 3.2 | 4 | 14 | 19 | 689 | 24 | 17, 18 | 19,011 | 75 | 588 | 13,568 | 132.44 | 117.7 |
| block 4.0 | 8 | 27 | 23 | 354,304 | 49 | 17, 22 | 1,724,135 | 891 | 168 | 21,578 | 133.59 | 114.7 |
| block 4.1 | 4 | 19 | 21 | 22,144 | 35 | 15, 19 | 216,414 | 1,393 | 294 | 1,024 | 132.71 | 114.8 |
| block 4.2 | 4 | 15 | 19 | 1,384 | 27 | 17, 21 | 26,954 | 73 | 445 | 9,389 | 136.29 | 118.6 |
| block 4.3 | 3 | 11 | 17 | 173 | 24 | 17, 18 | 4,756 | 19 | 675 | 7,994 | 132.55 | 119.1 |
| block 5.0 | 8 | 28 | 23 | 708,608 | 63 | 17, 21 | 2,438,237 | 795 | 168 | 18,762 | 133.09 | 114.6 |
| block 5.1 | 4 | 20 | 21 | 44,288 | 40 | 17, 21 | 304,852 | 284 | 776 | 9,393 | 132.12 | 116.1 |
| block 5.2 | 4 | 16 | 20 | 2,768 | 27 | 15, 19 | 54,290 | 694 | 256 | 1,174 | 132.86 | 115.8 |
| block 5.3 | 4 | 12 | 18 | 173 | 23 | 15, 19 | 6,798 | 165 | 222 | 1,545 | 137.85 | 117.9 |
| block 6.0 | 8 | 29 | 24 | 1,413,120 | 63 | 17, 21 | 4,869,424 | 1,597 | 194 | 18,781 | 133.22 | 113.8 |
| block 6.1 | 4 | 21 | 22 | 88,320 | 40 | 17, 21 | 608,855 | 568 | 776 | 8,156 | 132.20 | 115.3 |
| block 6.2 | 4 | 17 | 20 | 5,520 | 30 | 17, 19 | 76,118 | 149 | 675 | 10,792 | 132.26 | 116.7 |
| block 6.3 | 4 | 13 | 19 | 345 | 23 | 15, 19 | 13,596 | 342 | 222 | 1,545 | 137.77 | 117.1 |

**The history proof.** Here $j=0$, and the grinding is at the points.

| Level | $R$ | $n$ | $k$ | $t$ | $\mathsf{g}$ | $a$ | $\mathcal{J}$ | $(\omega,d_1,d_2)$ | Bits at the folds | Bits at the points |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 7 | 1,441,792 | 26,624 | 44 | 20 | 215,521 | 33 | (6, 46, 264) | 158.8 | 140.64 |
| 1 | 4 | 524,288 | 2,048 | 32 | 16 | 35,508 | 93 | (8, 135, 895) | 158.1 | 140.29 |
| 2 | 4 | 196,608 | 128 | 24 | 18 | 5,666 | 152 | (5, 212, 1053) | 160.0 | 140.81 |

**The wallet proofs.** The letters are those of Section 5, and the two figures under $\mathsf{g}$ are the bits of grinding at $\zeta$ and at the points.

| Proof | $n$ | $k$ | $w$ | $r$ | $t$ | $\mathsf{g}$ | $A$ | Bits at the seeds | Bits at $\zeta$ | Bits at the points |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| V | 51,200 | 1,296 | 644 | 176 | 25 | 13, 13 | 1,878 | 133.97 | 132.99 | 132.16 |
| S | 51,200 | 1,392 | 596 | 186 | 25 | 13, 15 | 1,985 | 132.46 | 132.91 | 132.22 |
