# Round-by-round knowledge soundness of three oracle proofs

Once a hash picks the verifier's challenges, a cheating prover can retry any one of them until it gets lucky. So no single challenge should be likely to rescue a prover that has no witness. We prove this for three oracle proofs, and give each round's error in terms of one bound from coding theory. The first two, both over a prime field, could carry [the recursion in that setting](../systems/recursive-design-exchanged-parts.md#the-recursion-over-a-prime-field). The *FRI stack* (F) is univariate and ends in FRI, a test that a word is close to a Reed–Solomon codeword. The *WHIR stack* (W) is multilinear and ends in WHIR, another such test, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586). The *binary stack* (B) is its counterpart over a binary field.

One idea serves for all three. The prover's first *oracle*, a long message that the verifier only spot-checks, should encode the trace of a computation. It may instead be close to the encodings of several. There are only a few, so the extractor lists them and tries each. If none is a witness, each has a flaw, and we follow the flaws through the protocol. Suppose that ten candidates each violate one of 100 constraints, which the verifier combines by powers of a challenge $\alpha$. A violation vanishes only at a root of a nonzero polynomial of degree at most 99. So at most 990 values of $\alpha$ help the prover, whichever candidate it later pursues.

The theorems concern the interactive protocols with uniform challenges, and hold against provers with unlimited computation. Replacing the verifier by a hash is [a further step](../../12-quantum-proofs.md).

## 1. The prime-field stacks

These are Protocols U and M in Section 3 of [the page on masks](../zero-knowledge/circuit-masks-hiding.md). Traces lie in $F=\mathbb F_p$, and challenges in an extension $E$ of size $q$.

A trace is a set of tables, each with polynomial constraints on a row and the next. Rows also make *lookups*: they put tuples, each with a count, on *buses* numbered from 0 to at most $p-2$. There are $N$ tuples in all, of width at most $W$. A trace is a witness if

- **(A)** every constraint is zero on every row, and
- **(B)** for each bus and tuple, the counts sum to 0 in $F$.

After the last row comes the first in the FRI stack, and the last again in the WHIR stack. *Selectors*, which mark rows such as the first, are read as their polynomials. Although (B) counts modulo $p$, it can carry a value along a numbered wire, if one row offers the wire's tuple and fewer than $p$ lookups take it, once each.

The circuit fixes the heights, the constraints and one tuple width for each bus. Its public columns are honestly encoded in a *key*, which is opened for every table that has them. Its constraints have at most their stated degrees, read the next row only in columns declared for that, and read no challenge or later oracle. All witness columns lie in the first oracle $f_1$.

Our codes have rate $\rho$, and a word is *close* to a codeword if they agree on a fraction $a>\sqrt\rho$ of the positions or more. The Johnson bound keeps the lists short.

**Lemma (lists).** Sets of at least $an$ out of $n$ points, which pairwise share at most $\rho n$, number at most $L=\lfloor(a-\rho)/(a^2-\rho)\rfloor$. If $a>(1+\rho)/2$, there is at most one.

We also need *mutual correlated agreement*: wherever a random combination of words matches a codeword, each word should match one too. Call $\gamma$ *bad* for words $u_0,\dots,u_d$ of length $\nu$ if, on some set of at least $a\nu$ positions, $\sum_j\gamma^ju_j$ agrees with a codeword and some $u_j$ agrees with none. We take as given a bound $B(\nu,d)$ on the number of bad $\gamma$, which must also hold for words over extensions of $E$. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) found one, and we give [a short proof over any field](johnson-correlated-agreement.md).

**Theorem A (prime fields).** Given such a bound, the FRI stack (plain or hiding) and the WHIR stack each have an efficient extractor, which list-decodes $f_1$ and otherwise reads only the circuit and the statement. Each also has a set of *doomed* partial transcripts, such that:

1. If the extractor finds no witness, the transcript is doomed once $f_1$ is sent.
2. A doomed transcript stays doomed whatever the prover sends next, except with the probability tabled below for the challenge that follows.
3. The verifier rejects every complete doomed transcript.

This is round-by-round knowledge as [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) define it (Definition 8.5). Challenges with no message between them form one round.

### 1.1 The FRI stack

Table $i$ has $h_i$ rows, the subgroup $H_i=\langle\omega_i\rangle$. Its columns are polynomials of degree below $k_i=h_i$. The *hiding* form, modeled on Plonky3's hiding mode, takes $k_i=2h_i$ and adds unconstrained random columns. A column is sent as a word $f$ on the subgroup $`D_{n_i}`$ of order $n_i=k_i/\rho$, where $f(x)$ is its value at $\kappa x$ for a fixed shift $\kappa\in F$. A column over $E$ is sent as its coordinates over $F$. Let $n=\max n_i$, and let $\pi$ map $D_n$ onto any smaller $`D_\nu`$ by $x\mapsto x^{n/\nu}$.

After the trace, the prover sends the lookups as fractions, following [Haböck](https://eprint.iacr.org/2022/1530), with a running sum for each table. The totals must add to 0. Each table now has at most $c$ constraints, including those on fractions and sums, and powers of $\alpha$ combine them into $`C_\alpha`$. The prover sends, in chunks, its quotient $Q$ by the polynomial $Z$ that vanishes on $H_i$. As in the DEEP-FRI of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), it then claims the columns' values at a random $\zeta$, and at $\omega_i\zeta$ for next rows. The verifier checks that these give $`C_\alpha(\zeta)=Z(\zeta)Q(\zeta)`$.

FRI tests all the claims in one pass. A claim that $f$ has the value $y$ at $\zeta'$ gives the word $u(x)=(y-f(x))/(\zeta'-\kappa x)$, and powers of $\gamma$ combine the $`M_\nu`$ such words of length $\nu$ into $`r_\nu`$. The prover sends words $G_0,\dots,G_R$ of lengths $n=\nu_0>\dots>\nu_R$, which include every $n_i$. The last is sent as exactly $\rho\nu_R$ coefficients. Put $`t_j=\nu_{j-1}/\nu_j`$ and split $`G_{j-1}(x)=\sum_{l<t_j}x^lG_{j-1}^l(x^{t_j})`$. An index $x\in D_n$ *passes* if it meets no zero denominator, $G_0(x)=r_n(x)$, and at each $\pi x$

```math
G_j=\sum_{l<t_j}\beta_j^l\,G_{j-1}^l+\beta_j^{t_j}\,r_{\nu_j}.
```

| Round | Message | Challenge | Error |
|-|-|-|-|
| 1 | $f_1$ | $\lambda,\beta$ | $L(W+2)N/q$ |
| 2 | fractions, sums and totals | $\alpha$ | $L(c-1)/q$ |
| 3 | quotient chunks | $\zeta$ | $L\Delta/q$ |
| 4 | claimed values | $\gamma$ | $`\sum_\nu B(\nu,M_\nu-1)/q`$ |
| $4+j$ | $`G_{j-1}`$ | $\beta_j$ | $B(\nu_j,t_j)/q$ |
| last | $G_R$ | $s$ indices | $(a+1/p)^s$ |

Here $`\Delta=\max_i\max(d_ik_i,\ e_ih_i+k_i)`$, where table $i$ has degree $d_i$ and $e_i$ chunks. A selector raises the degree of $`C_\alpha`$ like any other factor, so $d_i$ counts selectors too.

Tables of different heights could each bring a list, and the sizes would multiply. We avoid that by asking for one agreement set in $D_n$. A *candidate* has a polynomial $p_f$ of degree at most $k_i$ for each column $f$ in the key or sent up to round $r$. The list $\Lambda_r$ holds those for which at least $an$ points $x$ satisfy $`f(\pi x)=p_f(\kappa\,\pi x)`$ for all $f$ at once.

**Lemma F1 (one list).** $\Lambda_r$ has at most $L$ members, and each member of $`\Lambda_{r+1}`$ extends one of them. Each $p_f$ is over $F$, and is the honest polynomial if $f$ is in the key. $\Lambda_1$ can be computed by list decoding.

*Proof.* Two candidates differ in some $p_f$. The difference has at most $k_i$ roots, each with $n/n_i$ preimages, so their agreement sets share at most $\rho n$ points and the list lemma applies. The image of an agreement set has more than $k_i$ points of $F$, which determine $p_f$. To compute $\Lambda_1$, run the Guruswami–Sudan decoder column by column, keeping the at most $L$ partial candidates. ∎

**Lemma F2 (all heights at once).** Suppose that $\gamma$ is bad at no length, that no $\beta_j$ is bad for the words that it combines, and that a set $A$ of at least $an$ indices passes. Then some member of $\Lambda_3$ takes all the claimed values.

*Proof.* Every image of $A$ has density at least $a$. Work back from the codeword $G_R$. If $G_j$ agrees with a codeword on the image of $A$, so do $`r_{\nu_j}`$ and each $`G_{j-1}^l`$, and hence $`G_{j-1}`$ on the preimage. So every $`r_\nu`$ does, and then each $u$ agrees on $\pi A$ with some $v$ of degree below $k_i$. The polynomial $y-(\zeta'-X)v(X/\kappa)$ has degree at most $k_i$, matches $f$ there and takes the claimed value. Two claims on one column give polynomials that agree at more than $k_i$ points, so they are equal. ∎

For the lookups, give a tuple $\mu=(v_0,v_1,\dots)$ on bus $b$ the fingerprint $`\varphi_\mu(\beta)=\sum_kv_k\beta^k-(b+1)\beta^W`$, and let $`m_\mu`$ be its total count.

**Lemma F3 (lookups).** If (B) fails, then except with probability $(W+2)N/q$, no $`\lambda-\varphi_\mu(\beta)`$ is zero and $`\sum_\mu m_\mu/(\lambda-\varphi_\mu(\beta))\ne0`$.

*Proof.* With one width for each bus, and labels $b+1$ that are distinct and nonzero in $F$, the $`\varphi_\mu`$ are distinct polynomials of degree at most $W$. Fix a $\mu$ with $`m_\mu\ne0`$. At most $W(N-1)$ values of $\beta$ merge it with another. Otherwise the sum has a pole as a function of $\lambda$, so it has fewer than $N$ roots, and at most $N$ poles. ∎

*Proof of Theorem A for this stack.* The extractor tries each member of $\Lambda_1$. A transcript is doomed if a check has failed, or if

- once $f_1$ is sent, no member of $\Lambda_1$ is a witness;
- after round 1, each member of $\Lambda_1$ breaks (A) or meets the conclusion of Lemma F3;
- after round 2, each member of $\Lambda_2$ has a table whose $`C_\alpha`$ is nonzero on some row;
- from round 3 until the indices are drawn, each member of $\Lambda_3$ has a table with $`C_\alpha(\zeta)\ne Z(\zeta)Q(\zeta)`$, and no challenge has been bad.

Each step is a union bound over the list. Round 1 is Lemma F3. In round 2, a member that satisfies (A) cannot have valid fractions and running sums, since the totals would add to the nonzero sum of Lemma F3. So each member violates some constraint, and that row gives a nonzero polynomial in $\alpha$. In round 3, $`C_\alpha-ZQ`$ is nonzero of degree at most $\Delta$. At the end, the claimed values have passed the check at $\zeta$, so no member takes them all. By Lemma F2, fewer than $an$ indices pass. The term $1/p$ lets an index be a uniform element of $F$ reduced modulo $n$: since $n$ divides $p-1$, one residue has $(p-1)/n+1$ preimages and the others have $(p-1)/n$. ∎

### 1.2 The WHIR stack

The witness columns fill disjoint subcubes of one function $g$ on $`\{0,1\}^m`$, and no constraint reads its other entries. The lookups' fractions, with $\alpha$ in place of $\lambda$, are added up a binary tree, padded with the fraction $0/1$, whose root must have numerator 0. Following [Papini and Haböck](https://eprint.iacr.org/2023/1284), one sumcheck per layer carries the claim on the root down to the leaves.

The main sumcheck proves that claim, with weight $\eta$, together with (A). For (A), the constraints are combined by $\alpha'$ within a table and by $\beta'$ across tables, and their multilinear extension must vanish at a random point $\tau$. Of its coordinates, $`n_\tau`$ are fresh and the rest are reused from the tree. There are $T$ tables, with at most $c$ constraints each, and their constraints, counts and tuple entries have degree at most $d$. The sumcheck ends in $N_c$ claimed values of columns.

WHIR proves these as one claim $\langle g,w\rangle=\sigma$, with $w$ public and multilinear. It runs in phases $i=0,1,\dots$. The oracle of phase $i$ encodes a message $g$ in $m_i$ variables as an *interleaved* word: each of its $n_i$ positions $x\in F$ holds the vector $`(\sum_jg(b,j)x^j)_b`$. For this oracle the prover answers $s_i$ *samples*, the values of its message's multilinear extension at $(\ldots,\xi^4,\xi^2,\xi)$, a univariate polynomial in the random point $\xi$. Each sumcheck challenge $z$ fixes one bit of $b$, and *folds* the word's two halves into $(1-z)u_0+zu_1$. After some folds the prover sends the next oracle and answers its samples. The verifier reads $t$ positions of the previous oracle, and adds these and the samples to the claim by powers of $\gamma$.

Each phase has its own rate and agreement $a_i$. Let $\Lambda(f)$ list the messages whose codewords are close to $f$, and let $\ell_i$ be the list lemma's bound.

| Step | Message | Challenge | Error in each round |
|-|-|-|-|
| 0 | $f_1$ | $\alpha,\beta$ | $\ell_0(N-1)W/q$ |
| 1 | the tree's rounds | their challenges | $3\ell_0/q$ |
| 2 | the tree's last values | $\alpha',\beta',\eta,\tau$ and the tree's last | $`\ell_0\max(3,\ c+T+n_\tau)/q`$ |
| 3 | the main sumcheck | its challenges | $\ell_0(d+1)/q$ |
| 4 | $s_0$ answers, claimed values | $\gamma$ | $\ell_0(N_c+s_0)/q$ |
| 5 | a quadratic | a fold $z$ | $(B(n_i,1)+2\ell_i)/q$ |
| 6 | the next oracle, or an answer | a sample | see Lemma W2 |
| 7 | the last answer | $t$ positions, $\gamma$ | $`Ja_{i-1}^t+\ell_i(t+s_i)/q`$ |
| 8 | the last $g$, whole; a sumcheck | $t$ positions; its challenges | $a_i^t$; $2/q$ |
| 9 | steps 4 to 8 on the key's oracle | the same | the same, with $\ell_0=1$, $s_0=0$, $B(n_0,1)=0$ and the rate $\rho_0$ for $a_0$ |

**Lemma W1 (interleaved folds).** At most $B(n_i,1)$ folds of an interleaved word $f$ are bad. For any other $z$, each member of the folded word's list is the fold of a member of $\Lambda(f)$. The members of $\Lambda(f_1)$ are over $F$.

*Proof.* Read the vector at each position as one element of an extension of $E$. The positions lie in $F$, so this preserves both the code and the agreement sets, and the bound applies to $u_0+z(u_1-u_0)$. If $z$ is not bad, both halves match codewords on a member's agreement set, and their fold agrees with it on enough positions to equal it. The last claim follows as in Lemma F1. ∎

A union bound over the new list would multiply the error of the $t$ positions by $\ell_i$. The samples first thin the list to $J$ members.

**Lemma W2 (samples).** Choose $`\ell_i=j_0\ge\dots\ge j_{s_i}=J\ge1`$. If at most $`j_{u-1}`$ members match the answers before sample $u$, at most $j_u$ match after it, whatever the answer, except with probability $`2^{m_i}\binom{j_{u-1}}2/\big(\binom{j_u+1}2q\big)`$.

*Proof.* The members are distinct polynomials of degree below $2^{m_i}$, so each pair agrees at fewer than $2^{m_i}$ points. A point at which $j_u+1$ members agree uses up $\binom{j_u+1}2$ of these agreements. ∎

*Proof of Theorem A for this stack.* The extractor tries each member $g$ of $\Lambda(f_1)$, and steps 0 to 4 are union bounds over them.

If $g$ breaks only (B), the root's numerator is a nonzero polynomial in $\alpha$ and $\beta$, since partial fractions over $F(\beta)$ are unique. Its degree is at most $(N-1)W$. A false claim on the tree stays false, except for one value of the challenge that combines numerator and denominator, three of each sumcheck challenge, and one of the challenge that merges two children. So the main sum is off by $\eta\delta$ for some $\delta\ne0$. If $g$ breaks (A), we follow a violated constraint from step 0 on. Its extension stays a nonzero polynomial as the coordinates of $\tau$ are drawn, except for one value of each. A round of the tree draws at most one of them, and step 2 draws the other $`n_\tau`$. The sum is then off by a nonzero polynomial $P(\alpha',\beta')+\eta\delta$, whatever $\delta$ is.

After step 3, the sumcheck's last claim is false at the true values of $g$ and the key. If the prover misstates the key's values, we follow step 9, whose list is one codeword. Otherwise it misstates some value of every member, and step 4 gives

```math
\langle g,w\rangle\ne\sigma\quad\text{for every } g \text{ in the list.}
```

Step 5 preserves this by Lemma W1. In step 7, a member of the new list misses the new claim by a nonzero polynomial in $\gamma$, unless it matches all samples, the old claim and all $t$ positions. At most $J$ members match the samples. One that meets the old claim is outside the folded word's list, so it matches the positions with probability at most $`a_{i-1}^t`$. Step 8 is alike, with the message sent as the only candidate. In step 9 the first oracle is the codeword of the key's $g$, so its fold is the codeword of the folded $g$, for every $z$. A member that meets the old claim is another message, and its codeword agrees with that fold on less than a fraction $\rho_0$ of the positions. ∎

## 2. The binary stack

This stack follows Section 1.2, with $`F=\mathbb F_{2^{128}}`$ and $`E=\mathbb F_{2^{256}}`$. Most challenges come from $F$, where a union bound over about 2,000 candidates would cost 11 bits. The verifier avoids this with a *pin*: it opens with one sample $z\in E$, and for all but a few $z$ the answer $y$ can fit at most one candidate. The rounds over $F$ need only follow that one, and WHIR disposes of the others by checking $y$.

### 2.1 Witnesses and codes

One function $`g:\{0,1\}^m\to F`$ holds the gates, the wiring, and *slots* of 128-bit *cells*. We write $v_l$ for bit $l$ of an element $v$, in a fixed basis of $F$ over $`\mathbb F_2`$, $\mathrm{eq}$ for the multilinear extension of equality, and $\tilde V$ for the multilinear extension of a function $V$. The cells that are read bit by bit form a subcube, on which $g$ restricts to $`g':\{0,1\}^{m'}\to F`$. A column of a table is a fixed view of $g$: cells, shifted and rotated bits of cells (which are Boolean by construction), or a closed form that the verifier evaluates. A witness is a $g$ that agrees with the key, and for which

- **(A)** the constraints of $T$ tables hold, each table having at most $2^{\mathsf n}$ rows ($\mathsf n\ge2$) and $c$ constraints of degree at most $d$;
- **(B)** the multiset of pairs (name of a cell, value), over $N$ distinct cells, is unchanged when the wiring permutes the names;
- **(C)** the $128\times128$ bit blocks of certain slots are the transposes of others'. Let $\Theta$ be the multilinear extension of the difference.

The oracles are interleaved words as in Section 1.2, in another basis. Let $S_i$ be the $`i`$th iterate of $X^2+X$, and put $X_j=\prod_iS_i^{j_i}$, where the $j_i$ are the bits of $j$. Position $x$ holds the vector $`(\sum_jg(b,j)X_j(x))_b`$. In the first oracle $f$, the entry for each $b$ comes from the prover, comes from the honest key, or is read as 0, in the same way at every position. The *sample* at $z$ of a message $g$ in $m_i$ variables is $`\hat g(z)=\sum_{j<2^{m_i}}g(j)X_j(z)`$, a linear claim whose weights are the tensor product of the pairs $(1,S_i(z))$.

For a point $p\in F^{m'}$, the *tensor* of $g'$ at $p$ is the $128\times128$ bit matrix $\sum_w\mathrm{eq}(p,w)\otimes g'(w)$, from the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504). Read as elements of $F$, its column $l$ and its row $\iota$ are

```math
\sum_w\mathrm{eq}(p,w)\,g'(w)_l\qquad\text{and}\qquad\sum_w\mathrm{eq}(p,w)_\iota\,g'(w).
```

The columns are the extensions at $p$ of the 128 bit planes, and the rows are $F$-linear in $g'$.

### 2.2 The protocol

1. **Pin.** The prover sends $f$, receives $z\in E$ and answers $y$, which should be $\hat g(z)$.
2. **Product trees.** For random $\varrho\in F^2$ and $o\in F$, a tuple $\mu$ becomes the leaf $o-\sum_i\mathrm{eq}(\varrho,i)\mu_i$. Each side of (B) gives a tree of odd depth $D$, padded with leaves equal to 1, in which a node is the product of its children. Let $V_j$ and $V'_j$ list the nodes at depth $j$. The prover sends one root $s$ for both trees, and a challenge $\xi$ gives the claim $V_0+\xi V'_0=(1+\xi)s$. It sends the two children in each tree, and the verifier checks their products against the claim. A new coordinate and a new $\xi$ give a claim on $\tilde V_1+\xi\tilde V'_1$. At depth $j=1,3,\dots,D-2$, with such a claim at a point $\chi$, a sumcheck of degree 5 runs over $x$ on $`\mathrm{eq}(\chi,x)\big(\prod_b\tilde V_{j+2}(x,b)+\xi\prod_b\tilde V'_{j+2}(x,b)\big)`$, with $`b\in\{0,1\}^2`$. The prover sends the four children in each tree at the final point, and the verifier checks them. Two new coordinates and a new $\xi$ give the claim at depth $j+2$. At depth $D$ no $\xi$ is drawn, and two claims remain, on $\tilde V_D(\chi)$ and $\tilde V'_D(\chi)$.
3. **Main sumcheck.** The leaves are affine in columns, so these two values are sums over $`x\in\{0,1\}^{\mathsf n}`$ of polynomials $\Upsilon_1(x)$ and $\Upsilon_2(x)$ of degree 2 in each variable, with public weights. The prover sends a nonce, so that a new round begins, and the verifier draws $\alpha',\beta',\eta$ and a fresh $\tau\in F^{\mathsf n}$. A sumcheck of degree $d+1$, with challenges $r$, proves that $`\mathrm{eq}(\tau,x)\sum_{i,j}(\beta')^i(\alpha')^jC_{i,j}(x)+\eta\Upsilon_1(x)+\eta^2\Upsilon_2(x)`$ sums to $\eta$ times the first claim plus $\eta^2$ times the second. Here $`C_{i,j}`$ is constraint $j$ of table $i$, read on the extensions of the columns, and a table of $2^h$ rows reads the last $h$ variables.
4. **Claimed values.** The prover sends the values of the columns at $r$, and the verifier checks them against the last claim. The values are arranged in *groups* of at most $2^k$, with 0 for any entry that is not sent. The verifier draws $z'$, and *batches* each group by $\mathrm{eq}$ on at most $k$ coordinates of $z'$.
5. **Tensors.** The prover sends $\theta$ tensors, at points $`p_0,\dots,p_{\theta-1}`$ made of earlier challenges. Condition (V) below sorts the batches into $e$ *element claims* and some *bit claims*. The verifier tests each bit claim against the tensors' columns, and also tests there that $\Theta$ vanishes at a point $`p_\Theta`$. It draws $r''\in F^7$ and $\lambda$.
6. **Rows.** Put $`A(w)=\sum_u\lambda^u\sum_\iota\mathrm{eq}(r'',\iota)\,\mathrm{eq}(p_u,w)_\iota`$. A sumcheck of degree 2 in $m'$ rounds, with challenges $r'$, proves that $\sum_wA(w)g'(w)$ is the same combination of the tensors' rows. The prover sends the *last value*, which should be $\tilde g'(r')$, and the verifier checks it, times $\tilde A(r')$, against the last claim.
7. **WHIR.** Powers of $\gamma'\in E$ merge $e+2$ linear claims on $g$ into one claim $\langle g,w\rangle=\sigma$: the pin, the last value and the element claims. Steps 5 to 8 of Section 1.2 follow with $q=|E|$, with samples as in Section 2.1 and positions drawn as in (B4) below.

**(V) Views.** For all challenges and all $g$, the batch of a group's true values is either $\langle g,w\rangle$ for a public multilinear $w$, or a public $F$-linear combination of the columns of the true tensors. The value $`\Theta(p_\Theta)`$ is of the second kind. The coordinates of $`p_\Theta`$ are distinct challenges from $r$ and $z'$, at most $k$ of them from $z'$.

The table shows the error of each round (times the challenge's field size, except in the last two rows, which give the error itself by the steps of Section 1.2), with [its bits](../../code/short-proofs/round-knowledge-soundness/binary_rounds.py) ($-\log_2$ of the error, rounded down), in an example where $m=21$, $m'=20$, $N=300{,}000$, $D=19$, $T=7$, $\mathsf n=18$, $c=348$, $d=4$, $\theta=3$, $k=7$ and $e=4$. In the example, WHIR folds 5, 4 and 4 variables on codes of length $2^{19}$, $2^{18}$ and $2^{17}$, works near the Johnson bound, draws one sample per later oracle and sets $J=1$.

| Round | Message | Challenge | Error times field size | Bits |
|-|-|-|-|-|
| 0 | $f$ | $z\in E$ | $2^m\binom{\ell_0}2$ | 214.0 for $\ell_0=2{,}037$ |
| 1 | $y$ | $\varrho,o$ | $2N$ | 108.8 |
| 2–93 | the root; a quintic; children | the trees' challenges | 1; 5; at most 3 | 125.6 at worst |
| 94 | only a nonce | $\alpha',\beta',\eta,\tau$ | $c+T-2+\mathsf n$ | 119.4 |
| 95–112 | the main sumcheck | $r$ | $d+1$ | 125.6 |
| 113 | claimed values | $z'$ | $k$ | 125.1 |
| 114 | tensors | $r'',\lambda$ | $6+\theta$ | 124.8 |
| 115–134 | a quadratic | $r'$ | 2 | 127.0 |
| 135 | the last value | $\gamma'\in E$ | $(e+1)\ell_0$ | 242.6 |
| 142, 148, 153 | WHIR's answers and last message | 76, 39 and 26 positions | as in steps 7 and 8 | 113.9, 116.5, 115.8 |
| others to 161 | WHIR's folds, oracles and last sumcheck | in $E$ | as in steps 5, 6 and 8 | 202.1 at worst |

These figures do not yet include *grinding*, the search for a nonce that raises the cost of each retry of a hashed challenge. Grinding 20 bits in round 1, 9 in round 94, 4 in the other rounds over $F$ and 16 before each draw of positions lifts every round of the example above 128 bits.

Working near the Johnson bound also slows the extractor, and a reduction that runs it pays for that time. The extractor decodes the first oracle entry by entry, as in Lemma F1. In the example, the Guruswami–Sudan decoder [needs](../../code/short-proofs/round-knowledge-soundness/binary_rounds.out) multiplicity 708 and degree about 2,000 in its second variable, which makes $2^{36.9}$ linear conditions for each of up to 32 entries. With the interpolation of [Jeannerod, Neiger, Schost and Villard](https://arxiv.org/abs/1512.03503) and schoolbook matrix products, at about $2{,}000^2$ field operations a condition, we estimate $2^{64}$ operations in all, up to logarithmic factors.

### 2.3 Soundness

**Theorem $`\mathrm A_{\mathrm B}`$ (binary field).** Assume (V), and a bound $B(\nu,1)$ as in Section 1. Then the conclusions of Theorem A hold here with these errors. The extractor tries each member of $\Lambda(f)$.

*Proof.* We use four facts.

- **(B1)** The weight $X_j$ has degree $j$. The positions are subset sums of a Cantor basis, which has $\upsilon_0=1$ and $`\upsilon_i^2+\upsilon_i=\upsilon_{i-1}`$. They are distinct because $S_i$ is additive, and maps $\upsilon_i$ to 1 and earlier elements to 0. So each oracle is an interleaved Reed–Solomon word with positions in $F$, Lemmas W1 and W2 apply, and the members of $\Lambda(f)$ are over $F$. A member agrees with $f$ on more positions than two codewords can share, so its entries from the key are the honest ones, and those that are read as 0 are 0.
- **(B2)** Distinct tuples of up to four entries give distinct leaves, as polynomials in $o$ and $\varrho$, since the $\mathrm{eq}(\varrho,i)$ are linearly independent. Each leaf is monic of degree 1 in $o$, hence irreducible, and has total degree at most 2. So unequal multisets give unequal products, of degree at most $2N$.
- **(B3)** A false tensor has a false row. So the combination of rows in step 6 is off by a nonzero polynomial in $r''$ and $\lambda$, of degree at most $7+(\theta-1)$.
- **(B4)** The verifier draws its $t$ positions in independent groups, a group of $2^j$ taking one from each of $2^j$ equal parts of the domain. By the AM–GM inequality, a group falls in a set of density $a$ with probability at most $a^{2^j}$, so all $t$ do with probability at most $a^t$.

A transcript is doomed if a check has failed, or if no member of $\Lambda(f)$ is a witness and the condition for its round holds. Once $f$ is sent there is no further condition. After round 0, the members must have distinct samples at $z$, which fails with the tabled probability by Lemma W2. Then at most one member $g^\ast$ matches $y$. If none does, we ask nothing more until round 135. Otherwise *true* and *false* refer to $g^\ast$, and the conditions up to round 134 depend on what it breaks.

*It breaks (B) but not (A).* After round 1 the two products differ, by (B2). So $s$ is false for one tree, and after round 2 the merged claim is false, except for one $\xi$. We ask that the current claim stay false. In a sumcheck round, a polynomial that is consistent with a false claim differs from the true one, and meets it at five points at most. Children that pass the check against a false claim are not all true. The new claim is then off by $\delta+\xi\delta'$, where $\delta$ and $\delta'$ are multilinear in at most two new coordinates and not both zero. This has degree at most 3. In the last of these rounds we ask that the two claims be off by $(\delta_1,\delta_2)\ne0$.

*It breaks (A).* We ask nothing in rounds 1 to 93, and let $\delta_1,\delta_2$ be whatever the two claims are off by.

In both cases, the main sum is off by

```math
\sum_{i,j}(\beta')^i(\alpha')^j\hat C_{i,j}(\tau)+\eta\delta_1+\eta^2\delta_2,
```

where $`\hat C_{i,j}`$ is the multilinear extension of the constraint's values on the rows of its table. This is a nonzero polynomial in the challenges of round 94, of degree at most $(T-1)+(c-1)+\mathsf n$. We ask that the claim be false after round 94, and stay false to round 112. Values that pass the check of step 4 are then not all true. So some group differs from its true values, and after round 113 its batch is false except with probability $k/|F|$.

*It breaks only (C).* Then $\Theta$ is nonzero and multilinear. We ask nothing up to round 94, and from then on that $\Theta$ stay nonzero as the coordinates of $`p_\Theta`$ are drawn. That fails for one value of each, so with probability at most $1/|F|$ in a round of the main sumcheck and $k/|F|$ in round 113.

So after round 113 an element claim is false, a bit claim is false, or $`\Theta(p_\Theta)\ne0`$. In the first case we ask nothing more until round 135. In the other two, (V) shows that tensors that pass the tests are not all true. By (B3) the claim of step 6 is false after round 114. It stays false through the quadratic rounds, and a last value that passes the check against it is false.

In round 135 every member therefore misses one of the $e+2$ claims: $g^\ast$ misses the last value or an element claim, and the others miss $y$. A union bound over the list gives $\langle g,w\rangle\ne\sigma$ for every member, which is the condition with which Section 1.2 enters step 5. The proof ends as there, using (B1) and (B4). ∎

## 3. Masked circuits

We hide these proofs by adding [masks to the circuit](../zero-knowledge/circuit-masks-hiding.md): random columns, random tags on tuples, and random *free* rows, where a public factor turns the constraints off. Over a prime field the result is a circuit like any other, so Theorem A applies, with higher degrees, more columns and constraints, and more and wider tuples. The extractor returns a witness for the masked circuit. By Proposition 11 there, this gives one for the original if the circuit meets that page's assumption (C0), which keeps masks and real rows apart.

The masked binary layout, in Section 3 of [the page on multilinear layouts](../zero-knowledge/multilinear-mask-layouts.md), also changes the protocol. In the shapes that Lemma 5 there covers, the degree is 3, tuples gain a tag, and the tables for hash calls and gates carry a closed-form selector that is 0 on the free rows. There is one more table, element claim and tensor. The three constraints on that page's Z count with the hash table's, and their claimed values are read directly from the new tensor.

Theorem $`\mathrm A_{\mathrm B}`$ then holds with $T+1$, $e+1$, $\theta+1$ and $c+3$, and with $m$, $N$, $\mathsf n$, $d$ and $k$ read from the masked circuit, selectors included. If these five stay as in the example, round 114 falls to 124.6 bits and round 135 to 242.4, and the same grinding suffices. The proof is the same: columns are fixed views of $g$ whether or not they overlap, (B2) covers three entries, and a value read from the new tensor is a bit claim with a group of its own. Dropping the tags gives a witness for the unmasked circuit, assuming (C0′) of Section 2 there and that every hash call and gate sits where the selector is 1.

## Related work

[Block et al.](https://eprint.iacr.org/2023/1071) analyze FRI, and proofs built on it, round by round. [Garreta, Mohnblatt and Wagner](https://eprint.iacr.org/2025/1993) give a simpler such proof for FRI and batched FRI, and [Haböck](https://eprint.iacr.org/2024/1571) treats multilinear folds, over binary fields too, up to the Johnson bound.

Samples that thin a list appear in DEEP-FRI and in the STIR of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). The same authors' [paper on WHIR](https://eprint.iacr.org/2024/1586) introduces mutual correlated agreement and shows that folds preserve lists (Sections 4.2 and 4.3). With one sample and $J=1$, steps 5 to 8 of Section 1.2 follow its Theorem 5.2, here for interleaved words. Its Theorem 7.5 has the pin of Section 2: a sample after each oracle frees the rounds of the compiled polynomial proof from the list's factor. We draw the pin from a larger field than those rounds. The weights $X_j$ are the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), which Diamond and Posen pair with FRI.

[Ben-Sasson et al.](https://eprint.iacr.org/2020/654) prove correlated agreement for Reed–Solomon codes, [a sequel](https://eprint.iacr.org/2025/2055) sharpens the bounds, and [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) prove the mutual form for all polynomial combinations. [Jo](https://eprint.iacr.org/2026/891) and Dao, Kominers and Thaler (Lemma 7.6) prove that interleaving preserves such a bound for every linear code over a finite field, without Lemma W1's extension field.
