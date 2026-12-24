# Checking a sparse stream for repeats at nearly square-root cost

A spend reveals a *nullifier*, the serial number of its coin, and a validator must refuse one that it has seen before ([Chapter 5](../../05-sets.md)). Can it check that $n$ values are distinct while an untrusted prover stores them? [The pole check](pole-check.md) does this for a ledger, with a secret sketch and a collision-resistant hash. Here we ask how far the cost can fall in theory, in the model of *annotated streams*: a verifier with little memory watches the data go by once, and then reads a proof.

We find that $O(\sqrt n\log^2 n)$ bits of memory and of proof suffice, beyond room for a few values. When values have more than about $2\log_2 n$ bits, but only $O(\log n)$, the product of the two is within a factor $O(\log^3 n)$ of the least possible in our model. No computational assumption is needed, so soundness holds against any prover, classical or quantum. In return, the prover sends a hash seed first. The honest proof works for most seeds, if the stream does not depend on the seed.

## The idea

Call the values *keys*. If there are only $m$ possible keys, a standard method gives each a counter in a $\sqrt m\times\sqrt m$ table. The verifier stores just one secret combination of the columns. With a polynomial from the prover, that is enough to sum, over all arrivals, a low-degree function of the arriving key's column.

Nullifiers are *sparse*, a few keys from an enormous universe. We can hash them into a table of $m$ cells, but about $n^2/m$ pairs will collide and look like repeats. Avoiding all collisions takes $m\approx n^2$, and then $\sqrt m$ saves nothing. If the prover explains each collision, the two costs balance at about $n^{2/3}$.

Instead, give each key $k$ cells, as in a Bloom filter, and put them all in one column. When a key arrives, multiply the counts that it finds. With $k=3$, a key that finds $(2,0,1)$ gets the product 0 and is certainly new, since an earlier copy would have left a mark in all three cells. A repeat always gets a positive product. With $k$ about $\log_2 n$ and $O(kn)$ cells, it is likely that every new key finds an empty cell, and then the products sum to zero exactly when nothing repeats. The prover never has to say which cell was empty. The product finds it, and has degree only $k$.

## 1. Model and tools

A verifier with $V$ bits of memory and secret randomness $r$ reads a stream of updates to keys $a\in[0,u)$. The prover sends a seed before the stream and a message after it, $H$ bits in all, and everything is read once. *Soundness* means that for every seed, stream and message, a wrong answer is accepted with probability at most $\delta\le 1/2$. The honest seed is drawn independently of the stream. *Completeness* means that for each stream fixed in advance, with probability at least $7/8$ over that seed, the honest message is accepted at every $r$. For a scheme that proves a claim such as distinctness, this is asked only of the streams on which the claim is true.

The verifier knows bounds $n\le T$ on the numbers of keys and updates, and $W$ on the size of an update. It enforces the stream's length, the ranges of updates and the degrees of polynomials. Write $L=\log_2(TuW)$.

The table has $q$ columns of $v=kw$ cells, where $w$ and $q$ are powers of two with $`4k\le w\le 4n\le qw<8n`$. (The bound $n$ can be raised freely, and we take the least value with $n\ge 2k$, where $k$ is computed from the raised $n$.) So $q=O(kn/v)$, and the choice of $v$ trades memory against message length. The seed holds a $(k+1)$-wise independent hash $x$ into $[q]$ and independent universal hashes $y_1,\dots,y_k$ into $[w]$. *Cell $j$* of key $a$ is position $(j,y_j(a))$ in column $x(a)$. In Theorems A and C, each key is first shortened by a universal hash into $[20n^2]$, and the other hashes are applied to the result. This first hash is injective on the $n$ keys except with probability $1/40$.

Each cell has *registers*. A register is the sum of an integer function, its *type*, over the cell's updates so far. The constant 1, for example, gives a count.

The first lemma lets the verifier store one column in place of $q$. We state it for the Galois ring $GR(p^J,e)$, the degree-$`e`$ extension of the integers modulo $p^J$. Its Teichmüller set $\Theta$ consists of the $p^e$ roots of $X^{p^e}-X$, any two of which differ by a unit. Theorems A and B need only $J=1$, where the ring is a finite field and $\Theta$ is all of it.

**Lemma 1 (sums over columns).** Identify the columns with distinct points of a multiplicative subgroup $Z\subset\Theta$ of order $q'$. For each update $t$, let $G_t$ be a polynomial modulo $p^J$, of degree at most $\Delta$, in the registers of that update's column just before it. A verifier that keeps $v$ ring elements per type can learn $\sum_tG_t$ from a message of $(\Delta+1)q'$ elements of the subring spanned by $Z$, with error at most $(\Delta+1)q'/(p^e-q')$. The same holds for one polynomial $G$ in a column's final registers, summed over $Z$. For several sums, the error is the largest of their errors.

*Proof.* The polynomial $\chi_z=z(X^{q'}-1)/(q'(X-z))$ is 1 at $z$ and 0 on the rest of $Z$. Add every update into a single column, weighted by $`\chi_{x(a)}`$. Each register becomes a polynomial whose value at $z$ is that register of column $z$. Apply $G_t$ to these polynomials and put $`S=\sum_t\chi_{x(a_t)}G_t`$, so that the answer is the sum of $S$ over $Z$. For final registers, $S$ is $G$ applied to their polynomials. The verifier keeps only the values of the registers and of $S$ at a uniform $r\in\Theta\setminus Z$.

The prover sends $S$. The verifier checks it at $r$ and reads off the answer, which is $q'$ times the sum of the coefficients at multiples of $q'$. Since differences in $\Theta$ are units, a false $S$ agrees with the true one at fewer than $(\Delta+1)q'$ points. ∎

**Lemma 2 (cells are mostly empty).** Fix a key $a$ and a set of $n$ keys, and let $c_j$ count those other than $a$ in cell $j$ of $a$. Then $`\mathbb E\prod_{j\in I}c_j\le 2^{-|I|}`$ for every $I\subseteq[k]$. If $y_j$ is $(\kappa+1)$-wise independent with $\kappa\le k$, then $\Pr[c_j\ge\kappa]\le 4^{-\kappa}/\kappa!$.

*Proof.* Let $\ell$ other keys share the column of $a$. Given $x$, the $c_j$ are independent with mean at most $\ell/w$. For $i\le k$, the $i$-th moment of $\ell$ is at most that of a Poisson variable of mean $n/q$, so $`\mathbb E\,\ell^i\le(n/q+i)^i\le(w/2)^i`$. For the tail, a union bound gives $\binom{n}{\kappa}(qw)^{-\kappa}$. ∎

In particular, a key has a cell to itself except with probability $2^{-k}$.

## 2. Schemes

### Distinctness

The sum of products can run to about $k\log_2 n$ bits, and a repeat would go unnoticed if it wrapped around to zero modulo $p$. A prime that long would cost another factor of $k$. So we climb to the full product through products of 1, 2, 4, … counts, checking that each level is too small for the next to wrap around.

**Theorem A (distinctness and disjointness).** Let $k$ be the least power of two that is at least $\log_2 20n$, and $p$ the least prime above $(20kn)^2$ with $q$ dividing $p-1$. That $n$ keys are distinct, or that two interleaved sets of total size $n$ are disjoint, can be proved with

```math
H=O\big((n/v)\log^3 n+\log u\big),\qquad V=O(ev\log n+\log u),\qquad \delta=\frac{(k+1)q}{p^e-q}.
```

At $e=1$ we have $\delta=O(1/(nv))$, and $v\approx\sqrt n\log n$ gives $H,V=O(\sqrt n\log^2 n+\log u)$.

*Proof.* Take $J=1$ and $q'=q$. Linnik's theorem for the modulus $q(20kn)^2$ gives $\log p=O(\log n)$. Let $c_j(t)$ count the earlier keys in cell $j$ of key $a_t$; for disjointness, count only those of the other set. For $0\le s\le\log_2 k$, split $[k]$ into consecutive blocks $I$ of size $2^s$ and put

```math
\Lambda_s=\sum_t\sum_I\prod_{j\in I}c_j(t).
```

By Lemma 1, the verifier learns all these modulo $p$ from $\sum_s(2^s+1)q=O(kq)$ elements of $\mathbb F_p$. It accepts if every residue is at most $20kn$ and the last is 0.

We have $`\Lambda_0<kn^2<p`$ and $`\Lambda_{s+1}\le\Lambda_s^2`$, so by induction accepted residues are the true sums. A repeat has every $c_j\ge 1$ and makes the last sum positive. Without repeats, Lemma 2 gives $`\mathbb E\sum_s\Lambda_s<0.65kn`$, and the last sum has mean at most $1/20$. By Markov's inequality, and counting the first hash, the honest prover fails with probability at most $`0.65/20+1/20+1/40<1/8`$. ∎

This scheme cannot prove that a common key or a repeat *did* occur. For that, Theorem B computes the size of an intersection, and Theorem C the number of distinct keys.

### Dictionaries

A cell that a key has to itself can also hold the key's value. To recognize such a cell, we use $N_j=\sum(a'-a)^2$, summed over the keys $a'$ in cell $j$ of $a$. It is zero exactly when no other key is there, and it is linear in the registers of types $1$, $a'$ and $a'^2$.

**Theorem B (two dictionaries).** Two dictionaries take $T$ updates $\mathrm{insert}(a,d)$ and $\mathrm{delete}(a,d)$ with $0\le d\le W$, and at most $n$ keys are present at any time. An insert is *valid* if the key is absent, and a delete if it is present with value $d$. The validity of all updates and the final inner product, hence also the size of an intersection, can be proved with $H=O((n/v)k^3\kappa L)$, $V=O(vkL)$ and $\delta\le 2^{-kL}$. Here $k=\lceil\log_2 40T\rceil$ and $\kappa=O(\log T/\log\log T)$.

*Proof.* Take $J=e=1$, a large enough prime with $q$ dividing $p-1$ and $\log p=O(kL)$, and $(\kappa+1)$-wise independent $y_j$. Inserts add to their dictionary's registers and deletes subtract. These give the count $c_j$, the sum of values $d_j$ and $N_j$ for each cell of the updated key. Write a condition on $c_j$ in brackets for the polynomial of degree at most $\kappa$ that indicates it on $`\{0,\dots,\kappa\}`$, and put

```math
\iota=\prod_j[c_j\ge 1],\qquad \rho=\sum_jd_j\,[c_j=1]\prod_{l<j}[c_l\ge 2]\prod_{l>j}[c_l\ge 1].
```

So $\iota$ says that no cell is empty, and in that case $\rho$ reads the first cell of count 1. Three sums over the updates must vanish. The first two, taken in both dictionaries, are of $\prod_jN_j^2$ and of $`\sum_j\prod_{i=0}^{\kappa}(c_j-i)^2`$. The third, taken in the updated dictionary, is of $\iota^2$ at inserts and $(\iota-1)^2+(\rho-d)^2$ at deletes. The answer is the sum of $\pm d\rho$, with $\rho$ read from the other dictionary. All degrees are $O(k\kappa)$.

On any stream, valid or not, the first two are sums of integer squares and lie below $p$. If they vanish, the brackets are bits and $\rho$ is 0 or some $d_j$, so the third is such a sum too. Up to the first invalid update, some cell of $a$ then holds no other key. If $a$ is absent, that cell is empty and $\iota=\rho=0$. If $a$ is present, $\iota=1$ and $\rho$ is its value. So an invalid update would add a positive term, and on a valid stream the answer telescopes to the inner product. By Lemma 2, the honest prover fails with probability at most $2T2^{-k}+2Tk4^{-\kappa}/\kappa!$. ∎

### Arbitrary signed updates

An arbitrary update does not say whether its key is new, so a cell can count only its updates, and these are too many to test for zero by interpolation. We test random parities instead. To turn a bit modulo $p$ into a bit modulo $p^J$, where there is room to add bits up, we use

```math
\Psi=1-(1-X)^J\sum_{i<J}\binom{J+i-1}{i}X^i.
```

For $J=2$ this is $3X^2-2X^3$. The sum truncates the series of $(1-X)^{-J}$, so $X^J$ divides $\Psi$, and $(1-X)^J$ divides $1-\Psi$. Hence $\Psi$ sends 0 and 1 modulo $p$ to 0 and 1 modulo $p^J$.

**Theorem C (signed updates).** Let $T$ signed updates of size at most $W$ to vectors $f,g$ touch $n$ keys. Fix an integer polynomial $\varphi$ of degree $\nu$ with $\varphi(0,0)=0$. Then $\sum_a\varphi(f_a,g_a)$ can be proved with $H=O((n/v)k^2\lambda J^2\log n)$ and $V=O(v\lambda Je)$, as can the number $F_0$ of distinct keys in an insert-only stream. Here $k=\lceil\log_2 40n\rceil$, $\lambda=O(\log T)$, $J=O(L)$ and $e=O(\log(nJ/\delta))$.

*Proof.* Take $p=2$, $q'=2q-1$, $e$ a multiple of $\log_2 2q$, and $`2^{J-1}>|\varphi|_1(TW)^{\nu}+T+T^2(u^2+k)`$, where $`|\varphi|_1`$ sums the coefficients' absolute values. The two vectors share one table. For each $i\le\lambda$, independently, the seed adds pairwise independent bits $\psi_i(a)$ for the keys and small-bias bits $\omega_i(s)$ for the times $s$, such that every nonempty sum of the latter is odd with probability at least 0.4. Let $s$ range over the $c_j$ earlier updates in cell $j$ of $a$. The registers give $N_j=\sum_s(a_s-a)^2$, which uses the full keys before shortening, and

```math
P_j=\prod_i\Big(1-\sum_s\omega_i(s)\big(\psi_i(a_s)-\psi_i(a)\big)\Big),
```

```math
\sigma_j=\Psi\Big(P_j\prod_{l<j}(1-P_l)\Big),\qquad \zeta_j=\Psi\Big(\prod_i\big(1-\sum_s\omega_i(s)\big)\Big).
```

If no other key has touched the cell, $P_j=1$; otherwise each factor is even with probability at least 0.2. The bit $\sigma_j$ selects the first cell with odd $P_j$. Likewise the bit $\zeta_j$ is 1 for an empty cell and probably 0 otherwise. All degrees are $O(Jk\lambda)$.

Since the prover chose the seed, the verifier checks these guesses by requiring

```math
\sum_t\Big(1-\sum_j\sigma_j+\sum_j\sigma_jN_j+\sum_j\zeta_jc_j\Big)=0.
```

At most one $\sigma_j$ is 1, so the terms are nonnegative, and their sum is below $2^J$. If it vanishes, each update selects a cell holding exactly the earlier updates to its key, and $\zeta_j=1$ exactly for empty cells. So the selected cell's sums are the current $f_a$ and $g_a$. The changes in $\varphi(f_a,g_a)$ telescope to the answer, read as a signed residue, and summing $\sigma_j\zeta_j$ counts first arrivals. The honest prover fails with probability at most $1/20+2Tk(0.8)^{\lambda}$. ∎

Theorem C pays for every key ever touched. At the price of more logarithmic factors, we can pay only for those that remain at the end.

**Theorem D (final support).** In the stream of Theorem C, let $n$ bound only the number of keys at which $f$ or $g$ ends nonzero. Assume that $f,g\ge 0$ at the end; soundness needs this promise. Then $`F_\nu=\sum_af_a^\nu`$, for a fixed $\nu\ge 1$, and $\langle f,g\rangle$ can be proved with registers linear in $f$ and $g$, and with $H=O((n/v)L^{11})$, $V=O(vL^5)$ and $\delta=2^{-L}$.

*Proof.* We treat $`F_\nu`$, since $\langle f,g\rangle$ follows from $F_2$ of $f$, $g$ and $f+g$. We use only final registers, with the same hashes in every ring. Take $k$, $\kappa$ and the $y_j$ as in Theorem B, with $n$ for $T$. By Lemma 2, with probability at least $7/8$ every key of the support has a cell to itself and no cell has more than $\kappa$ such keys.

The verifier first checks the latter. By the Cauchy–Binet formula, a cell's Hankel determinant $`\det(\sum_af_aa^{i+l})_{0\le i,l\le\kappa}`$ is nonnegative, and is zero exactly when the cell has at most $\kappa$ keys. The sum over all cells is at most $k(TW)^{\kappa+1}u^{\kappa(\kappa+1)}$, and must vanish modulo a prime above that, again congruent to 1 modulo $q$.

It then learns $`F_\nu`$ by Chinese remaindering from $O(L)$ primes $p=O(L)$ with product above $(TW)^\nu$. Modulo so small a prime, the power $p-1$ is a cheap test for zero. Fix $p$, let $q'+1=p^{e'}$ be the least power of $p$ above $q$, take $e$ a multiple of $e'$, and call a key *visible* if $f_a\not\equiv 0\pmod p$. Embed the keys in an extension of $\mathbb F_p$, written in integer coordinates. Each cell keeps the moments $m_i=\sum f_aa^i$ for $0\le i\le\kappa$, and $\sum f_ab(a)$ for each bit $b$ of each $y_l$.

Let $U$ indicate, modulo $p$, that $m_0\ne 0$ and $`m_0m_i=m_1m_{i-1}`$ for $1\le i\le\kappa$. A cell with one visible key passes. No other cell does, because removing weight $m_0$ at the point $m_1/m_0$ leaves at most $\kappa+1$ points with $\kappa+1$ zero moments, and hence nothing. In a passing cell, the bit sums times $m_0^{p-2}$ locate the key's other cells. With their tests $U_l$, the product $`R=U\prod_{l<j}(1-U_l)`$ *marks* the key in cell $j$ only if that is its first passing cell.

From moments $0,\dots,\kappa-1$ of each cell with $j=1$, subtract those of the marked keys that hash there. Nothing remains modulo $p$ exactly when every visible key is marked. The verifier checks this by raising each coordinate to the power $p-1$, applying $\Psi$ and summing, with $p^J$ above the number of terms. Then $`\sum Rm_0^\nu\equiv F_\nu\pmod p`$, summed over all cells. With $J\log p$ and $e$ both $O(L)$, the degrees are $O(L^6)$, $q'=O(L^2n/v)$, and there are $O(L^2)$ types and $O(L^2)$ bits in a ring element. ∎

## 3. A lower bound

With enough independent copies of a verifier, it is unlikely that any false message fools them all. Whoever holds their memories after a set $S$ can then try every message, and so learn without help whether a later set meets $S$. A set of $n$ keys can encode about $n\log_2 n$ bits that are each read off by one such question, so the memories must be about that long.

**Proposition 3 (memory times message length).** In the model of Section 1, with $u\ge 2n^2+n$ and $\delta>0$, any scheme that proves the disjointness of an $n$-set $S$ followed by an $n$-set $Q$ has

```math
V\cdot\big(H+\log(1/\delta)\big)=\Omega\big(n\log n\log(1/\delta)\big).
```

*Proof.* We reduce from the problem INDEX, in which Alice holds a string and sends one message, from which Bob must learn a bit of his choice. Let $b=\lfloor\log_2 2n\rfloor$, and identify $n2^b\le 2n^2$ of the keys with the pairs $`(i,y)\in[n]\times\{0,1\}^b`$. Alice splits a string of $nb$ bits into blocks $x_1,\dots,x_n$ and takes $`S=\{(i,x_i)\}`$. For bit $\beta$ of $x_i$, Bob takes the $2^{b-1}\le n$ pairs $(i,y)$ with $`y_{\beta}=0`$, and pads them to an $n$-set $Q$ with keys that are not pairs. Then $S$ and $Q$ are disjoint exactly when the bit is 1.

Let $\tau=\lceil(H+4)/\log_2(1/\delta)\rceil$. The public coins are one honest seed and independent $`r_1,\dots,r_{\tau}`$. Alice runs the $\tau$ verifiers on $S$ and sends their memories. Bob continues them on $Q$, and answers 1 if some message that claims disjointness is accepted by all. If the bit is 1, he errs with probability at most $1/8$, because completeness gives one message that is accepted at every $r$. If it is 0, he errs with probability at most $2^{H+1}\delta^{\tau}\le 1/8$, by a union bound over messages. With error $1/8$, INDEX on $nb$ bits needs a message of $(1-h_2(1/8))nb>0.45nb$ bits, where $h_2$ is the binary entropy function. So $\tau V>0.45nb$, and $\tau\log_2(1/\delta)\le H+5\log_2(1/\delta)$ because $\delta\le 1/2$. ∎

A proof that $2n$ keys are distinct proves disjointness, so the bound covers distinctness too. For $e=1$ and $u$ between $2n^2+n$ and a polynomial in $n$, the product $HV=O(n\log^4 n)$ of Theorem A is within a factor $O(\log^2 n)$ of the bound at its own $\delta$, and $O(\log^3 n)$ at constant $\delta$.

## 4. Use and related work

As in the pole check, each verifier must keep $r$ secret. Beyond that, four things stand between these schemes and a ledger.

- Users who know the seed can search for distinct nullifiers that share cells, and so make the honest proof fail.
- The verdict comes once, at the end of the stream. A verdict at every block takes a message of full length each time, and the errors of verdicts that share one $r$ add up.
- The prover's work is heavy. Computed directly, by running the verifier at each of $(k+1)q$ points, the message of Theorem A takes about $k(k+1)qn$ multiplications, which is $\tilde O(n^{3/2})$ when memory and message are balanced.
- The logarithms are large, as an example shows.

At $n=2^{45}$, Theorem A has $k=64$, and taking $w=2^{24}$ and $q=2^{23}$ balances $2^{30}$ field elements of memory against a message of $134q\approx 2^{30}$, each of at least 111 bits. Only at about that size do both fall to $n^{2/3}=2^{30}$, the cost of explaining collisions with its constants ignored. At $e=1$ the example comes to 15 GB of memory, a message of 16 GB, $\delta<2^{-81}$ and about $2^{80}$ multiplications for the prover. Taking $e=2$ gives $\delta<2^{-192}$ and doubles the memory.

The closest work is "Annotations for sparse data streams" by [Chakrabarti, Cormode, Goyal and Thaler](https://arxiv.org/abs/1304.3816) (2014), from which we take the use of many hashes and the test $N_j$. They reach cost $\tilde O(n^{2/3})$, both for a prover who foresees the stream and for one who does not. For the first, their schemes have perfect completeness. So would ours, since a prover who foresees the stream can choose a seed that works. For the second, which they call *online*, they too open with a random hash function from the prover, and Theorems C and D are online schemes in their sense. Their signed updates are more general than those of Theorems A and B. For frequency moments, $n$ counts the keys that remain when no frequency is ever negative (their Theorem 5.1) and the keys touched otherwise (their Corollary 7.1), as in Theorems D and C.

They pose the exact dependence on $n$ for frequency moments and sparse disjointness as an open question, and conjecture that $n^{2/3}$ is tight up to logarithmic factors. Theorem D covers both problems, since $\langle f,g\rangle=0$ decides disjointness. At $v\approx\sqrt n$ it brings memory and message down to $\sqrt n$ times powers of $L$. This is below the conjectured cost whenever $L=n^{o(1)}$, for example when $T$, $u$ and $W$ are polynomial in $n$. Up to such powers this meets their lower bound: their Theorem 5.1 also gives $HV=\Omega(n\log(u/n))$ for online schemes for $F_\nu$ with $\nu\ge 2$, at constant error and $H\ge\log u$. Proposition 3 is proved only in the narrower model of Section 1, where the prover is silent during the stream and the honest message is accepted at every $r$.

Products accumulated as updates arrive appear in [Thaler](https://doi.org/10.4230/lipics.icalp.2016.59) (2016) and in [Chakrabarti, Ghosh and Thaler](https://arxiv.org/abs/2007.03039) (2020). Counting distinct keys in dense streams is treated by [Gur and Raz](https://doi.org/10.1007/978-3-642-39206-1_45) (2013) and by [Ghosh](https://arxiv.org/abs/2010.03287) (2020). Proposition 3 follows the INDEX argument of [Chakrabarti, Cormode, McGregor and Thaler](https://doi.org/10.1145/2636924) ("Annotations in data streams", Theorem 3.1). It keeps track of $\delta$, and uses the encoding by blocks that Chakrabarti, Cormode, Goyal and Thaler adopt for sparse INDEX (Theorem 3.9 of their paper). It is akin to the $n\log n$ bound for one-way sparse disjointness ([Buhrman et al.](https://arxiv.org/abs/1209.3849), 2012; [Dasgupta et al.](https://doi.org/10.1007/978-3-642-32512-0_44), 2012). It also resembles Theorem B.1 of [Boneh et al.](https://eprint.iacr.org/2019/188), a bound for linear proofs on dense vectors. The polynomial $\Psi$ comes from [Beigel and Tarui](https://doi.org/10.1007/bf01263423), and Lemma 3 of [Chen and Han](https://eprint.iacr.org/2018/067) uses a related one. Computations over Galois rings are verified by [Chen, Cheon, Kim and Park](https://eprint.iacr.org/2019/762). [Ghosh and Simkin](https://eprint.iacr.org/2019/175) use a Hankel determinant to test sparsity, building on [Grigorescu, Jung and Rubinfeld](https://doi.org/10.1016/j.ipl.2010.07.012) (2010).
