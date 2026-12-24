# Merging hash-based proofs by pinning long lists

Ragu, [Tachyon's](../../01-tachyon.md) proof system, merges proofs by adding curve commitments. This is *accumulation*: several statements are reduced to one, the *accumulator*, whose expensive check can wait until the end ([Chapter 7](../../07-recursion.md)). Merkle roots cannot be added, so a hash-based merge commits afresh, and its verifier opens the old trees at random positions to check the work. That verifier runs inside the next proof's circuit, where every Merkle path is costly. How few paths can we get away with?

With a code of very low rate, twelve paths in each tree give that check 100 bits of soundness, where the standard analysis gives about 69. The gain comes from letting a commitment stand for an enormous list of candidate messages, up to about $2^{124}$ of them, and then singling one out with a few random evaluations.

We build an accumulation step on this, and prove it sound as an interactive protocol. As a way of merging two proofs it loses to simply verifying both in a circuit: sized to hold its own verifier in a code of at most $2^{26}$ positions, the step opens 26 paths in each tree and hands on a message of 154 MB. The results to carry elsewhere are the two underneath it: a list bound for folded Reed–Solomon codes, and a lemma that makes long lists usable with any linear code.

## Longer lists mean fewer queries

An honest prover encodes its *message*, a polynomial, with an error-correcting code, and puts the encoding in a Merkle tree. A malicious prover can put any *word* there, codeword or not. So the analysis picks a threshold, say one position in 256, and regards a word as a commitment to the *list* of messages whose encodings agree with it at least that often. A fixed message that is not on the list passes a random spot check, or *query*, with probability below $1/256$. Each query is then worth eight bits.

A lower threshold buys more bits, and its price is a longer list. The standard analysis uses the Johnson bound, which limits the list only while the threshold is above about the square root of the code's rate. The fraction of positions that may then disagree is the *Johnson radius*. At our lowest rate, $2^{-11.43}$, it makes a query worth 5.72 bits.

A *folded Reed–Solomon code* holds several related evaluations at each position, and its lists can be bounded beyond the Johnson radius. With four evaluations to a position, Theorem 1 and Lemma 3 raise a query's worth to 8.36 bits. Their bound on the list is $L\approx 2^{124}$. Our challenges come from a field of $q=2^{128}$ elements, so an argument with error $L/q$ would leave just four bits.

## Pinning a list down

Take two words, $u_0$ and $u_1$. To merge them, the verifier picks a random $y$ and replaces both by $u_0+yu_1$. If this word is close to the encoding of some message, we need that message to be $c_0+yc_1$, where $c_0$ and $c_1$ agree with the original words on a large common set of positions. That conclusion usually comes from a *proximity-gap* theorem. [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) prove one for Reed–Solomon codes up to the Johnson radius, and [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) prove the stronger form meant here, *mutual correlated agreement*.

We get it by counting, following the argument that [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) use for DEEP-FRI (their Lemma 4.6). Before choosing $y$, the verifier picks a few random field elements, and the prover states the values of both its messages there. We call these evaluations *pins*. Evaluation is linear, so the answers also fix the values that the combined message must take, whatever $y$ turns out to be.

Now picture each pair $(y,c)$, with $c$ on the list of $u_0+yu_1$, as a point. There are at most $qL$ points, all determined before the pins are drawn. Take two points, with different $y$, that fit the prover's answers, and draw the line $c_0+yc_1$ through them. If a third point fits the answers but misses the line, it misses by a nonzero polynomial that vanishes at every pin. For degrees below $2^{17}$, one pin allows that accident with probability at most $2^{-111}$. There are up to about $2^{756}$ triples, so with eight pins a union bound over all of them comes to about $2^{-132}$.

Barring such accidents, every point that fits lies on that line, whatever the prover answers. At a position where $(c_0,c_1)$ disagrees with $(u_0,u_1)$, the errors cancel for at most one $y$. So if the line stays close to $u_0+yu_1$ for many values of $y$, then $c_0$ and $c_1$ themselves agree with the words on nearly as many common positions, as we wanted.

The argument knows nothing about the code except that it is linear and has lists of at most $L$ messages. A longer list only calls for more pins. Lemma 4 extends it to any number of words.

## The step, and what it costs

Our accumulator is a committed word with some linear claims about its message. The step takes two accumulators and two fresh instances of a rank-one constraint system (R1CS), whose witnesses are not yet committed, and returns one accumulator. The verifier opens the two old trees and never the new one. The output has the same agreement threshold as the inputs, so the step can be repeated.

Theorem 7 and Lemma 9 prove the interactive step knowledge sound, round by round, against provers with unlimited computation. With the *low-rate* parameters of Section G, it uses 24 pins and 12 queries, and each round has error at most $2^{-100.3}$. Under Fiat–Shamir that falls to $2^{-128}$ with at most 28 bits of *grinding*, a proof of work before a challenge.

Besides combining words, the step has to turn the fresh instances into linear claims. Our reduction spends a 32-bit field element on every wire, even one that carries a bit, and a hash circuit is mostly bits. A low-rate instance then holds only 22 *hash calls*, or compressions inside the circuit, far too few for the step's own verifier. A longer message raises the rate and calls for more queries. The *closing* parameters are where this settles, with a message just long enough to hold one verifier.

The table compares them with *plain recursion*, in which [our proof system for BLAKE3](../short-proofs/blake3-leaf-proof.md) verifies two of its own proofs. The *mergeable proof* is what the next merger needs. The first line is measured, and Section H computes the second.

| One merge | Hash calls | Proving time | Mergeable proof |
|-|-|-|-|
| Plain recursion | 2,945 | [0.42 s](../../code/zero-knowledge/hiding-binary-iop/merge.out) | 85 kB |
| Our step, closing parameters | 2,044 | over 7 s | 154 MB |

So the step saves 30% of the hash calls, and pays with more than fifteen times the proving time and nearly two thousand times the bytes. Those bytes are the accumulator's message, which the next merger needs. They are about as many as in the uncompressed proof of [145 MB](../../code/shared/tachyon-sizes) that Tachyon's aggregators pass on. The message also reveals the witnesses, so a wallet could not hand it to a stranger. Section H says what we assume in making the step non-interactive, and why its recursive use is heuristic.

## Related work

[Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) show that spot checks can replace homomorphic commitments in accumulation, and [Arc](https://eprint.iacr.org/2024/1731), by the same authors, accumulates Reed–Solomon codewords. Our phase 3 follows Arc's Section 2.1, which commits afresh, binds the new word by out-of-domain evaluations and turns the queried values into conditions on it, as a round of STIR by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) does. The error of those pins is bounded as in STIR's Lemma 4.5. Arc also binds its inputs before it combines them (its Section 2.2), and relies on a proximity gap for the combination.

WARP, by [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753), and FACS, by [Baweja, Mishra, Mopuri and Shtepel](https://eprint.iacr.org/2025/737), have linear-time provers, and we borrow WARP's security definition. [Szepieniec](https://eprint.iacr.org/2024/1752) and [Kohrita, Nikolaev and Silva](https://eprint.iacr.org/2024/1993) carry random evaluations from one step to the next, as we do in Section F. [Guo et al.](https://eprint.iacr.org/2024/1595) and [Zhang et al.](https://eprint.iacr.org/2026/1561) use such evaluations to save queries in polynomial commitments.

There are also routes without pins. [Goyal and Guruswami](https://eprint.iacr.org/2025/2054) prove proximity gaps for folded Reed–Solomon codes beyond the Johnson radius, and [Li et al.](https://eprint.iacr.org/2026/2133) build proofs of proximity on them. [Gao, Cai, Xu and Kan](https://eprint.iacr.org/2025/870) derive a proximity gap from the list bound of any linear code, with an error that grows as $L^2$ and at a higher threshold, about the square root of the list bound's.

## A. Codes and notation

**Fields.** Committed words live in a small field, and challenges in a large one. The small field is $K=\mathrm{GF}(2^{32})$, with primitive element $\gamma$, so that $1,\gamma,\ldots,\gamma^{31}$ is a basis over $\mathrm{GF}(2)$. The large field is $F=\mathrm{GF}(2^{128})$. It has order $q$ and a basis $\omega_1,\ldots,\omega_4$ over $K$.

**Positions.** A position $x$ will hold evaluations at $x,\gamma x,\gamma^2x,\ldots$, and no two positions may share an evaluation point. Fix $`d<32`$ and put $\eta=32-d$. The set $\Lambda$ of *positions* is any set of $N\le 2^d$ elements of $\gamma^d+\mathrm{span}(1,\ldots,\gamma^{d-1})$. For $`0\le j<\eta`$, the elements of $\gamma^j\Lambda$ are polynomials in $\gamma$ of degree exactly $d+j\le 31$, so these $\eta$ sets are disjoint. Multiplying by a power of $\gamma$ shows that the points $\gamma^jx$ are distinct as $x$ ranges over $\Lambda$ and $j$ over any $\eta$ consecutive integers.

**The code.** Fix $m\le\eta$ and $k$, and let $k'=2^{\kappa}\ge k$. The folded Reed–Solomon code encodes a polynomial $f$ of degree below $k$, over $K$ or $F$, as

```math
\mathrm{Enc}(f)(x)=(f(x),f(\gamma x),\ldots,f(\gamma^{m-1}x)).
```

Its rate is $k/(Nm)$. A *row* is a word $\Lambda\to K^m$, and an *$`F`$-word* is a word $\Lambda\to F^m$. A tuple of polynomials *agrees* with a tuple of words at $x$ if every encoding equals its word there. The set of such $x$ is the *joint agreement set*.

**The overlap bound.** Put $\nu=\lfloor(k-1)/m\rfloor$. If $\mathrm{Enc}(f)$ vanishes on more than $\nu$ positions, then $f$ has at least $m(\nu+1)\ge k$ roots, so $f=0$. Hence the joint agreement sets of two distinct tuples, with the same words, meet in at most $\nu$ positions.

**Components.** An $F$-word is just four rows. Write a polynomial over $F$ as $c=\sum_i\omega_if_i$ with $f_i\in K[X]$, and split the word in the same basis. The evaluation points lie in $K$, so $c$ agrees with the $F$-word at $x$ exactly when $(f_1,\ldots,f_4)$ agrees with its four component rows.

**Claims.** We identify a polynomial of degree below $k$ with its coefficient vector in $F^{k'}$, padded with zeros. A *claim* on a tuple $(c_i)$ of vectors is a pair $((W_i),\theta)$ of weights and a value, which asserts that $\sum_i\langle W_i,c_i\rangle=\theta$. For $r\in F^{\kappa}$ put $c[r]=\langle c,\bigotimes_i(1,r_i)\rangle$, where the first factor acts on the lowest index bit. Then $c(z)=c[z,z^2,z^4,\ldots]$, so an evaluation is a claim whose weight is a tensor product, and has a short description.

## B. Bounding the list

### One row

[Guruswami and Rudra](https://arxiv.org/abs/cs/0511072) ("Explicit codes achieving list decoding capacity", 2008) bound the lists of folded codes by interpolation. They find a nonzero polynomial $`P(X,Y_0,\ldots,Y_{s-1})`$ that vanishes to high order at points read from the word. For a message $f$, each agreement with the word then gives roots of

```math
R(X)=P(X,f(X),f(\gamma X),\ldots,f(\gamma^{s-1}X)).
```

With enough agreements $R$ must be zero. So every message on the list solves one equation, and it remains to count the solutions.

The value of $R$ at $\gamma^jx$ depends on $s$ consecutive values of $f$, starting from $f(\gamma^jx)$. Call these *window* $j$ of position $x$. Guruswami and Rudra use only the *full* windows, those that lie among the $m$ values that the position holds. But every one of those values is hashed at each query, so we keep $m$ small, and with $m=s=4$ only window 0 is full.

Window 1 lacks just its last value. We can use such a *partial* window too, by making $P$ vanish there whatever the missing values are. Each further root at a window costs more linear conditions on $P$ than the one before, so the first roots at a partial window can be cheaper than yet more roots at a full one. The hidden-derivative method of [Brakensiek et al.](https://eccc.weizmann.ac.il/report/2026/164/) takes ordinary Reed–Solomon codes of sufficiently low constant rate beyond the Johnson radius, over large prime fields. A partial window is the folded analogue of its constraints, as refined by [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (Definition 3.7).

In the theorem, $\Delta$ bounds the degree of $R$, the set $B$ holds the exponents of $Y$ that $P$ may use, and $\mu_j$ is the multiplicity of the root that we ask of window $j$. The set $I_j$ marks the values of that window that the word supplies. Then $\mathrm{mon}$ counts the monomials of $P$, and $\mathrm{con}$ the conditions at one position.

**Theorem 1 (list bound with partial windows).** Fix $s\ge 1$, $`l<|K|`$ and $`\Delta,k<|K|-1`$. Let $`B\subseteq\{b\in\mathbb{N}^s:|b|\le l\}`$ be downward closed, where $|b|=\sum_ib_i$. Let $\mathcal{W}$ be a set of at most $\eta$ consecutive integers, with multiplicities $\mu_j\ge 0$. Let $`I_j=\{0\le i<s:0\le i+j<m\}`$ and $`|b|_j=\sum_{i\in I_j}b_i`$. With $`(a)_{+}=\max(a,0)`$, put

```math
\mathrm{mon}=\sum_{b\in B}(\Delta-(k-1)|b|+1)_{+},\qquad\mathrm{con}=\sum_{j\in\mathcal{W}}\sum_{b\in B}(\mu_j-|b|_j)_{+}.
```

If $\mathrm{mon}>N\cdot\mathrm{con}$ and $A\sum_j\mu_j>\Delta$, then for every row $u$, at most $L_K=l|K|^{s-1}$ polynomials in $K[X]$ of degree below $k$ agree with $u$ on at least $A$ positions.

*Proof.* First we find $P$, among the polynomials over $K$ spanned by the monomials $X^aY^b$ with $b\in B$ and $a+(k-1)|b|\le\Delta$. There are $\mathrm{mon}$ such monomials. For $x\in\Lambda$ and $j\in\mathcal{W}$, let $`y_i=u(x)_{i+j}`$ for $i\in I_j$ and $y_i=0$ otherwise, and move that point to the origin by putting $`P_{x,j}=P(X+\gamma^jx,Y+y)`$. Since $B$ is downward closed, every $Y$-exponent of $`P_{x,j}`$ lies in $B$. We require $X^aY^b$ to have coefficient zero in $`P_{x,j}`$ whenever $b\in B$ and $`a+|b|_j<\mu_j`$. These are $N\cdot\mathrm{con}$ homogeneous linear conditions, so a nonzero $P$ exists.

Next let $f$ agree with $u$ on $A$ positions, and form $R$ as above. Its degree is at most $\Delta$. At an agreeing position $x$, the polynomial $R(X+\gamma^jx)$ is $`P_{x,j}`$ with each $Y_i$ replaced by $f(\gamma^iX+\gamma^{i+j}x)-y_i$. For $i\in I_j$ the replacement is divisible by $X$. Every monomial left in $`P_{x,j}`$ has $`a+|b|_j\ge\mu_j`$, so $X^{\mu_j}$ divides $R(X+\gamma^jx)$. The points $\gamma^jx$ are distinct, so $R$ has $A\sum_j\mu_j>\Delta$ roots with multiplicity, and $R=0$.

To count the solutions, we pass to a field in which the shift $X\mapsto\gamma X$ is a power map. Let $\alpha$ be a root of $X^{|K|-1}-\gamma$ in an algebraic closure. Then $\alpha^{|K|}=\gamma\alpha$, and $\gamma^{|K|}=\gamma$ gives $\alpha^{|K|^i}=\gamma^i\alpha$. So $\alpha$ has $|K|-1$ conjugates over $K$, and no nonzero polynomial in $K[X]$ of degree below $|K|-1$ vanishes at it.

Write $P=\sum_bP_b(X)Y^b$, and define the univariate polynomial $T(Y)=\sum_bP_b(\alpha)Y^{n_b}$ with $n_b=\sum_ib_i|K|^i$. The exponents $n_b$ are distinct because $`b_i\le l<|K|`$, and some $P_b(\alpha)$ is nonzero because $`\deg P_b\le\Delta<|K|-1`$. So $T\ne 0$, and $\deg T\le l|K|^{s-1}$. As $f(\alpha)^{|K|^i}=f(\gamma^i\alpha)$, we get $T(f(\alpha))=R(\alpha)=0$. The map $f\mapsto f(\alpha)$ is injective on degrees below $k$, so each message on the list gives a different root of $T$. ∎

The bound is only for the analysis: neither the protocol nor its extractor ever computes a list.

The low-rate parameters have $N=12\cdot 3^{14}$, about 57 million positions, with $k=82{,}944$ and $m=4$. There the Johnson radius gives 5.72 bits per query. Full windows give 7.8, at the best $s$ that [our search](../../code/recursion/pinned-accumulation/params.py) found, and partial windows give 8.26. Choosing $B$ to *cap* the degree in each $Y_i$ separately brings this to 8.36, with $L_K\approx 2^{106}$.

### Many rows

Our trees commit to several rows at once, so we need to bound lists of tuples. For $w$ rows the obvious bound is $L_K^w$. [Gopalan, Guruswami and Raghavendra](https://arxiv.org/abs/0811.4395)'s bound does not depend on $w$ (see Lemma 2.10 of the survey by [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680)). It has a factor $L_K^r$ with $r=\lceil\log_2\frac{N-\nu}{A-\nu}\rceil$, and $r=9$ at the low-rate parameters.

At our thresholds, one factor of $L_K$ is enough. Reveal a tuple one entry at a time, and watch its joint agreement set shrink. While the set is large, the Johnson bound limits the entries so far. Once it is small, $A$ is a large fraction of it, and the Johnson bound applies again inside the set, to all the remaining entries. Only the entry that takes the set from large to small needs Theorem 1.

**Lemma 2 (Johnson bound for sets).** Let $a\le n$ and $a^2>n\nu$. Consider a family of subsets of a set with at most $n$ points, each of size at least $a$, with pairwise intersections of size at most $\nu$. It has at most $J(n,a)=n(a-\nu)/(a^2-n\nu)$ members, and $J(n,a)\ge 1$.

*Proof.* Trim the $L'$ sets to size $a$, and let $n_x$ count the sets that contain $x$. Then $\sum n_x=L'a$ and $\sum n_x^2\le L'(a+(L'-1)\nu)$. Cauchy–Schwarz gives $(L'a)^2\le nL'(a+(L'-1)\nu)$, which rearranges to the bound. The last claim is $na\ge a^2$. ∎

**Lemma 3 (interleaving).** Fix $w$ rows, and assume the conclusion of Theorem 1 at $A$. Let $\ell(n)$ be the largest number of $w$-tuples whose joint agreement sets each have at least $A$ points inside one set of at most $n$ positions.

(a) If $A^2>n\nu$ and $A\le n$, then $\ell(n)\le J(n,A)$.

(b) If $n_1\le n$ and $n_1^2>n\nu$, then $\ell(n)\le J(n,n_1)(1+wL_K\ell(n_1))$.

In particular, if $A\le n_1\le N$, $n_1^2>N\nu$ and $A^2>n_1\nu$, then

```math
\ell(N)\le J(N,n_1)(1+wL_KJ(n_1,A)).
```

*Proof.* Part (a) is Lemma 2 with the overlap bound. For (b), fix the set $S$ of at most $n$ positions. For a tuple, let $S_j\subseteq S$ be the joint agreement set of its first $j$ entries. At most $J(n,n_1)$ tuples have $|S_w|\ge n_1$. For any other tuple, let $`j\in\{1,\ldots,w\}`$ be least with $`|S_j|<n_1`$. There are $w$ choices of $j$. The first $j-1$ entries have at most $J(n,n_1)$ choices, by Lemma 2 if $j>1$ and because $J\ge 1$ if $j=1$. Entry $j$ has at most $L_K$ choices. These choices fix $S_j$, and the tuple agrees on $A$ points inside $S_j$, which leaves at most $\ell(n_1)$ tuples. ∎

From here on $A_0$ is an agreement threshold, and $L$ bounds the number of tuples that have joint agreement at least $A_0$ with any 32 or fewer rows, and hence with any eight or fewer $F$-words. At the low-rate parameters $A_0=173{,}521$, which is 0.3% of the positions, and Lemma 3 gives $`L<2^{124.1}`$.

## C. The pinned-curve lemma

We now make the argument with three points precise, for any number of words and any linear code. Let $V$ and $\Sigma$ be $F$-vector spaces, of messages and of symbols, and let $\mathrm{Enc}:V\to\Sigma^{\Lambda}$ be any linear map. Fix words $u_0,\ldots,u_D$ and put $u_y=\sum_iy^iu_i$. A tuple of messages $\mathbf{c}=(c_0,\ldots,c_D)$ traces the *curve* $\mathbf{c}(y)=\sum_iy^ic_i$, which for $D=1$ is our line. Write $`J_{\mathbf{c}}`$ for the tuple's joint agreement set, and $\mathrm{Agr}(u,c)$ for the agreement set of one word and one message.

Fix integers $a,e\ge 1$. We will ask for agreement $a+e$ of the combination, and conclude joint agreement $a$, so $e$ is the *slack*. Assume that every $u_y$ has at most $L$ messages with agreement at least $a+e$, and that the set $\mathcal{L}$ of tuples with $`|J_{\mathbf{c}}|\ge a`$ has at most $L$ members. The $\sigma$ pins are a random linear map $\varphi:V\to F^{\sigma}$, with $\Pr[\varphi(v)=0]\le p^{\sigma}$ for every $v\ne 0$.

Having seen $\varphi$, the prover gives an *answer* $\mathbf{t}=(t_0,\ldots,t_D)\in(F^{\sigma})^{D+1}$, and we put $\mathbf{t}(y)=\sum_iy^it_i$. Three terms describe what fits it.

- A tuple *matches* if $\varphi(c_i)=t_i$ for all $i$.
- A pair $(y,c)$ is a *survivor* if $|\mathrm{Agr}(u_y,c)|\ge a+e$ and $\varphi(c)=\mathbf{t}(y)$. The prover could go on with $c$ after the challenge $y$.
- A survivor is *explained* if $c=\mathbf{c}(y)$ for a matching $\mathbf{c}\in\mathcal{L}$.

A cheating prover hopes for a $y$ with an unexplained survivor. With enough pins there are almost always fewer than $M$ of these. Our parameters take $M=2^{20}$, out of $2^{128}$ challenges.

**Lemma 4 (pinned curves).** In this setting, let $\tau=DN/e$ and $M>\max(\tau,D)$.

(i) For every tuple $\mathbf{c}$ and every $y$, we have $`J_{\mathbf{c}}\subseteq\mathrm{Agr}(u_y,\mathbf{c}(y))`$. For each tuple, at most $\tau$ values $y$ have more than $e$ points in the difference.

Call $\varphi$ *good* if, for every answer,

(ii) at most one member of $\mathcal{L}$ matches, and

(iii) fewer than $M$ values $y$ have an unexplained survivor.

Otherwise $\varphi$ is *bad*, which happens with probability at most

```math
\varepsilon_{\mathrm{pin}}(D,p,\sigma)=p^{\sigma}\left(\frac{(qL)^{D+2}}{(M-D)^{D+1}(M-\tau)}+\frac{L^2}{2}\right).
```

*Proof.* A Vandermonde matrix on $D+1$ distinct values is invertible. So in any vector space, $D+1$ points with distinct $y$ lie on exactly one curve of degree at most $D$, and two distinct such curves meet in at most $D$ values of $y$.

(i) The inclusion is linearity. At $`x\notin J_{\mathbf{c}}`$ the curves $u_y(x)$ and $\mathrm{Enc}(\mathbf{c}(y))(x)$ are distinct, so $x$ agrees for at most $D$ values $y$. There are thus at most $DN$ such pairs $(x,y)$, and at most $DN/(e+1)\le\tau$ values $y$ occur in more than $e$ of them.

(ii) Two distinct members of $\mathcal{L}$ differ in some entry, and both match only if $\varphi$ sends that difference to zero. There are at most $L^2/2$ pairs, which gives the second term.

(iii) We count the accidents, and show that $M$ unexplained survivors take a great many of them. Let $Z$ be the set of pairs $(y,c)$ with agreement at least $a+e$. It does not depend on $\varphi$, and $|Z|\le qL$. Take a sequence of $D+2$ members of $Z$ whose first $D+1$ values $y$ are distinct, and let $\mathbf{c}$ be the curve through those $D+1$. The sequence's *defect* is $c-\mathbf{c}(y)$, where $(y,c)$ is its last member. Let $X$ count the sequences with a nonzero defect that $\varphi$ sends to zero. Then $\mathbb{E}X\le p^{\sigma}(qL)^{D+2}$.

Suppose that for some answer $M$ values $y$ have an unexplained survivor, and fix one for each. Choose $D+1$ of them in order, which can be done in at least $(M-D)^{D+1}$ ways, and let $\mathbf{c}$ be the curve through them. The curves $\varphi(\mathbf{c}(y))$ and $\mathbf{t}(y)$ meet in $D+1$ values, so $\mathbf{c}$ matches. The chosen survivors are unexplained, so $`|J_{\mathbf{c}}|<a`$. Each survivor on the curve therefore has more than $e$ agreeing positions outside $`J_{\mathbf{c}}`$, and by (i) at most $\tau$ of the $M$ lie on it.

Each of the others, at least $M-\tau$ in number, completes a sequence with a nonzero defect, and $\varphi(c)-\varphi(\mathbf{c}(y))=\mathbf{t}(y)-\mathbf{t}(y)=0$. So $X\ge(M-D)^{D+1}(M-\tau)$, and Markov's inequality gives the first term. ∎

Doubling $L$ costs at most $D+2$ bits of this bound, and each pin supplies $\log_2(1/p)$ bits, which for us is 104 to 111. Nothing even requires the list to be smaller than the field: the closing parameters of Section G have $L\approx 2^{152}$.

## D. Round-by-round knowledge soundness

An accumulation step does not accept or reject a statement, but replaces it with another. An *interactive oracle reduction* from a relation $R$ to a relation $R'$ is a public-coin protocol on an instance $\mathsf{x}$, which includes words that the verifier can query. The verifier outputs a new instance $\mathsf{x}'$, or $\bot$.

We want a witness for $\mathsf{x}'$ to yield one for $\mathsf{x}$, and we carry it backward one challenge at a time. A *state* function says whether $w$ is a good witness at each point of the transcript. Nothing that the prover says can make a bad witness good, so a cheating prover needs a lucky challenge.

Formally, the reduction is *round-by-round knowledge sound* with errors $\varepsilon_i$ if there are a state function $`\mathsf{S}(\mathsf{x},tr,w)\in\{0,1\}`$, possibly inefficient, and a deterministic polynomial-time extractor $\mathsf{E}$ such that:

1. $\mathsf{S}(\mathsf{x},\emptyset,w)=1$ exactly when $(\mathsf{x},w)\in R$.
2. If $\mathsf{S}(\mathsf{x},tr,w)=0$, then $\mathsf{S}(\mathsf{x},tr\Vert\pi,w)=0$ for every prover message $\pi$.
3. For every transcript $tr$ before the $i$-th challenge $\chi$, the probability is at most $\varepsilon_i$ that some $w$ has $\mathsf{S}(\mathsf{x},tr\Vert\chi,w)=1$ and $\mathsf{S}(\mathsf{x},tr,\mathsf{E}(\mathsf{x},tr\Vert\chi,w))=0$. We call this event a *flip*.
4. If a full transcript gives $\mathsf{x}'\ne\bot$ and $(\mathsf{x}',w)\in R'$, then $\mathsf{S}=1$.

This follows Definitions 4.1 and 4.2 of [WARP](https://eprint.iacr.org/2025/753), which state item 4 as an equivalence. Redefining $\mathsf{S}$ after the last challenge as membership in $R'$ only turns ones into zeros there, so our protocols meet the stricter form with the same errors. In them, two challenges with no prover message in between may also be sent as one round, whose error is at most the sum of the two.

When the pins are bad, our proofs simply give up. A *flag* is a property of the transcript that is set by a challenge and makes $\mathsf{S}=1$ from then on. We charge its probability to that challenge, and no flip can occur afterward.

Grinding lowers the error of one round by making most of its challenges useless.

**Lemma 5 (grinding).** Let the verifier draw, with the $i$-th challenge, an event of probability $2^{-G}$, for any real $G\ge0$, given which the challenge has its original distribution. It outputs $\bot$ unless the event occurs. Let the prover send an arbitrary nonce before that challenge. Then the $i$-th error becomes $2^{-G}\varepsilon_i$, and the others do not grow.

*Proof.* Set $\mathsf{S}=0$ on every transcript in which the event failed, and ignore the nonce. Items 1, 2 and 4 hold. A flip at challenge $i$ needs both the event and a flip of the old protocol. A flip at a later challenge is a flip of the old protocol. ∎

Under Fiat–Shamir the honest prover tries $2^G$ nonces on average. Interactively it would pass only with probability $2^{-G}$. So our completeness statements are for the protocol without grinding, or for its Fiat–Shamir form with retries.

## E. The pinned fold

The *pinned fold* is Lemma 4 as a protocol. It replaces $D+1$ words, and some claims about their messages, with one word and claims about its message.

The lemma takes care of the words, and the claims follow along if we combine their weights in reverse order. For two words, the claim $\langle W_0,c_0\rangle+\langle W_1,c_1\rangle=\theta$ says that $\theta$ is the middle coefficient of the quadratic $\langle XW_0+W_1,c_0+Xc_1\rangle$. The prover supplies the other two coefficients, and setting $X=y$ gives a claim about $c_0+yc_1$.

Section F will also fold the left and right inputs side by side, so we allow pairs. Let $`\lambda\in\{1,2\}`$. A word is a $\lambda$-tuple of $F$-words, and the message space $V$ consists of the $\lambda$-tuples $(c^{(n)})$ of polynomials over $F$ of degree below $k$, viewed inside $F^{\lambda k'}$. The pin at $z\in F$ is $`\varphi_z(c)=\sum_{n<\lambda}z^{nk'}c^{(n)}(z)`$. This evaluates a polynomial of degree below $\lambda k'$ that is nonzero when $c\ne 0$, so $\sigma$ independent uniform points give a map $\varphi$ with $p=\lambda k'/q$.

An instance of the relation $R_D(a)$ consists of $D+1$ words and $n_c$ claims. A witness is a tuple $\mathbf{c}\in V^{D+1}$ that has $`|J_{\mathbf{c}}|\ge a`$ and satisfies the claims. The fold has three rounds, and its challenges are uniform in $F$.

1. The verifier sends $`z_1,\ldots,z_{\sigma}`$. The prover sends $t_i=\varphi(c_i)$ for $i=0,\ldots,D$.
2. The verifier sends $\beta$, and both parties combine the $n_c$ claims, with coefficients $1,\beta,\ldots,\beta^{n_c-1}$, into one claim $((W_i),\theta)$. Put $W(X)=\sum_iX^{D-i}W_i$ and $`h_{\mathbf{c}}(X)=\langle W(X),\mathbf{c}(X)\rangle`$. This polynomial has degree at most $2D$, and its coefficient of $X^D$ is $\sum_i\langle W_i,c_i\rangle$. The prover sends the other $2D$ coefficients. Let $h$ be the polynomial with those coefficients, and with $\theta$ at $X^D$.
3. The verifier sends $y$. The output is the word $u_y$, with the $\sigma+1$ claims $\langle W(y),c\rangle=h(y)$ and $\varphi(c)=\mathbf{t}(y)$. The honest witness is $\mathbf{c}(y)$.

The fold makes no queries and no new commitment, since a position of $u_y$ can be computed from the same position of the inputs.

**Lemma 6 (the pinned fold).** Let $a\ge A_0$, $a-e>\nu$, $\tau=DN/e$, $M>\max(\tau,D)$ and $\lambda(D+1)\le 8$. The fold is round-by-round knowledge sound from $R_D(a)$ to $R_0(a+e)$, with errors $`\varepsilon_{\mathrm{pin}}(D,\lambda k'/q,\sigma)`$, $(n_c-1)/q$ and $(M+\tau+2D)/q$. If $\mathbf{c}$ satisfies the input claims, then the honest $\mathbf{c}(y)$ satisfies the output claims and agrees with $u_y$ on $`J_{\mathbf{c}}`$.

*Proof.* There are at most eight $F$-words, so the list hypotheses of Lemma 4 hold by the choice of $L$. Set a flag if $\varphi$ is bad. Without the flag, the state is 1 under the following conditions.

| After | The state is 1 if |
|-|-|
| $\varphi$ | $\mathbf{c}\in\mathcal{L}$, and all claims hold |
| $\mathbf{t}$ | $\mathbf{c}\in\mathcal{L}$, it matches, and all claims hold |
| $\beta$ | $\mathbf{c}\in\mathcal{L}$, it matches, and the combined claim holds |
| $h$ | $\mathbf{c}\in\mathcal{L}$, it matches, and $`h=h_{\mathbf{c}}`$ |
| $y$ | $c$ is a witness for the output |

Since $`h=h_{\mathbf{c}}`$ implies the combined claim, items 1, 2 and 4 hold. It remains to bound the flips.

At the first two challenges the extractor is the identity. A flip at $\varphi$ needs the flag. At $\beta$ there is at most one matching $`\mathbf{c}^{*}\in\mathcal{L}`$, and it is fixed before $\beta$ is drawn. If it violates a claim, then it satisfies the combined claim only when $\beta$ is a root of a nonzero polynomial of degree at most $n_c-1$.

At $y$ we exclude three sets of values: the fewer than $M$ of Lemma 4(iii), the at most $\tau$ of Lemma 4(i) for $`\mathbf{c}^{*}`$, and the at most $2D$ roots of $`h-h_{\mathbf{c}^{*}}`$, if that is nonzero. For any other $y$, an output witness $c$ is a survivor, and hence explained. So $`\mathbf{c}^{*}`$ exists and $`c=\mathbf{c}^{*}(y)`$. Then $`h(y)=\langle W(y),c\rangle=h_{\mathbf{c}^{*}}(y)`$, so $`h=h_{\mathbf{c}^{*}}`$, and the state of $`\mathbf{c}^{*}`$ was 1.

The extractor must still find $`\mathbf{c}^{*}`$ on an enormous list, and $c$ tells it where to look. It computes $S=\mathrm{Agr}(u_y,c)$. At most $e$ positions of $S$ lie outside $`J_{\mathbf{c}^{*}}`$, so on $S$ the inputs are nearly codewords. It decodes each $F$-word of each $u_i$ on the $m|S|$ distinct points $\gamma^jx$ with $x\in S$, using the Berlekamp–Welch algorithm for $me$ errors. From $|S|-2e\ge a-e\ge\nu+1$ we get $m|S|\ge k+2me$, so decoding is unique and returns $`\mathbf{c}^{*}`$.

The lemma's last sentence follows from linearity and Lemma 4(i). ∎

## F. The accumulation step

The pinned fold is not yet an accumulation step. To read one position of its output, the verifier must open every tree that went into it, and each fold raises the threshold by $e$. So after folding, the prover commits afresh.

The step first folds the two old accumulators into one word $U$. The prover commits to the message of $U$, in one tree with the two fresh witnesses, and pins single out at most one candidate from the new tree's list. The verifier then reads $U$ at $t$ random positions. Rather than open the new tree to compare, it records these values as claims about the new message, which a candidate far from $U$ is unlikely to satisfy. Last, a *claim reduction* compresses the claims and the fresh instances into a single claim, so that the accumulator does not grow.

### Accumulators and fresh instances

An accumulator's tree holds ten rows. The first four are the components of one $F$-word, which carries everything merged earlier. The other six hold the two latest witnesses, three rows each.

Formally, an accumulator is a tuple $(\pi,b,\mathrm{Cl},\mathsf{h})$. It has a word $\pi$ of ten rows $`\pi_1,\ldots,\pi_{10}`$, a vector $b\in F^6$ and a list $\mathrm{Cl}$ of claims. The *side statement* $\mathsf{h}$ involves no witness: ours will be a claimed evaluation of the circuit's public matrices. Write $H$ for the set of true side statements. The accumulator defines four $F$-words, each computable at a position from $\pi$ at that position:

```math
u_0=\sum_{i=1}^4\omega_i\pi_i,\quad u_1=\sum_{i=1}^4\omega_i\pi_{4+i},\quad u_2=\omega_1\pi_9+\omega_2\pi_{10},\quad u_3=\sum_{i=1}^6b_i\pi_{4+i}.
```

The first three just pack the ten rows. The fourth is for the claim reduction, which ends with a claim about a combination of the six witness polynomials. Unpacking components is not $F$-linear, so that combination gets a word of its own.

A witness for the accumulator, its *message*, is a tuple $`\rho=(\rho_1,\ldots,\rho_{10})`$ of polynomials over $K$ of degree below $k$. Let $c_0,\ldots,c_3$ be the same four combinations of $\rho$. The relation $`R_{\mathrm{acc}}`$ holds if $\rho$ has joint agreement at least $A_0$ with $\pi$, the claims hold for $(c_0,\ldots,c_3)$, and $\mathsf{h}\in H$. It holds *exactly* if moreover $\pi=\mathrm{Enc}(\rho)$.

The map $\rho\mapsto(c_0,c_1,c_2)$ is injective. We also write $\rho=(c_0,w_1,w_2)$, with $w_1=(\rho_5,\rho_6,\rho_7)$ and $`w_2=(\rho_8,\rho_9,\rho_{10})`$, since this is the same data.

A fresh instance $x$ carries no commitment. Its witness $w$ is three such polynomials, like $w_1$ or $w_2$, and $`R_{\mathrm{new}}`$ is the relation that $(x,w)$ must satisfy.

### The protocol

For now the claim reduction is any perfectly complete public-coin protocol $\Pi$ that reads no word. Its input is a list $`\mathrm{Cl}_0`$ of claims on $c_0$, two fresh instances $x_1,x_2$ and two side statements $\mathsf{h}^L,\mathsf{h}^R$. Its output is $(b',\mathrm{Cl}',\mathsf{h}')$ or $\bot$.

By the time $\Pi$ runs, the pins have left at most one candidate, so it never has to deal with a list. We call it *sound for fixed polynomials*, with error $`\varepsilon_{\Pi}`$, if it has a state $\mathsf{T}(\rho,tr)$ such that for every single $\rho$:

- $\mathsf{T}(\rho,\emptyset)=1$ exactly when $`\mathrm{Cl}_0`$ holds, both $(x_i,w_i)$ are in $`R_{\mathrm{new}}`$, and $\mathsf{h}^L,\mathsf{h}^R\in H$.
- No prover message turns 0 into 1, and each challenge does so with probability at most $`\varepsilon_{\Pi}`$.
- $\mathsf{T}=1$ on a full transcript if the output is not $\bot$, $\mathrm{Cl}'$ holds for the combinations of $\rho$ under $b'$, and $\mathsf{h}'\in H$.

The step takes two accumulators over the same code, left and right, and two fresh instances. The positions are split into $t$ *strata* of size $N/t$, and each stratum gets one query. There are four phases.

1. **Fold within each accumulator.** Run the pinned fold with $\lambda=2$, $D=3$ and $\sigma_1$ pins on the pairs $(u_i^L,u_i^R)$, with all $n_c$ claims of both inputs. The result is a pair $(U^L,U^R)$ with $\sigma_1+1$ claims.
2. **Fold left with right.** Run the pinned fold with $\lambda=1$, $D=1$ and $\sigma_2$ pins on $U^L$ and $U^R$. The result is a word $U$ with $\sigma_2+1$ claims. Call its honest message $d$.
3. **Commit, pin and query.** The prover sends the word $\pi'=\mathrm{Enc}(\rho')$ for $\rho'=(d,w_1,w_2)$, where $w_1,w_2$ are the fresh witnesses. From here on $c_0,\ldots,c_3$ are the combinations of $\rho'$, and the claims from phase 2 are claims on $c_0$. The verifier sends $\sigma_0$ uniform points of $F$. The prover answers with $t'=\varphi_0(\rho')$, the values of $c_0+X^{k'}c_1+X^{2k'}c_2$ there. The verifier then draws one uniform position $x$ per stratum, computes $U(x)$ from $\pi^L(x)$ and $\pi^R(x)$, and adds the $tm$ claims $`c_0(\gamma^jx)=U(x)_j`$.
4. **Reduce the claims.** Run $\Pi$ with these $\sigma_2+1+tm$ claims as $`\mathrm{Cl}_0`$. The output is $`(\pi',b',\mathrm{Cl}'\cup\{\varphi_0=t'\},\mathsf{h}')`$. The newest pins do not enter $\Pi$.

**Theorem 7 (the accumulation step).** Let $A_0-e>\nu$ and $M>\max(3N/e,3)$, and let $\Pi$ be sound for fixed polynomials. The step is round-by-round knowledge sound from $`R_{\mathrm{acc}}^2\times R_{\mathrm{new}}^2`$ to $`R_{\mathrm{acc}}`$, with the same $A_0$ on both sides, and with the following errors.

| Phase | Challenges | Errors, in order |
|-|-|-|
| 1 | pins, $\beta$, $y$ | $`\varepsilon_{\mathrm{pin}}(3,2k'/q,\sigma_1)`$, $(n_c-1)/q$, $(M+3N/e+6)/q$ |
| 2 | pins, $\beta$, $y$ | $`\varepsilon_{\mathrm{pin}}(1,k'/q,\sigma_2)`$, $\sigma_1/q$, $(M+N/e+2)/q$ |
| 3 | pins, positions | $\frac{1}{2}L^2(3k'/q)^{\sigma_0}$, $((A_0+2e)/N)^t$ |
| 4 | those of $\Pi$ | $`\varepsilon_{\Pi}`$ each |

If both input accumulators hold exactly and the fresh witnesses are valid, the honest output holds exactly. The verifier reads $t$ positions of each input word and none of $\pi'$.

The proof is easiest to see from the end. Barring a lucky challenge, a witness for the output is the one pinned candidate, and the claim reduction shows that it satisfies the claims from the queries. So its $c_0$ has agreement at least $A_0+2e$ with $U$. Undoing each fold costs $e$, which brings us back to $A_0$.

*Proof.* Let $\mathsf{F}(w_1,w_2)$ say that both $(x_i,w_i)$ are in $`R_{\mathrm{new}}`$ and $\mathsf{h}^L,\mathsf{h}^R\in H$. We set a flag if $\varphi$ is bad in phase 1 or 2, or if $\varphi_0$ is *bad*, meaning that it takes the same value on two distinct tuples that have joint agreement at least $A_0$ with $\pi'$. Without a flag the state is as follows.

*Phases 1 and 2.* On the empty transcript the state is membership in $`R_{\mathrm{acc}}^2\times R_{\mathrm{new}}^2`$. After the first challenge it is the state of Lemma 6 together with $\mathsf{F}$, first with $a=A_0$ and then with $a=A_0+e$. The phases fit together because the output relation $R_0(A_0+e)$ on a pair is the input relation $R_1(A_0+e)$ on its two words. The extractor passes $w_1,w_2$ on unchanged, so a flip is a flip of Lemma 6.

At the first challenge the extractor must also turn eight polynomials over $F$ back into two messages. Let the pairs $(c_i^L,c_i^R)$ be a witness for $R_3(A_0)$, with joint agreement set $J$, so that $|J|>\nu$. On each side, let $\rho_1,\ldots,\rho_8$ be the components of $c_0$ and $c_1$, and let $`\rho_9,\rho_{10}`$ be the first two components of $c_2$. They agree with $\pi$ on $J$. The other two components of $c_2$ encode to zero on $J$, so they are zero by the overlap bound, and so is $`c_3-\sum_ib_i\rho_{4+i}`$. Hence the $c_i$ are the combinations of $\rho$, and both sides are in $`R_{\mathrm{acc}}`$. A flip at this challenge therefore still needs the flag.

*Phase 3.* The witness is now $\rho=(c_0,w_1,w_2)$, and the extractor is the identity from here on. On entry, the state says that $|\mathrm{Agr}(U,c_0)|\ge A_0+2e$, and that the $\sigma_2+1$ claims and $\mathsf{F}$ hold. We add two conditions: after $\pi'$, that $\rho$ has joint agreement at least $A_0$ with it, and after $t'$, that $\varphi_0(\rho)=t'$.

The challenge $\varphi_0$ flips only by being bad. The list has at most $L^2/2$ pairs, each differing by a nonzero polynomial of degree below $3k'$, which gives its error. Otherwise at most one $`\rho^{*}`$ meets the two added conditions, and it is fixed for the rest of the protocol.

After the positions, we replace the condition on $\mathrm{Agr}(U,c_0)$ by the $tm$ new claims. A flip needs $`|\mathrm{Agr}(U,c_0^{*})|<A_0+2e`$, with all $t$ positions in that set. If $a_i$ is the set's density in stratum $i$, this has probability $\prod_ia_i\le(\frac{1}{t}\sum_ia_i)^t$, by the inequality of arithmetic and geometric means.

*Phase 4.* The state is the two added conditions and $\mathsf{T}(\rho,tr)$, which at the start of $\Pi$ is the state just defined. Only $`\rho^{*}`$ can flip, with probability at most $`\varepsilon_{\Pi}`$. An output witness has joint agreement at least $A_0$ with $\pi'$, meets the pins and satisfies $\mathrm{Cl}'$, with $\mathsf{h}'\in H$, so its state is 1.

*Completeness.* For exact inputs, Lemma 6 gives $U=\mathrm{Enc}(d)$ and true claims, and $\Pi$ is complete. ∎

Every challenge that combines claims acts on one candidate, which earlier pins have fixed. That is why the newest pins go into the output as they are. If $\Pi$ compressed them with the rest, an output witness could be any member of the list. Our proof would then give only $`L\varepsilon_{\Pi}`$, which is vacuous at $L\approx 2^{124}$.

### A claim reduction for R1CS

With the polynomials fixed, familiar tools finish the job. The first turns any number of claims about a vector into one evaluation. It repeatedly splits the vector and combines the parts, as the inner-product argument of [Bootle et al.](https://eprint.iacr.org/2016/263) does, and the claim follows along as in Section E.

**Lemma 8 (compressing claims on a fixed vector).** Let $T\in F^{2^{\kappa'}}$, with claims $\langle\Omega_j,T\rangle=\theta_j$ for $`0\le j<n`$. There is a perfectly complete protocol, whose verifier uses only the $\theta_j$, that ends with $`\beta'',\theta^{*}\in F`$, a point $r\in F^{\kappa'}$ and the claim

```math
\Omega^{*}T[r]=\theta^{*},\qquad\text{where }\Omega^{*}=\sum_j(\beta'')^j\Big\langle\Omega_j,\bigotimes_i(r_i,1)\Big\rangle.
```

For every single $T$ it has a state that starts as "all $n$ claims hold" and ends as the output claim. No prover message turns 0 into 1. The challenge $\beta''$ does so with probability at most $(n-1)/q$, and each later one with probability at most $6/q$. If $\Omega_j=\bigotimes_i(a_i,b_i)$, its inner product above is $\prod_i(a_ir_i+b_i)$.

*Proof.* The verifier sends $\beta''$, and the state becomes the combined claim $\langle\Omega,T\rangle=\theta$, whose coefficients are the powers of $\beta''$. If some claim is false, this one holds only at the roots of a nonzero polynomial of degree at most $n-1$.

Each later round splits $T$ and $\Omega$ along the lowest one or two index bits, into $`D+1\in\{2,4\}`$ parts. Put $T(X)=\sum_iX^iT_i$, $\Omega(X)=\sum_iX^{D-i}\Omega_i$ and $h_T=\langle\Omega(X),T(X)\rangle$, whose coefficient of $X^D$ is $\langle\Omega,T\rangle$. The prover sends the other coefficients, and $h$ has those with $\theta$ at $X^D$. The state is $h=h_T$, which implies the claim. The verifier sends $\chi$, and the state becomes the new claim $\langle\Omega(\chi),T(\chi)\rangle=h(\chi)$, with error $2D/q$.

Since $(1,\chi,\chi^2,\chi^3)=(1,\chi)\otimes(1,\chi^2)$ and $(\chi^3,\chi^2,\chi,1)=(\chi,1)\otimes(\chi^2,1)$, either kind of round gives each index bit $i$ a value $r_i$. The vector ends as $T[r]$, and the weight as $`\Omega^{*}`$. The lemma's last sentence is the product rule for tensors. ∎

The second tool is a sumcheck that turns R1CS into linear claims, as in [Setty's](https://eprint.iacr.org/2019/550) Spartan. The weights of those claims depend on the matrices, which the verifier cannot afford to read. So the prover supplies the evaluations that it needs, and the side statement defers their check.

**The relation.** Fix public matrices $`\mathsf{A}_1,\mathsf{A}_2,\mathsf{A}_3\in K^{2^n\times 3k'}`$ and $n_x$ public coordinates. Read $w$ as a vector in $K^{3k'}$, of which $3k$ coordinates are free. Then $`(x,w)\in R_{\mathrm{new}}`$ if $w$ has the values $(1,x)$ at the public coordinates and $`\mathsf{A}_1w\circ\mathsf{A}_2w=\mathsf{A}_3w`$, where $\circ$ is the entrywise product.

**The side statements.** Cut each $`\mathsf{A}_a`$ into three submatrices $`\mathsf{A}_{a,j}`$ of $k'$ columns. Let $\Psi\in K^{16\cdot 2^nk'}$ list the entries of the nine submatrices in turn, with the column index in the lowest bits, followed by zeros. Then $H$ is the set of triples $(\omega,\upsilon,\theta)$ with $\omega\Psi[\upsilon]=\theta$, which is the shape of Lemma 8's output.

**The vectors.** Put $\mathrm{eq}(\zeta)=\bigotimes_i(1-\zeta_i,\zeta_i)$, so that $\hat{v}(\zeta)=\langle v,\mathrm{eq}(\zeta)\rangle$ is the multilinear extension of a vector $v$. Let $v_a\in K^{2^{n+1}}$ list $`\mathsf{A}_aw_1`$ and $`\mathsf{A}_aw_2`$, with index bit 0 choosing the instance. Finally, lay out the message in eight *segments* of length $k'$, as $`T=(\rho_5,\rho_6,\rho_7,c_0,\rho_8,\rho_9,\rho_{10},0)\in F^{8k'}`$.

The reduction $\Pi$ has four stages.

1. The verifier sends $\zeta\in F^{n+1}$. Let $`G(X)=\langle\mathrm{eq}(\zeta),\mathrm{eq}(X)\rangle(\hat{v}_1(X)\hat{v}_2(X)-\hat{v}_3(X))`$, which has degree at most 3 in each variable. The prover must show that $G$ sums to $0$ over $`\{0,1\}^{n+1}`$.
2. They run a sumcheck. In each round the prover sends a cubic $g$. The verifier checks that $g(0)+g(1)$ is the claimed sum and sends $\xi_i$, and the claimed sum becomes $g(\xi_i)$. At the final point $\xi=(\xi_0,\xi')$ the prover sends $\theta_1,\theta_2,\theta_3$, and the verifier checks that $\langle\mathrm{eq}(\zeta),\mathrm{eq}(\xi)\rangle(\theta_1\theta_2-\theta_3)$ is the claimed value. Each statement $`\hat{v}_a(\xi)=\theta_a`$ is a claim on $T$, with weight $`\mathrm{eq}(\xi_0)_i\,\mathsf{A}_{a,j}^{\top}\mathrm{eq}(\xi')`$ on the segment that holds the $j$-th polynomial of $w_i$.
3. They run Lemma 8 on $T$, with $`\mathrm{Cl}_0`$, these three claims and $2n_x$ claims for the public coordinates. Write $r=(r',r'')$ with $r'\in F^{\kappa}$. The prover sends nine values $`\psi_{a,j}`$, claimed to be $`\mathrm{eq}(\xi')^{\top}\mathsf{A}_{a,j}\bigotimes_i(r'_i,1)`$, and the verifier computes $`\Omega^{*}`$ from them. Let $`b'_0`$ and $`b'=(b'_1,\ldots,b'_6)`$ be the entries of $`\bigotimes_i(1,r''_i)`$ at the segments of $c_0$ and $`\rho_5,\ldots,\rho_{10}`$. Then $\mathrm{Cl}'$ is the claim $`\Omega^{*}(b'_0c_0[r']+c_3[r'])=\theta^{*}`$.
4. They run Lemma 8 on $\Psi$, with the nine claimed values, $\mathsf{h}^L$ and $\mathsf{h}^R$. Its output is $\mathsf{h}'$.

**Lemma 9 (claim reduction for R1CS).** Let $`n'=|\mathrm{Cl}_0|+3+2n_x`$. The protocol $\Pi$ is perfectly complete, and sound for fixed polynomials with $`\varepsilon_{\Pi}=\max(n+1,n'-1,10)/q`$. If the weights of $`\mathrm{Cl}_0`$ are sums of scaled tensors, the verifier spends $O(\kappa)$ multiplications per tensor and per public coordinate, plus $O(n+\kappa)$, and never reads the matrices.

*Proof.* Fix $\rho$. The state $\mathsf{T}$ says three things: all checks so far have passed, the *current claim* described below holds, and so does every input claim or side statement not yet used. A failed check gives the output $\bot$, so the state may stay 0.

*Stage 1.* The current claim is that the sum is zero. That sum is the multilinear extension of $v_1\circ v_2-v_3$ at $\zeta$. If this vector is nonzero, its extension is a nonzero polynomial of total degree at most $n+1$, and vanishes with probability at most $(n+1)/q$.

*Stage 2.* After $g$, the current claim is that $g$ is the true partial sum of $G$ in that variable. With the check, this implies the previous claim. After $\xi_i$ it is that $g(\xi_i)$ is the true remaining sum, and two distinct cubics agree on at most 3 points. After the $\theta_a$ it is that the three claims on $T$ hold, which with the check implies that $G(\xi)$ is the claimed value.

*Stage 3.* Lemma 8 applies to the fixed vector $T$, and

```math
T[r]=b'_0c_0[r']+\sum_ib'_i\rho_{4+i}[r']=b'_0c_0[r']+c_3[r'].
```

A unit vector is a tensor of factors $(1,0)$ and $(0,1)$, so the verifier computes the terms of $`\Omega^{*}`$ for the public coordinates as products, like those for the tensors of $`\mathrm{Cl}_0`$. The term for $\theta_a$ is a sum over $i$ and $j$ of three factors: $`\mathrm{eq}(\xi_0)_i`$, the entry of $`(r''_0,1)\otimes(r''_1,1)\otimes(r''_2,1)`$ at the segment, and the true value of $`\psi_{a,j}`$. After the nine values, the current claim is that they are true and $\mathrm{Cl}'$ holds. Then the computed $`\Omega^{*}`$ is the true one, so the output claim of Lemma 8 holds.

*Stage 4.* Each of the eleven statements is a claim on $\Psi$ whose weight is a scaled tensor: either $`\bigotimes_i(r'_i,1)\otimes\mathrm{eq}(\xi')`$ tensored with a unit vector, or $\omega\bigotimes_i(1,\upsilon_i)$. The current claim is $\mathrm{Cl}'$ together with the state of Lemma 8, whose errors are $10/q$ and $6/q$. At the end it is $\mathrm{Cl}'$ and $\mathsf{h}'\in H$, as required.

Completeness holds because true claims give true claims in every stage. ∎

The vector $\Psi$ is enormous, but nobody has to write it out. Combining its parts does not increase its number of nonzero entries, and each of the eleven weights can be computed at one index with $O(n+\kappa)$ multiplications. So proving stage 4 and testing $\mathsf{h}\in H$ take time quasi-linear in the number of nonzero matrix entries.

### Repeating the step

The folds multiply each tensor in a weight only by scalars, so the weights of $`\mathrm{Cl}_0`$ have the form that Lemma 9 asks for. An output has $\sigma_0+1$ claims and one side statement. So $n_c=2(\sigma_0+1)$, and apart from its word an accumulator has $O(n+\kappa+\sigma_0)$ field elements at every depth. For an exact accumulator to start from, take the zero word, with zero values in its claims and $\mathsf{h}=(0,0,0)$. Theorem 7 and Lemma 9 thus give an interactive accumulation scheme for one fixed R1CS.

**Corollary 10 (depth).** Take a directed acyclic graph of $n_s$ steps, run interactively with fresh challenges. Each input accumulator is either the output of an earlier step, possibly reused, or a fixed valid starting accumulator. Let $\varepsilon_i$ be the errors of Theorem 7. Except with probability $n_s\sum_i\varepsilon_i$, a witness for the last output yields witnesses for the fresh instances of every step that it depends on, with one run of the extractor per step.

*Proof.* Each challenge flips with probability at most $\varepsilon_i$, given the past. If none flips, items 4, 3, 2 and 1 of Section D carry any output witness of a step back to input witnesses. Treat the steps in reverse order, and keep one witness per accumulator. ∎

### Two deciders

In the end somebody has to check the accumulator. A *decider* is given $\rho$, and checks the claims and that $\mathsf{h}\in H$. It must also compare $\rho$ with the word, and there are two ways to do so.

The *exact decider* checks that $\pi=\mathrm{Enc}(\rho)$, which for a Merkle tree means recomputing the root. The *sampling decider* draws $t_d$ independent uniform positions after $\rho$ is sent, and checks that $\pi(x)=\mathrm{Enc}(\rho)(x)$ there. At the low-rate parameters it reads 16 positions in place of 57 million.

Sampling is enough to believe an accumulator, but not to merge it. A valid word needs to agree with its message on only $A_0$ positions, while an honest merger needs it to be right at every query.

**Lemma 11 (deciders).** (a) If the exact decider accepts both inputs and the fresh witnesses are valid, it accepts the honest output. Whatever it accepts is in $`R_{\mathrm{acc}}`$.

(b) The sampling decider is round-by-round knowledge sound from $`R_{\mathrm{acc}}`$ to the trivial relation, with error $(A_0/N)^{t_d}$.

(c) Let $A_0\le N-N/t$. There is a member of $`R_{\mathrm{acc}}`$ that the sampling decider accepts with probability $(1-1/t)^{t_d}$, and whose honest merge with any exact accumulator fails except with probability $1/q$. Failing means that the honest $\rho'$ violates an input claim of $\Pi$.

*Proof.* (a) This is the completeness in Theorem 7, and $N\ge A_0$.

(b) After $\rho$ is sent, the state of a witness is that it equals $\rho$ and is valid. After the challenge the state is acceptance, and the extractor returns $\rho$. A flip needs true claims, agreement below $A_0$ and $t_d$ passing positions.

(c) Take an exact accumulator as either input, and spoil one stratum by adding a nonzero symbol to $\pi_1$ at each of its positions. The agreement is still $N-N/t$, but the step always queries that stratum. Only $u_0$ of that side has changed. So at the query, $U-\mathrm{Enc}(d)$ is $\omega_1$ times the symbol for a left input, and that times the $y$ of phase 2 for a right input. Unless $y=0$, a claim in $`\mathrm{Cl}_0`$ is false for $d$. ∎

At the low-rate parameters the spoiled accumulator passes with probability 0.25. It can even come with a valid proof of its last step, since a step never reads $\pi'$. So the sampling decider suits only an accumulator that will not be merged again. Completeness in [WARP's](https://eprint.iacr.org/2025/753) sense needs the exact decider, and WARP's decider also recomputes the root.

### Drawing positions

In our trees each stratum is a ternary subtree, as one BLAKE3 compression can take three digests, and the $t$ roots are hashed into one. So a stratum has $3^{h_0}$ positions, and the verifier must draw one uniformly from random bits. Rejection sampling does this, and its rejections count as grinding.

**Lemma 12 (positions in a ternary tree).** Let $v$ be a uniform 32-bit integer, and $2^c3^{h_0}\le 2^{32}$. Accept if $v=3^{h_0}v_0+v_1$ over the integers, with $`0\le v_0<2^c`$ and $`0\le v_1<3^{h_0}`$. Given acceptance, $v_1$ is uniform, and acceptance is an event as in Lemma 5.

*Proof.* The map $(v_0,v_1)\mapsto v$ is a bijection onto $[0,2^c3^{h_0})$, and no value wraps modulo $2^{32}$. ∎

With $h_0=14$ and $c=9$, drawing 12 positions supplies 9.73 bits of grinding. A circuit that adds modulo $2^{32}$ must not omit the range check on $v_0$. Since 3 is invertible there, the prover could then choose every position.

## G. Parameters

The *low-rate* parameters have the fewest queries, and the *short* ones use a code fifteen times shorter. The *closing* ones have room for the step's own verifier (Section H).

All three use $m=4$, $l=1000$ and $\Delta=(k-1)l$ in Theorem 1, with $B$ the set of $b$ below the caps that have $|b|\le l$, and $w=32$ in the last bound of Lemma 3. The step takes $M=2^{20}$ and $e=\lceil 3N/2^{19}\rceil$. [Our scripts](../../code/recursion/pinned-accumulation/) compute the table, and check the inequalities of the list bound in exact arithmetic.

| | Low-rate | Short | Closing |
|-|-|-|-|
| Positions, $N=t\cdot 3^{h_0}$ | $12\cdot 3^{14}$ | $21\cdot 3^{11}$ | $26\cdot 3^{13}$ |
| Degree bound $k$ | 82,944 | 106,496 | 3,846,144 |
| $\kappa$ | 17 | 17 | 22 |
| Caps on $b_0,\ldots,b_{s-1}$ | 416, 625, 625, 416 | 416, 625, 625, 416 | 241, 426, 538, 426, 241 |
| Multiplicities $`\mu_{-3},\ldots,\mu_3`$ | 0, 25, 107, 214, 107, 25, 0 | 7, 79, 226, 372, 226, 79, 7 | 91, 232, 384, 384, 232, 90, 0 |
| Threshold $A_0$ | 173,521 | 106,923 | 2,721,970 |
| Slack $e$ | 329 | 22 | 238 |
| Overlap $\nu$ | 20,735 | 26,623 | 961,535 |
| $n_1$ in Lemma 3 | 1,251,648 | 365,181 | 6,953,725 |
| List size, $\log_2L$ | 124.0 | 120.3 | 151.9 |
| Inverse rate, $\log_2(Nm/k)$ | 11.43 | 7.13 | 5.43 |
| Bits per query, $\log_2\frac{N}{A_0+2e}$ | 8.364 | 5.120 | 3.928 |
| Bits per query at the Johnson radius | 5.72 | 3.56 | 2.71 |
| Pins $(\sigma_0,\sigma_1,\sigma_2)$ | 4, 12, 8 | 4, 12, 8 | 5, 14, 9 |
| Bits of the pin rounds of phases 1, 2, 3 | 158, 191, 190 | 177, 202, 198 | 169, 174, 219 |
| Bits of the query round + grinding | 100.37 + 27.73 | 107.52 + 20.87 | 102.14 + 26.28 |
| Sampling decider's positions for 128 bits, $t_d$ | 16 | 25 | 33 |

Windows with multiplicity 0 are left out of $\mathcal{W}$. So the low-rate parameters use five, of the $\eta=6$ allowed. Their multiplicities sum to 478, and Theorem 1 applies because $478A_0>\Delta$ and $\mathrm{mon}\approx 5.931\cdot 10^{17}>N\cdot\mathrm{con}\approx 5.884\cdot 10^{17}$.

Grinding brings every round's error to $2^{-128}$ or below. In the query round it comes from Lemma 12, together with a whole number of hash bits that must be zero. The two challenges $y$ have errors at most $2^{-107.4}$ and $2^{-107.7}$, and take 21 bits each. The rest are cheap: 4 bits for each $\beta$ of the folds, 8 for $\beta''$ in stage 3 with up to 257 claims, 5 for $\zeta$ with $n\le 31$, 4 for $\beta''$ in stage 4, and at most 3 for any other round of $\Pi$.

## H. Using the step to merge proofs

To merge proofs we must make the step non-interactive, and then verify each step inside the next.

### Making it non-interactive

Words become Merkle trees, and challenges come from Fiat–Shamir. Suppose that every round has error at most $\varepsilon$, and the attacker makes $Q$ oracle queries. Theorem B.4 of [WARP](https://eprint.iacr.org/2025/753) gives error $(Q+\text{rounds})\varepsilon$ in the state-restoration game, which lets a prover retry challenges as Fiat–Shamir does. Against quantum attackers, Theorems 1 to 3 of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) give $O(Q^2\varepsilon+Q^3/2^{256})$ with 256-bit digests. At $\varepsilon=2^{-128}$ that is about 64 bits before constants, and about 60 with the leading term $320Q^2\varepsilon$, as [we evaluate it](../short-proofs/ligero-polynomial-challenges.md#quantum-queries). Both papers treat a random oracle and ordinary Merkle trees, and we assume their bounds for our step.

In both papers, a witness for a committed word includes its openings (Definition 11.2 of the second). The exact decider recomputes them. A mergeable proof does not carry them, so the sampling decider must instead be compiled together with the last step, as one argument.

Our counts use BLAKE3's compression function in two special ways. The trees put data in place of the key (a node's third child, or 32 bytes of a leaf) and keep 32 bytes of output. The transcript reads all 64 bytes. We [assume that such calls act as a random oracle](../systems/hash-modes.md). For the trees to bind, the function must in particular resist *free-start* collisions, in which the attacker also chooses the key. [Plain recursion](../short-proofs/blake3-leaf-proof.md) needs that too (its Section E).

### Recursion

A mergeable proof is for a public statement, its *header*, made by some application such as a payment. It consists of the header, an accumulator with its message and one layer of its tree, and the proof of its last step. It also carries the application's witness for the header, which no step has proved yet.

A merger takes two of them. For each, it computes the trace of a circuit that verifies the last step and checks the application's witness, and these traces are its fresh witnesses. So a step opens two trees and proves two traces.

This use is heuristic, for the reason that [Chapter 7](../../07-recursion.md) explains. The extractor has to find at least $A_0$ leaves of every earlier tree among the recorded oracle queries, while the circuit evaluates the same hash bit by bit, and we have no model that covers both.

Against a classical attacker, depth adds little to the price of Fiat–Shamir. Over $2^{24}$ steps, the union bound of Corollary 10 loses 24 bits. More queries would win them back in the query round, but the two challenges $y$ would need 45 bits of grinding each, in place of 21, and the cheap rounds up to 32. In the state-restoration game, though, a flip depends only on the instance, the transcript and the new challenge, which is fresh the first time it is derived. So one union bound gives $(Q+n_s\cdot\text{rounds})\varepsilon$ for the whole graph: the steps add to $Q$ rather than multiply it.

### The cost of one merge

A fresh witness has $3k$ wires, and must hold the trace of one verifier. [A script](../../code/recursion/pinned-accumulation/closing.py) counts that trace from Section F, leaving out the application's own logic.

- *Trees.* A leaf has 160 bytes and takes two hash calls, of 96 and 64 bytes. Its path takes $h_0$ more, and joining the strata takes $\lfloor t/2\rfloor$. So opening a tree costs $12(2+14)+6=198$ calls at the low-rate parameters, 283 at the short ones and 403 at the closing ones.
- *Accumulators and transcript.* At the closing parameters, hashing the two input accumulators and the output takes 72 calls, and the transcript 144.
- *Wires.* A call takes 11,184 wires, for its 768 input bits and its [10,416 carries](pinned-folding-level.md). A product in $F$ takes seven, by interpolation over $K$. All the products, and the arithmetic of Lemma 12, come to 106,277 wires, or less than ten calls' worth.

The script looks for the shortest message that holds its own verifier, among codes of at most $2^{26}$ positions and with at most 28 bits of grinding. It finds the closing parameters, with $2\cdot403+72+144=1{,}022$ calls for one verifier. With nine public coordinates, for the constant and a 32-byte digest, 11,536,334 of the $3k=11{,}538{,}432$ wires are in use. A merge proves two verifiers, which gives the opening table's 2,044. The 2,945 calls of plain recursion are also two verifiers. They leave out [about 12,000 multiplications and 1,100 short inner products](../../code/short-proofs/blake3-leaf-proof/counts.out), which have constraints of their own.

Long lists account for most of that saving. With $A_0$ just above the Johnson radius, the same step closes at 37 queries and 1,349 calls for one verifier, so long lists save about a quarter. A longer code helps only a little: with 100 million positions the step closes at 21 queries and 906 calls.

The message has $40k$ bytes, or 154 MB, and the committed word has 6.6 GB. Our [commitment kernel](../../code/recursion/pinned-accumulation/commit.c) encodes ten rows, hashes the leaves and makes the compressions of the tree's nodes. It [takes](../../code/recursion/pinned-accumulation/commit.out) 154 ns per position for $\kappa=18$, on one core. A longer message only adds layers to the transform, so committing to the 41 million positions of the closing code takes over 6 s. Grinding adds 0.8 s on average, at 9 ns per attempt, and the folds and the claim reduction come on top.

So does opening the inputs. A mergeable proof holds only one layer of its tree, so the leaves under each queried node of that layer must be encoded again from the message. If those subtrees have far fewer than $k'$ leaves, the 52 queries, taken one at a time, cost about $40k'$ multiply-adds in $K$ each, or about half as many in all as the commitment's transform. A merger who wants to be sure of succeeding must also recompute the trees of both inputs (Lemma 11), which triples the commitment time.

Stage 4 of the claim reduction and the deciders also read the matrices. With the carries as wires, each bit in a call's later rounds is the XOR of thousands of wires, and a carry's constraint [has](../../code/recursion/pinned-accumulation/entries.out) over 3,000 nonzero entries on average. Taking the upper 31 bits of each sum as the wires instead keeps their number and brings this to about 90, or $10^9$ entries for the hash calls of one verifier. Every weight on $\Psi$ is a tensor, so the rounds of stage 4 on column bits need only the products $`\mathsf{A}_a^{\top}u`$ for three row vectors $u$, and the later rounds only the nine submatrices applied to the folded column vector. So stage 4 takes four passes over the entries, and a decider takes one.

There is no short final proof, so whoever checks the last accumulator receives the whole message. Besides running a decider, they must verify the last step and check the application's witness, which comes in the clear. The message holds the two fresh witnesses of the last step ($\rho_5$ to $`\rho_{10}`$) and a combination of all older ones ($c_0$), so the step misses the goal that [released proofs be unlinkable](../../goals.md#r18).

### Code

Besides the parameters and the commitment kernel, [the code](../../code/recursion/pinned-accumulation/) tries the interpolation of Theorem 1 over $\mathrm{GF}(2^8)$. It also runs Lemmas 8 and 9 over $\mathrm{GF}(2^{16})$, with one index bit per round and a prover that does not adapt to the challenges.
