# The seeded pin: a single-use commitment with more bits per query

When one hash-based proof verifies another, its circuit pays for every hash that the inner verifier computes. Many of those hashes go on *queries*, each of which opens a leaf of a Merkle tree. How few queries can a verifier get away with?

This page builds a commitment in which, at our parameters, a query gives about 1.8 times as many bits of soundness as the usual analysis allows. The idea is to combine the committed polynomials with random polynomials in place of random scalars, and to draw these multipliers from a short seed. The chapters on [short proofs](../../06-short-proofs.md) and [recursion](../../07-recursion.md) say where a ledger uses such proofs.

## The idea

The prover lays out its witness as $w$ polynomials of degree below $k$, the *rows*. It evaluates them at $n$ points and builds one Merkle tree, whose leaf at $x$ holds every row's value at $x$. A cheating prover may commit to any functions $U_1,\ldots,U_w$ on these points, which we call *words*. In the Ligero test of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), the verifier draws random scalars $z_i$, and the prover sends a polynomial $g$ *in the clear*, as a list of coefficients. The verifier then checks that $g(x)=\sum_iz_iU_i(x)$ at a few random points.

If a cheater can pass at no more than $\Theta$ of the $n$ points, each query is worth $\log_2(n/\Theta)$ bits. Interpolation matches any $k$ values, so the best that we could hope for is $\Theta=k$, which gives the *Singleton figure* of $\log_2(n/k)$ bits. The usual analysis reaches the Johnson radius, $\Theta\approx\sqrt{kn}$, and this *Johnson figure* is half as many bits. Our running example has $k=414$ and 230,685 points, so the two figures are 9.12 and 4.56.

To get near $\Theta=k$, try a union bound. Take a single word $U$, and a set of $k+1$ points on which it is not a polynomial of degree below $k$. Then $zU$ is such a polynomial there only if $z=0$, which has probability $1/Q$ in a field of $Q$ elements. The same bound holds for many words, if any one of them is not a polynomial on the set. But the cheater chooses its set after seeing the challenge, and the example has about $2^{4377}$ such sets. The scalars would need thousands of bits each, and so would every coefficient of $g$.

Now let $z$ be a random polynomial of degree at most $r$, so that $g$ has $k+r$ coefficients, and take a set of $k+2r+1$ points. If $zU=g$ on this set and $z\ne 0$, then $U$ is the fraction $g/z$ there, away from the roots of $z$. So unless $U$ is such a fraction, again only $z=0$ passes, and that now has probability $Q^{-(r+1)}$. Each degree that we add makes $g$ one coefficient longer and buys a whole factor of $Q$. It also makes the sets two points larger, and so more numerous, but in a large enough field we gain more than we lose. In the example, a 64-bit field and a degree of about 100 pay for the whole union bound.

Two problems remain. The first is that the verifier must derive the multipliers by hashing. Uniform ones take about 150 kB in the example, which would cost a circuit far more than the queries that they save. So we put $\rho=r+1$ and draw them from a *seed* of $2\rho$ field elements $y_j,\alpha_j$:

```math
z_i=\sum_{j<\rho}y_j\alpha_j^{\,i-1}X^j.
```

The seed takes 1.7 kB, and in the analysis here it costs about 0.1 bit per query. Theorem 1 shows that the test still works. Unless the seed is one of a tiny share, any $g$ that passes at $k+3r$ points or more shows the words to be fractions there, with one common denominator, and these fractions are unique. So $g$ is a *pin*, an early answer that singles out one candidate for what the tree holds. We call this test the *seeded pin*.

The second problem is that fractions are not polynomials. The *evaluation gadget* of Theorem 2 closes that gap with two more clear polynomials and no more queries. Applied to a random combination of the rows, it forces the fractions to be polynomials, and to satisfy a linear claim.

## What it gives, and where it stops

Pin and gadget make a commitment with one Merkle tree (Section D). In the running example a query is worth 8.31 bits, against the Johnson figure of 4.56, and the three clear polynomials take 6.5 kB. Thirteen queries give 108 bits. Twenty bits of *grinding*, a proof of work that the prover must do to learn the queries, bring the error of that round to $2^{-128}$.

As an interactive oracle proof, the protocol is knowledge sound without any assumption (Theorem 3). With masks, the opening of a fixed linear claim reveals only its value, if we set the Merkle digests aside (Theorem 4). Our proof for the non-interactive form covers classical attackers in the random-oracle model (Theorem 5), and Section F says how far a published quantum bound carries over.

The commitment is *single-use*. The root alone does not bind the prover, since the rows are fixed only once $g$ is sent. A second run on the same root, with a new $g$, may refer to other rows (Remark 6).

We price the commitment in *hash calls*, each one BLAKE3 compression of 10,416 AND gates. With a claim reduction for binary R1CS, that is, for quadratic constraints on bits, it gives a fully proved argument (Sections E to G). For a statement of 1,535 hash calls, or $2^{24}$ constraints, we compute a proof of 48 kB whose verifier makes 1,040 calls, for a prover with a budget of $2^{26}$ calls. A proof that folds over several rounds at the Johnson radius would take an estimated 51 kB on the same budget. Our argument does not hide, and its verifier takes linear time. At 128 bits per round, it pays only in a narrow range. Below about $2^{23}$ constraints, a verifier would make fewer calls by taking the witness and recomputing its hashes. Above about $2^{24}$, or $2^{23.5}$ on a budget of $2^{32}$ calls, the folding proof is shorter.

Few queries and a short seed are worth most to a verifier that runs inside a circuit. Section H sketches a recursive design on the commitment, with a cost model and a prototype. Its soundness and hiding are open.

Feneuil and Rivain use the test with scalar multipliers and this union bound, in [threshold computation in the head](https://eprint.iacr.org/2023/1573) and [SmallWood](https://eprint.iacr.org/2025/1085). For scalars, [Jo](https://eprint.iacr.org/2026/1432) also proves the count with which Lemma 4 sharpens the bound. Our [Ligero-style argument](ligero-polynomial-challenges.md) uses uniform polynomials, and [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) covers seeded ones too. Lean checks the core of Theorems 1 to 4 (Section I).

## A. Notation and security definitions

**Fields and words.** We use three finite fields, of any characteristic. The rows and the points lie in $B$. The seed lies in an extension $K$ of size $Q=|K|$, and the other algebraic challenges in an extension $F$ of degree $c=[F:B]$. In the running example $B$, $K$ and $F$ have 32, 64 and 128 bits. $\Omega$ is an algebraic closure of $K$. The domain is $\mathcal{D}\subseteq B$, with $|\mathcal{D}|=n$, and a word is a function on it.

$`E[X]_{<d}`$ is the space of polynomials of degree below $d$ over a field $E$, with $\deg 0=-\infty$. We identify a polynomial of degree below $k$ with its vector of coefficients, whose positions $0,\ldots,k-1$ are called *columns*. So the rows form a $w\times k$ *table*. The inner product is $\langle\omega,f\rangle=\sum_d\omega_df_d$, and likewise for tables.

**Solutions.** To say that a word is a fraction, we clear the denominator. Let $E\supseteq B$ be a field, $V:\mathcal{D}\to E$ a word and $S\subseteq\mathcal{D}$. A *solution of weight $d$* for $V$ on $S$ is a pair $(D,P)$ in $E[X]$ with

```math
D\ne 0,\qquad\deg D\le d,\qquad\deg P<k+d,\qquad D(x)V(x)=P(x)\text{ for all }x\in S.
```

Weight 0 means that $V$ is a polynomial of degree below $k$ on $S$. A solution of weight $d$ is also one of every larger weight. A *common solution* for several words has one $D$ for all of them.

**Soundness.** We prove soundness round by round, which is the form that survives Fiat–Shamir. Each challenge has a small *bad set*, and a prover that is accepted without ever hitting one knows a witness. Our extractor reads only the first two messages and the challenge between them, which will be the words, the seed and $g$.

**Definition 1 (round-by-round knowledge).** A public-coin oracle proof has rounds $i=1,\ldots,J$, each a prover message $m_i$ and then a uniform challenge $\chi_i$. Only $m_1$ is an oracle. It has errors $\varepsilon_1,\ldots,\varepsilon_J$ with extractor $\mathcal{E}(\mathsf{st},m_1,\chi_1,m_2)$ if every prefix $(\mathsf{st},m_1,\chi_1,\ldots,m_i)$ defines a bad set $`\mathcal{B}_i`$ of challenges such that

- (a) $`\Pr[\chi_i\in\mathcal{B}_i]\le\varepsilon_i`$, and
- (b) on every accepted transcript with $`\chi_i\notin\mathcal{B}_i`$ for all $i$, the output of $\mathcal{E}$ is a witness for the statement $\mathsf{st}$.

For the non-interactive argument, the extractor watches the hash queries and never rewinds.

**Definition 2 (adaptive straight-line knowledge).** Sample a random function $\mathsf{H}$. The adversary $\mathcal{A}^{\mathsf{H}}$ outputs $(\mathsf{st},\pi)$, and then the verifier $\mathsf{V}^{\mathsf{H}}(\mathsf{st},\pi)$ runs. The extractor receives $(\mathsf{st},\pi)$ and the queries and answers of both, in order of time. The *knowledge error* is the probability that $\mathsf{V}$ accepts and the extractor's output is not a witness.

The commitment proves one linear claim about the table. A claim reduction is whatever turns a statement into such a claim, and Section E gives one for binary R1CS.

**Definition 3 (claim reduction).** Witnesses are tables $W\in B^{w\times k}$. A claim reduction $\Pi$ is a public-coin protocol without oracles that maps $\mathsf{st}$ and the transcript to a claim $(\omega,v)\in F^{w\times k}\times F$, made of *weights* and a value. It is *complete* if the honest prover with a witness $W$ always obtains $\langle\omega,W\rangle=v$. It is *sound for fixed tables* with errors $\varepsilon_i$ if, for every table $`W^{*}`$ that is not a witness, every prefix defines a bad set of probability at most $\varepsilon_i$, and $`\langle\omega,W^{*}\rangle\ne v`$ on every transcript that avoids all bad sets.

## B. The seeded pin

Fix $k,w,\rho\ge 1$. The multipliers have degree at most $r=\rho-1$, the answer $g$ has $N=k+r$ coefficients, and the union bound runs over sets of $A=N+\rho=k+2r+1$ points. The theorem speaks of sets of at least $`A^{*}`$ points, a threshold that we may choose. Throughout the page, $`A^{*}\ge\max(A,k+3r)`$.

Fix words $U_1,\ldots,U_w:\mathcal{D}\to B$, and a word $U_0:\mathcal{D}\to K$ that will later be a mask. Fix also nonempty sets $\mathcal{Y},\mathcal{A}\subseteq K$, usually all of $K$. A *seed* is $`(y_j,\alpha_j)_{0\le j<\rho}`$ in $(\mathcal{Y}\times\mathcal{A})^{\rho}$. With $0^0=1$, it defines

```math
z_i=\sum_{j<\rho}y_j\alpha_j^{\,i-1}X^j,\qquad U_z(x)=U_0(x)+\sum_{i=1}^wz_i(x)U_i(x).
```

For $`g\in K[X]_{<N}`$, let $`S(g)=\{x:g(x)=U_z(x)\}`$ be the set on which $g$ passes. A seed is *bad* if some $g$ has $`|S(g)|\ge A^{*}`$, and yet $U_1,\ldots,U_w$ have no common solution of weight $r$ over $B$ on $S(g)$.

**Theorem 1 (the seeded pin).** Let $`A^{*}\ge\max(A,k+3r)`$, and put $\eta=1/|\mathcal{Y}|+(w-1)/|\mathcal{A}|$, which is $w/Q$ when $\mathcal{Y}=\mathcal{A}=K$. For any words, a uniform seed is bad with probability at most

```math
\varepsilon_1=\eta^{\rho}\binom{n}{k+2r+1}\Big/\binom{A^{*}-\rho}{k+r}.
```

If a common solution $(D,P_i)$ of weight $r$ exists on a set $S$ with $`|S|\ge A^{*}`$, the fractions $P_i/D$ depend only on the words and $S$.

The bound is a small difference between large exponents. The running example applies it to 211 words, namely 203 rows and the 8 words of the masks in Section D, with $\rho=106$ and $`A^{*}=729`$. A set of $A$ points on which some combination of the words is not a fraction passes with probability at most $\eta^{\rho}\approx 2^{-5965.6}$. There are $2^{6224.4}$ sets of that size, and the divisor is $2^{400.8}$. That leaves about $2^{-142}$.

### The proof

Call a set $T$ *$`V`$-rigid* if the word $V$ has no solution of weight $r$ on $T$. The proof has three steps. If the words have no common solution on $S(g)$, then $S(g)$ is rigid for a single combination of them (Lemmas 1 and 2). A fixed rigid set passes with probability at most $\eta^{\rho}$ (Lemma 3). And a large rigid set contains many rigid sets of size $A$ (Lemma 4), so a cheater needs many of them to pass at once. That is where the divisor comes from.

On enough points, solutions behave as fractions should: they are unique, and they have lowest terms.

**Lemma 1 (least solutions).** Let $(D,P)$ and $(D',P')$ be solutions of weights $d$ and $d'$ for $V$ on $S$, with $k+d+d'\le|S|$. (a) $DP'=D'P$. (b) If $d$ is the least weight of any solution, then $D$ divides $D'$.

*Proof.* (a) The difference has degree below $k+d+d'$ and vanishes on $S$.

(b) Let $D_0=\gcd(D,D')=uD+u'D'$, $D=D_0e$ and $P_0=uP+u'P'$. Then $D_0V=P_0$ on $S$. By (a), $D_0P=uDP+u'DP'=DP_0=D_0eP_0$, so $P=eP_0$. If $\deg e\ge 1$, then $d\ge 1$, $\deg D_0\le d-1$ and $`\deg P_0<k+d-1`$, so $(D_0,P_0)$ is a solution of weight $d-1$. Hence $e$ is a constant. ∎

Adding fractions with different denominators usually makes the denominator grow. So if every word in a vector space has a small denominator, we should expect them all to share one.

**Lemma 2 (common denominator).** Let $E$ be an infinite field, $|S|\ge k+3r$, and $\mathcal{M}$ an $E$-space of words that all have a solution of weight $r$ on $S$. Then they have a common solution of weight $r$.

*Proof.* For each $V\in\mathcal{M}$ fix a solution $(D_V,P_V)$ of least weight, with $D_V$ monic. Take a $V$ for which this weight is largest, say $m\le r$. We show that $D_V$ serves any other $V'\in\mathcal{M}$.

For $s\in E$, the pair $`(D_VD_{V'},\,D_{V'}P_V+sD_VP_{V'})`$ is a solution of weight $2r$ for $V+sV'$. By Lemma 1(b), with $k+r+2r\le|S|$, the denominator $`D_{V+sV'}`$ divides $`D_VD_{V'}`$. There are finitely many monic divisors, so two values $s_1\ne s_2$ share one denominator $`D^{*}`$, with solutions of weight $m$.

Both $V$ and $V'$ are combinations of $V+s_1V'$ and $V+s_2V'$, so each has a solution of weight $m$ with denominator $`D^{*}`$. Now $`D^{*}`$ and $D_V$ are monic denominators of least weight for $V$, and so divide each other. Hence $`D_V=D^{*}`$, which serves $V'$. ∎

The seed enters only through the next lemma. For $\rho=1$ it is the familiar bound for batching by powers $1,\alpha,\alpha^2,\ldots$, which trace the *moment curve*. A nonzero polynomial of degree below $w$ vanishes for at most $w-1$ values of $\alpha$, and for any other $\alpha$ at most one $y$ hits the target. The lemma says that with $\rho$ independent directions, these probabilities multiply.

**Lemma 3 (moment-curve seeds).** Let $\mathcal{N}$ be a subspace of an $\Omega$-space. Let $b$ and $`v_{j,i}`$ be vectors, for $`j<\rho`$ and $1\le i\le w$, and put $`v_j(\alpha)=\sum_i\alpha^{i-1}v_{j,i}`$. Suppose that there are $`\gamma_{j,i}\in\Omega`$ such that the $\rho$ vectors $`u_j=\sum_i\gamma_{j,i}v_{j,i}`$ are independent modulo $\mathcal{N}$. Then, for a uniform seed, $\Pr[b+\sum_jy_jv_j(\alpha_j)\in\mathcal{N}]\le\eta^{\rho}$.

*Proof.* Induct on $\rho$, for all $\mathcal{N}$ and $b$; the case $\rho=0$ is trivial. Let $\mathcal{H}=\mathcal{N}+\mathrm{span}(u_j:j\ge 1)$, so that $u_0\notin\mathcal{H}$. Take a linear functional $\phi$ that vanishes on $\mathcal{H}$, with $\phi(u_0)\ne 0$. Some $`\phi(v_{0,i})`$ is nonzero, so $\phi(v_0(\alpha))$ is a nonzero polynomial in $\alpha$ of degree below $w$. Hence $v_0(\alpha_0)\in\mathcal{H}$ for at most $w-1$ values of $\alpha_0$.

For such a value, fix $y_0$ and apply the induction hypothesis with $b+y_0v_0(\alpha_0)$ in place of $b$. The probability is at most $\eta^{\rho-1}$.

For any other value, put $v=v_0(\alpha_0)$ and $\mathcal{N}'=\mathcal{N}+\Omega v$. The $u_j$ with $j\ge 1$ stay independent modulo $\mathcal{N}'$: if $\sum d_ju_j-sv\in\mathcal{N}$, then $s\ne 0$ would put $v$ in $\mathcal{H}$, and $s=0$ forces every $d_j=0$. The event implies $`b+\sum_{j\ge 1}y_jv_j(\alpha_j)\in\mathcal{N}'`$, which has probability at most $\eta^{\rho-1}$. Given the rest of the seed, at most one $y_0$ works, because $v\notin\mathcal{N}$.

The two cases add up to at most $\eta^{\rho-1}\big((w-1)/|\mathcal{A}|+1/|\mathcal{Y}|\big)$. ∎

**Lemma 4 (many rigid sets).** Fix $V:\mathcal{D}\to\Omega$. A $V$-rigid set $S$ with $|S|\ge A$ contains at least $\binom{|S|-\rho}{N}$ $V$-rigid sets of size $A$.

*Proof.* Supersets of rigid sets are rigid. We first show that every $T_0\subseteq S$ of size $N$ extends to a rigid $A$-subset of $S$. Let $`\mathcal{W}_T`$ be the space of those $D$ with $\deg D\le r$ for which $DV$ agrees on $T$ with some $P$ of degree below $N$. It has dimension at most $\rho$, and $T$ is rigid exactly when $`\mathcal{W}_T=0`$.

Let $T_0\subseteq T\subseteq S$ and $`0\ne D\in\mathcal{W}_T`$. Its $P$ is unique, since $|T|\ge N$, and $D(x)V(x)\ne P(x)$ for some $x\in S$, since $S$ is rigid. Adding $x$ to $T$ removes $D$ and lowers the dimension. After at most $\rho$ steps $T$ is rigid, and we pad it inside $S$ to size $A=N+\rho$.

For the count, we claim that if $S$ is rigid with $|S|=A+j$, and $T_0\subseteq S$ has size $N-m$, then at least $\binom{j+m}{m}$ rigid $A$-subsets of $S$ contain $T_0$. Induct on $j+m$. For $j=0$ take $S$ itself, and for $m=0$ use the extension. Otherwise enlarge $T_0$ to size $N$, extend that to a rigid $A$-set $T$, and pick $x\in S\setminus T$. The set $`S\setminus\{x\}`$ contains $T$, so it is rigid and gives $\binom{j-1+m}{m}$ sets without $x$. The pair $`(S,T_0\cup\{x\})`$ gives $\binom{j+m-1}{m-1}$ sets with $x$. Pascal's rule adds them.

The lemma is the case $T_0=\emptyset$, where $m=N$ and $j+N=|S|-\rho$. ∎

*Proof of Theorem 1.* For $a\in\Omega^w$ put $U(a)=\sum a_iU_i$. Call an $A$-set $T$ *rigid* if it is $U(a)$-rigid for some $a$; this does not depend on the seed. Let $`\mathcal{N}_T`$ be the space of words $\mathcal{D}\to\Omega$ that agree on $T$ with a polynomial of degree below $N$.

For a rigid $T$, the words $x^jU(a)$ with $`j<\rho`$ are independent modulo $`\mathcal{N}_T`$, since a dependence would be a solution. Lemma 3, with $`v_{j,i}=x^jU_i`$, $`\gamma_{j,i}=a_i`$ and $b=U_0$, gives $`\Pr[U_z\in\mathcal{N}_T]\le\eta^{\rho}`$. So the number $Z$ of rigid $T$ with $`U_z\in\mathcal{N}_T`$ has mean at most $\eta^{\rho}\binom{n}{A}$.

Now let the seed be bad, with $g$ and $S=S(g)$. There is no common solution on $S$ over $\Omega$ either. For given one, apply to all its coefficients a $B$-linear map $\Omega\to B$ that is nonzero on the leading coefficient of $D$. The points and the words lie in $B$, so the result would be a common solution over $B$.

By Lemma 2, then, $S$ is $U(a)$-rigid for some $a$. By Lemma 4 it contains at least $`\binom{A^{*}-\rho}{N}`$ rigid $A$-sets, and $g$ shows that $`U_z\in\mathcal{N}_T`$ for each. Markov's inequality for $Z$ gives the bound. Uniqueness is Lemma 1(a), with $k+2r\le|S|$. ∎

The cost model and the prototype of Section H use a *weaker form* of the bound, with the factor $`\binom{A}{\rho}/\binom{A^{*}}{N}`$ in place of $`1/\binom{A^{*}-\rho}{N}`$. It follows from Theorem 1, because with $`j=A^{*}-A`$ the reciprocals of the two factors are $`\prod_{i=1}^j\frac{N+\rho+i}{\rho+i}\le\prod_{i=1}^j\frac{N+i}{i}`$. It needs more multipliers or a higher threshold than Theorem 1, and at the eight sets of Section G it exceeds 1.

### How large the degree must be

The next corollary weighs the gain against the loss. Each point of a set costs the union bound at most $\ell$ bits. Each coefficient of the multipliers buys $\ell'$ bits, and adds two points.

**Corollary 1 (gap to the Singleton figure).** Let $\mathcal{Y}=\mathcal{A}=K$, $`\ell=\log_2(2.72\,n/k)`$ and $\ell'=\log_2(Q/w)>2\ell$. Let $\rho\ge\max\big(2,(k\ell+\lambda)/(\ell'-2\ell)\big)$. Then $\varepsilon_1\le 2^{-\lambda}$ at $`A^{*}=k+3r`$, from $2\rho\log_2Q$ random bits.

*Proof.* We have $`\binom{n}{A}\le(2.72\,n/A)^A\le 2^{\ell(k+2\rho)}`$. The divisor is at least 1, and $k+3r\ge A$ for $r\ge 1$. ∎

So the pin falls short of the Singleton figure by about $\log_2(1+3r/k)$ bits per query. A larger field $K$ shrinks this loss, and we pay for it in $g$, which takes $(k+r)\log_2Q$ bits.

**Corollary 2 (uniform multipliers).** If the $z_i$ are independent and uniform in $`K[X]_{<\rho}`$, Theorem 1 holds with $\eta=1/Q$, from $w\rho\log_2Q$ random bits.

*Proof.* Only Lemma 3 changes. The $`v_{j,i}`$ span at least $\rho$ dimensions modulo $\mathcal{N}$, so some $\rho$ of them are independent modulo $\mathcal{N}$. Fix the coefficients of the others. At most one of the $Q^{\rho}$ values of the remaining coefficients puts the sum in $\mathcal{N}$. ∎

### Three shortcuts that fail

One might hope to conclude that the words are polynomials, to prove Lemma 2 from fewer points, or to halve the seed.

**Remark 1 (denominators occur).** Let $\mathcal{Y}=K$ and $x_0\in B\setminus\mathcal{D}$. Take $U_1=1/(x-x_0)$, and all other words zero. With probability $1/Q$ we have $z_1(x_0)=0$, and then $g=z_1/(X-x_0)$ passes everywhere. Yet no polynomial of degree below $k$ meets $U_1$ on more than $k$ points. So the pin alone cannot give polynomials with an error below $1/Q$, and this is why we need Section C.

**Remark 2 (Lemma 2 is tight).** Let $r\ge 1$, $|S|=k+3r-1$ and $0\notin S$. Write $`\prod_{x\in S}(X-x)=P_2+X^rP_3+X^{2r}P_1`$ with $`\deg P_2,\deg P_3<r`$, so that $\deg P_1=k+r-1$ and $P_2(0)\ne 0$. Take $U_1=P_1$ and $U_2=P_2/X^r$ on $S$. Every combination $a_1U_1+a_2U_2$ with $a\ne 0$ has the solution

```math
(a_2X^r+a_1,\ a_1^2P_1+a_2^2P_2-a_1a_2P_3),
```

as we see by expanding and using $X^rP_1+P_2/X^r=-P_3$ on $S$. But there is no common solution of weight $r$. Lemma 1(a) against $(1,P_1)$ would give $`\deg DP_1<k+r`$, so that $D$ is constant. Against $(X^r,P_2)$ it would then give $X^r\mid P_2$, which is false.

**Remark 3 (two shorter seeds fail).** Let $U_0=0$ and $`n\ge A^{*}`$, and let $\gamma\in B$ have order above $w$. In both examples, choose $a$ and $\gamma$ so that the words have no pole in $\mathcal{D}$. This excludes at most $wn$ values of $a$ and $w^2n$ values of $\gamma$.

(a) Take $z_i=z(\gamma^iX)$ for one uniform $z$ of degree below $\rho$. Let $w>r$ and $U_i=1/(\gamma^ix-a)$, with $0\ne a\in B$. With probability $1/Q$ we have $z(a)=0$, and then $U_z$ is a polynomial of degree below $r$. By Lemma 1(a), a common $D$ would have $w$ distinct linear factors, so none exists.

(b) Take $`z_i=\sum_j\alpha_j^{\,i}X^j`$, without the $y_j$. Let $\rho=2p$, $w\ge 2$ and $U_i=1/(1+\gamma^ix^p)$. With probability $Q^{-\rho/2}$ we have $`\alpha_{j+p}=\gamma\alpha_j`$ for all $`j<p`$, and then $1+\gamma^iX^p$ divides $z_i$. A common $D$ would have coprime factors of total degree $wp>r$. So the exponent $\rho$ in the bound drops to at most $\rho/2$.

## C. Product rounds and the evaluation gadget

Once the pin has given a common solution, any combination $V$ of $U_1,\ldots,U_w$ with coefficients in $F$ is a fraction $P/D$ on $S(g)$. We want to check that this fraction is a polynomial $G$ of degree below $k$, and that $\langle\omega,G\rangle=v$. The plain way is to send $G$ in the clear and compare it with $V$ at the queries. If they agree on $k+r$ points of $S(g)$, then $P=DG$.

But $G$ has $k$ coefficients in the large field $F$, or 6.6 kB in the running example. The gadget does the same job with two polynomials that take 2.3 kB together, and a few short rounds. It cuts $G$ into $\mu$ pieces and folds them into one short polynomial $h$, on which the verifier can check the claim. It then ties $h$ to $V$ by a long polynomial $g_2$ whose coefficients lie in the small field $B$.

### Product rounds

A *product round* of *radix* $R$ is a sumcheck round. It folds $R$ vectors into one, and their $R$ weights into one, and carries along a claim about the sum of their inner products. We need a version in which a vector may be *illegal*, as a fraction that is not a polynomial will be, and in which folding is unlikely to make it legal.

Fix distinct nodes $`\mathsf{n}_0,\mathsf{n}_1,\ldots\in B`$, and a radix $R\ge 2$ with $2R-1\le|B|$. Let $`L_0,\ldots,L_{R-1}`$ be the Lagrange basis on the first $R$ nodes, and $`\Lambda_0,\ldots,\Lambda_{2R-2}`$ the one on the first $2R-1$. For $1\le i\le 2R-2$, put $\kappa_i=\Lambda_i-\Lambda_0$ if $`i<R`$ and $\kappa_i=\Lambda_i$ otherwise.

Let $\mathcal{M}$ be an $F$-space, $`\mathcal{M}_0`$ its subspace of *legal* vectors, and $`\iota:\mathcal{M}_0\to F^d`$ a linear map that reads them. A *state* is a finite family $`(m_{\tau},\omega_{\tau})_{\tau}`$ in $\mathcal{M}\times F^d$, with a value $v$. It *holds* if every $`m_{\tau}`$ is legal and $`\sum_{\tau}\langle\omega_{\tau},\iota m_{\tau}\rangle=v`$.

A product round starts from a state indexed by pairs $(i,\tau)$ with $`i<R`$. The prover sends $`s_1,\ldots,s_{2R-2}\in F`$, the challenge is $\xi\in F$, and the new state is

```math
m_{\tau}(\xi)=\sum_iL_i(\xi)m_{i,\tau},\qquad\omega_{\tau}(\xi)=\sum_iL_i(\xi)\omega_{i,\tau},\qquad v'=\Lambda_0(\xi)v+\sum_i\kappa_i(\xi)s_i.
```

If all vectors are legal, the round polynomial is $`s^{*}(Y)=\sum_{\tau}\langle\omega_{\tau}(Y),\iota m_{\tau}(Y)\rangle`$, of degree at most $2R-2$. The honest message is $`s_i=s^{*}(\mathsf{n}_i)`$. It omits the value at $`\mathsf{n}_0`$, which the verifier infers from $v$, so the round has no check of its own.

**Lemma 5 (product rounds).** If the state holds, the honest message keeps it so for every $\xi$. If it does not hold, then for every message the new state holds for at most $2(R-1)$ values of $\xi$.

*Proof.* Let $s$ have degree at most $2R-2$, with $`s(\mathsf{n}_i)=s_i`$ for $i\ge 1$ and $`s(\mathsf{n}_0)=v-\sum_{1\le i<R}s_i`$. Then $v'=s(\xi)$ and $`\sum_{i<R}s(\mathsf{n}_i)=v`$.

If all vectors are legal, $`\sum_{i<R}s^{*}(\mathsf{n}_i)`$ is the true value of the old claim, and $`s^{*}(\xi)`$ that of the new one. A true claim and the honest message give $`s=s^{*}`$. A false claim gives $`s\ne s^{*}`$, and the two agree at no more than $2R-2$ points.

If some $`m_{i_0,\tau}`$ is illegal, take a functional $\phi$ that vanishes on $`\mathcal{M}_0`$ and not on that vector. Then $`\phi(m_{\tau}(Y))`$ has degree below $R$ and is nonzero at $`\mathsf{n}_{i_0}`$, so $`m_{\tau}(\xi)`$ is legal for at most $R-1$ values. ∎

### Moving to the small field

Let $k=\mu H$. Every $p\in F[X]$ splits uniquely into $\mu$ interleaved pieces, as $`p=\sum_{j<\mu}X^jp_{(j)}(X^{\mu})`$, and weight vectors split in the same way. Product rounds will fold the pieces of $G$ into $`h=\sum_ju_jG_{(j)}`$, which has $H$ coefficients. It remains to check this equation at a random $\zeta\in F$.

The value $`\sum_ju_jG_{(j)}(\zeta)`$ depends only on $G$ modulo $X^{\mu}-\zeta$, where $\zeta$ and $X^{\mu}$ are the same thing. So we may trade one for the other. Say that $c=2$ and $p=q_0+\zeta q_1$, with $q_0$ and $q_1$ over $B$. Then $q_0+X^{\mu}q_1$ has the same remainder as $p$. It is only $\mu$ coefficients longer, and each coefficient has half as many bits. The verifier can also compute its value at a point $x\in B$, by reading $q_0(x)$ and $q_1(x)$ off $p(x)$.

In general, call $\zeta\in F$ a *generator* if $B(\zeta)=F$, so that $1,\zeta,\ldots,\zeta^{c-1}$ is a basis of $F$ over $B$. A generator defines two $B$-linear maps, which make the trade in a polynomial and in its value at $x\in B$. For $`a<c`$, they are

```math
[\cdot]:F[X]\to B[X],\quad\zeta^aX^d\mapsto X^{a\mu+d},\qquad\qquad\pi_x:F\to B,\quad\zeta^a\mapsto x^{a\mu}.
```

Put $`\Phi(p)=p_{(\mu-1)}(\zeta)`$, the top coefficient of the remainder. For $u\in F^{\mu}$, multiplying by $\hat{u}=\sum_ju_jX^{\mu-1-j}$ moves the combination that we want into that position. The next lemma collects these facts. Its last part turns any denominator into a polynomial in $X^{\mu}$, so that a fraction splits into pieces just as a polynomial does.

**Lemma 6 (trading $\zeta$ for $X^{\mu}$).**

- (a) $[\cdot]$ is $B[X]$-linear, and $\deg[p]\le\deg p+(c-1)\mu$.
- (b) $`[p]\,(x)=\pi_x(p(x))`$ for $x\in B$.
- (c) $\Phi(q(X^{\mu})p)=q(\zeta)\Phi(p)$ for $q\in F[Y]$, and $\Phi([p])=\Phi(p)$.
- (d) $`(\hat{u}p)_{(\mu-1)}=\sum_ju_jp_{(j)}`$.
- (e) For $0\ne D\in B[X]$, there are a monic $\bar{D}\in B[Y]$ with $\deg\bar{D}=\deg D$ and a $D'\in B[X]$ such that $\bar{D}(X^{\mu})=DD'$.

*Proof.* It is enough to check (a) to (c) on $p=\zeta^aX^d$. Part (a) is clear, and in (b) both sides are $x^{a\mu+d}$. For (c), $\Phi$ is $F$-linear and $`(X^{\mu}p)_{(j)}=Yp_{(j)}`$, so $\Phi(X^{a\mu+d})=\zeta^a\Phi(X^d)$. For (d), the exponent of $X^{\mu-1-j}X^{a\mu+j'}$ is $\mu-1$ modulo $\mu$ only if $j'=j$, and it is then $a\mu+\mu-1$. For (e), take the characteristic polynomial of multiplication by $X^{\mu}$ on $B[X]/(D)$. By the Cayley–Hamilton theorem, $\bar{D}(X^{\mu})$ is zero in that ring. ∎

### The gadget

The input is a word $V:\mathcal{D}\to F$ and a claim $(\omega,v)\in F^k\times F$. The honest prover has $`G\in F[X]_{<k}`$ with $V=G$ on $\mathcal{D}$. Put $k_2=k+c\mu-1$. Fix a set $F^{\circ}$ of generators, and radices with product $\mu'\ge\mu$. For $`\mu\le j<\mu'`$, put $`G_{(j)}=0`$ and let $`\omega_{(j)}\in F^H`$ be any public vector fixed before step 1.

1. Run product rounds on $`(G_{(j)},\omega_{(j)})_{j<\mu'}`$, one per digit of $j$. They give piece $j$ a coefficient $u_j$, a product of values $L_i(\xi)$, and end with the weight $`\bar{\omega}=\sum_{j<\mu'}u_j\omega_{(j)}`$ and a value $\bar{v}$. Put $`u=(u_j)_{j<\mu}`$.
2. The prover sends $`h=\sum_ju_jG_{(j)}\in F[Y]_{<H}`$. The verifier checks that $\langle\bar{\omega},h\rangle=\bar{v}$. The challenge is $\zeta\in F^{\circ}$.
3. The prover sends $`g_2=[\hat{u}G]\in B[X]_{<k_2}`$. The verifier checks that $\Phi(g_2)=h(\zeta)$.
4. A point $x$ *passes the gadget* if $g_2(x)=\pi_x(V(x)\hat{u}(x))$.

**Theorem 2 (the evaluation gadget).** The honest prover with a true claim passes both checks, and passes at every point.

Now let $0\ne D\in B[X]$ with $\deg D\le r$, let $`P\in F[X]_{<k+r}`$, and let $DV=P$ on $S$. Suppose that $P/D$ is not a polynomial $G$ of degree below $k$ with $\langle\omega,G\rangle=v$. Then there are bad sets of at most $2(R-1)$ values in each round of radix $R$, and of at most $H+r-1$ values of $\zeta$. If the challenges avoid them and both checks pass, fewer than $k_2+r$ points of $S$ pass the gadget.

*Proof.* Completeness follows from Lemma 5, Lemma 6(b) to (d), and the bound $`\deg[\hat{u}G]\le(\mu-1)+(k-1)+(c-1)\mu<k_2`$.

For soundness, we first split the fraction into pieces. With Lemma 6(e), put $M=D'P$, so that $P/D=M/\bar{D}(X^{\mu})$. The degree of $M$ is below $(\mu-1)r+k+r=\mu(H+r)$, so $`\deg M_{(j)}<H+r`$. We have $P=DG$ exactly when $`M_{(j)}=\bar{D}G_{(j)}`$ for all $j$, and $`\deg G<k`$ exactly when all $`\deg G_{(j)}<H`$.

So take $\mathcal{M}=F[Y]$, $`\mathcal{M}_0=\bar{D}\cdot F[Y]_{<H}`$ and $\iota(\bar{D}q)=q$. Put $`M_{(j)}=0`$ for $j\ge\mu$; these vectors are legal and add nothing to the sum. By hypothesis the state $`(M_{(j)},\omega_{(j)},v)`$ does not hold. Outside the bad sets of Lemma 5, neither does the last state $(m,\bar{\omega},\bar{v})$, where $`m=\sum_ju_jM_{(j)}`$. Since $h$ passes its check, $m-\bar{D}h\ne 0$. This polynomial has degree below $H+r$, and its roots are the bad $\zeta$.

Finally let $\Delta=Dg_2-[\hat{u}P]$, which has degree below $k_2+r$ by Lemma 6(a). If $\Delta=0$, multiplying by $D'$ gives $\bar{D}(X^{\mu})g_2=[\hat{u}M]$. Applying $\Phi$ then gives $\bar{D}(\zeta)h(\zeta)=m(\zeta)$, so $\zeta$ is bad. Otherwise $\Delta\ne 0$. At a passing $x\in S$ we have $`D(x)g_2(x)=\pi_x(P(x)\hat{u}(x))=[\hat{u}P]\,(x)`$, so $x$ is a root of $\Delta$. ∎

### Why $\zeta$ must be a generator

To evaluate $\pi_x(e)$, a circuit takes the coordinates of $e$ from the prover as a *hint*, and checks that they add up to $e$. That is sound only if the coordinates are unique. The next lemma gives a test for generators and a way to draw them directly, and says what a hint is worth with and without one.

**Lemma 7 (generators and hints).**

- (a) $\zeta$ is a generator if $\zeta^{|B|^{c/p}}\ne\zeta$ for every prime $p\mid c$.
- (b) Let $c\ge 2$ and $|B|$ be powers of 2, let $F'$ be the subfield with $[F:F']=2$, and let $\vartheta\in F\setminus F'$. The elements $z_0+\vartheta z_1$, with $z_0,z_1\in F'$ and one fixed bit of $z_1$ equal to 1, are $|F|/2$ generators.
- (c) If $\zeta$ is a generator and $`\sum_{a<c}e_a\zeta^a=e`$ with $e_a\in B$, then $\sum_ae_ax^{a\mu}=\pi_x(e)$.
- (d) If $\zeta$ is not a generator and $\zeta\ne x^{\mu}$, the decompositions of $e=0$ make $\sum_ae_ax^{a\mu}$ take every value in $B$.

*Proof.* (a) A proper subfield $B(\zeta)$ has degree dividing some $c/p$, and is fixed by that power. (b) Every proper intermediate field lies in $F'$, and $z_0+\vartheta z_1\in F'$ with $z_1\ne 0$ would put $\vartheta$ in $F'$. The map $(z_0,z_1)\mapsto\zeta$ is a bijection onto $F$. (c) This is the definition. (d) Let the $e_a$ be a $B$-multiple of the coefficients of the minimal polynomial of $\zeta$, whose degree is below $c$. That polynomial has the root $x^{\mu}\in B$ only if $\zeta=x^{\mu}$. ∎

**Remark 4 (the generator rule is essential).** Our gadget can be forged in a circuit that takes hints but does not enforce $\zeta\in F^{\circ}$. Let $F=\mathrm{GF}(2^{128})$ and $B=\mathrm{GF}(2^{32})$. The forger commits to zero words and sends an $h$ over $F'$ that meets its false claim, which is possible when the entries of $\bar{\omega}$ span $F$ over $F'$. It retries until $\zeta\in F'\setminus B$. Then $h(\zeta)\in B(\zeta)$, so some $g_2$ passes step 3, and by (d) some hint passes at every point. This costs about $2^{64}$ times the grinding of that round. So the verifier must use (a) or (b), both inside and outside the circuit.

## D. The one-tree oracle proof

We can now assemble the protocol. The prover commits to its rows and pins them with $g$. A claim reduction $\Pi$ turns the statement into one linear claim about the table. Product rounds fold the rows into one, the gadget opens that row, and a single set of $t$ queries checks both $g$ and $g_2$.

The rest is there for hiding. Each row gets a *tail* of $t$ random coefficients, to cover the $t$ opened leaves. Three random polynomials, the *masks*, are committed beside the rows: $f_0$ covers $g$, and $p$ and $p'$ cover the polynomial that the gadget opens. Some coefficients of $p$ also serve as one-time *pads* for the messages of the row rounds, much as [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) pad a prover's messages in VEIL. The pads are never revealed. Both sides keep track of their effect on the claim in a vector $l$, and the gadget checks the padded claim. Doing so exposes a cross term, which one more random column, the *filler*, covers.

**Layout.** Fix row radices $R_1,\ldots,R_e$ with product at least $w$. Row $i$ has the digits of $i-1$, and the first radix acts on the lowest digit. Missing rows are zero vectors with zero weights. Assume that $t\mid n$ and $k>t+\sum 2(R_i-1)$, and split $\mathcal{D}$ into $t$ *strata* of $n/t$ points, one for each query.

Columns $0,\ldots,t-1$ are the tail, column $t$ is the filler, and the others hold *data*. The relation, and all weights $\omega$ that $\Pi$ outputs, ignore tail and filler. The row rounds have $\sum 2(R_i-1)$ messages, each one field element. Give each message its own column in $[t,k)$ for its pad, with the last message of the last round at the filler, and let $\mathcal{J}$ be the set of these columns.

Fix a $B$-basis $\theta_1,\ldots,\theta_c$ of $F$, in which $p$ and $p'$ each take $c$ rows. So there are $w'=w+2c$ words over $B$, and $\varepsilon_1$ is the bound of Theorem 1 for that many. Put $`\Theta=\max(A^{*},k_2+r)-1`$.

1. *Commit.* The prover takes rows $`f_1,\ldots,f_w\in B[X]_{<k}`$, with the witness as data and with uniform tail and filler. It draws uniform masks $`p,p'\in F[X]_{<k}`$ and $`f_0\in K[X]_{<N}`$, and writes $`p=\sum\theta_af_{w+a}`$ and $`p'=\sum\theta_af_{w+c+a}`$ with these $f_i$ in $B[X]$. At $x$ the oracle holds the *leaf* $`(U_0(x),\ldots,U_{w'}(x))`$, where $U_i=f_i$ on $\mathcal{D}$. The challenge is a seed.
2. *Pin.* The prover sends $`g=f_0+\sum_{i=1}^{w'}z_if_i\in K[X]_{<N}`$.
3. *Reduce.* Both run $\Pi$ and obtain $(\omega,v)$. They set $l=0\in F^k$.
4. *Row rounds.* They run product rounds on $`(f_i,\omega_i)_i`$. The prover sends the padded messages $`\tilde{s}_i=s_i+p_{d_i}`$, where $d_i$ is the column of that message. Both set $`v\gets\Lambda_0(\xi)v+\sum\kappa_i(\xi)\tilde{s}_i`$ and $`l\gets\Lambda_0(\xi)l+\sum\kappa_i(\xi)\mathbf{1}_{d_i}`$, with unit vectors $`\mathbf{1}_d`$. The rounds give row $i$ a coefficient $\varrho_i$, a product of Lagrange values, and end with $f=\sum\varrho_if_i$ and $\omega'=\sum\varrho_i\omega_i$. The claim is now $\langle\omega',f\rangle+\langle l,p\rangle=v$.
5. *Cross terms.* The prover aborts unless the public event *Good* holds: $l_t\ne 0$, $`\omega'_d\ne 0`$ for some $d\notin\mathcal{J}$, and $\varrho_1,\ldots,\varrho_w$ span $F$ over $B$. It sends $`e_{-1}=\langle l,f\rangle`$, $e_1=\langle\omega',p\rangle+\langle l,p'\rangle$ and $e_2=\langle\omega',p'\rangle$. The challenge is $`b\in F\setminus\{0\}`$.
6. *Gadget.* Both run the gadget on the word $`V=\sum\varrho_iU_i+b\sum\theta_aU_{w+a}+b^2\sum\theta_aU_{w+c+a}`$, with weight $\omega'+l/b$ and value $`v+e_{-1}/b+be_1+b^2e_2`$. The prover uses $G=f+bp+b^2p'$. Any extra weights $`\omega_{(j)}`$, $j\ge\mu$, depend only on $\omega$ and the challenges.
7. *Queries.* After $g_2$, the challenge is one uniform point $x_s$ per stratum. The verifier reads these $t$ leaves. It accepts if both checks of the gadget hold, and every $x_s$ lies in $S(g)$ and passes the gadget.

The message format enforces all degree bounds, and consecutive prover messages count as one. Steps 4 to 7 are the *opening* of the table that $g$ has pinned. Where hiding is not wanted, the *unmasked variant* deletes the masks, tail, filler, pads and step 5, and has $w'=w$ and $G=f$.

### Knowledge soundness

**Theorem 3 (knowledge).** Let $\Pi$ be complete and sound for fixed tables. The honest prover is accepted unless it aborts. The protocol satisfies Definition 1 with these errors.

| Challenge | Error |
| --- | --- |
| The seed | $\varepsilon_1$ |
| The rounds of $\Pi$ | those of $\Pi$ |
| A product round of radix $R$ | $2(R-1)/\vert F\vert$ |
| $b$ | $3/(\vert F\vert-1)$ |
| $\zeta$ | $(H+r-1)/\vert F^{\circ}\vert$ |
| The query points | $(\Theta/n)^t$ |

The extractor runs Berlekamp–Welch decoding for $r$ errors on the first $k+2r$ points of $S(g)$, for each of $U_1,\ldots,U_w$. In case (b) of Definition 1, its output agrees with these words jointly on at least $`A^{*}-r`$ points. The same holds for the unmasked variant.

At such low agreement, the words may be close to many tables at once, and an analysis would usually multiply each error by the size of that list. No error here carries such a factor, because $g$ has already picked one table. For the same reason, every challenge of $\Pi$ must come after $g$.

A query falls short of the Singleton figure by the *gap* $\log_2(\Theta/k)$. The running example has $`A^{*}=729`$ and $k_2+r=590$, so the pin sets $\Theta=728$, and the gap is 0.81 bit.

*Proof.* We use two facts. First, for any $`p^{*}\in F^k`$, the quantity $`v-\langle l,p^{*}\rangle`$ follows the update of an unpadded round with messages $`\tilde{s}_i-p_{d_i}^{*}`$. Second, for any $f$, $p$ and $p'$,

```math
\langle\omega'+l/b,\ f+bp+b^2p'\rangle=\langle l,f\rangle/b+\big(\langle\omega',f\rangle+\langle l,p\rangle\big)+b\big(\langle\omega',p\rangle+\langle l,p'\rangle\big)+b^2\langle\omega',p'\rangle.
```

The constant term is the padded claim, and the other three are the messages of step 5. Completeness follows from these facts, Lemma 5 and Theorem 2. For knowledge, we define the bad sets.

*Seed and queries.* $`\mathcal{B}_1`$ is the set of bad seeds. Let $S=S(g)$, and let $\mathrm{Pass}\subseteq S$ be the points that also pass the gadget. The last set $`\mathcal{B}_J`$ consists of the tuples inside $\mathrm{Pass}$ if $|\mathrm{Pass}|\le\Theta$, and is empty otherwise. If $\mathrm{Pass}$ has densities $\delta_s$ in the strata, its probability in the first case is $\prod\delta_s\le(\frac{1}{t}\sum\delta_s)^t\le(\Theta/n)^t$. If $`|S|<A^{*}`$, or there is no common solution on $S$, all other bad sets are empty.

*The pinned table.* Otherwise fix a common solution $(D,P_i)$ by a deterministic rule. The masks have the numerators $`P_p=\sum\theta_aP_{w+a}`$ and $`P_{p'}=\sum\theta_aP_{w+c+a}`$. A numerator is legal if its fraction is a polynomial of degree below $k$: that is, $`\mathcal{M}=F[X]_{<k+r}`$, $`\mathcal{M}_0=D\cdot F[X]_{<k}`$ and $\iota(Dq)=q$. All of this is fixed before the second challenge.

If $P_1,\ldots,P_w$ are legal, division with remainder shows that the rows of $`W^{*}=(P_i/D)_i`$ lie in $`B[X]_{<k}`$. They equal the $U_i$ on $S$, except at the at most $r$ roots of $D$, so unique decoding returns them. If $`W^{*}`$ exists and is a witness, all other bad sets are empty. Otherwise use the bad sets of $\Pi$ for $`W^{*}`$ if it exists, and none if it does not. Outside them, the state $(P_i,\omega_i,v)$ does not hold.

*Row rounds.* If $P_p$ or $`P_{p'}`$ is illegal, use no bad sets. Otherwise let $`p^{*}=\iota P_p`$, and use Lemma 5 for the unpadded rounds. Outside its bad sets, either $P_f=\sum\varrho_iP_i$ is illegal, or $`\langle\omega',\iota P_f\rangle+\langle l,p^{*}\rangle\ne v`$.

*The challenge $b$.* Let $`P=P_f+bP_p+b^2P_{p'}`$, so that $DV=P$ on $S$. If one of the three is illegal, a functional as in Lemma 5 shows that $P$ is legal for at most 2 values of $b$. If all are legal, take the difference between the two sides of the new claim and multiply it by $b$. The result is a polynomial of degree at most 3 in $b$, with a nonzero linear coefficient. So outside at most 3 values the hypothesis of Theorem 2 holds, and that theorem supplies the remaining bad sets.

For part (b) of Definition 1, take an accepted transcript that avoids all bad sets. Then $|\mathrm{Pass}|>\Theta$, so $`|S|\ge A^{*}`$ and a common solution exists. If $`W^{*}`$ were missing or not a witness, Theorem 2 would give $`|\mathrm{Pass}|<k_2+r`$, a contradiction. For the unmasked variant, drop the masks and the paragraph on $b$. ∎

**Remark 5 (slack).** A better analysis could lower $\Theta$ only so far. A prover with honest rows and a false claim can adjust $h$ and add $Zq$ to $g_2$, where $Z$ has $k_2-c$ of the points as its roots and $`\deg q<c`$. If $q\mapsto\Phi(Zq)$ is onto $F$, it can make both checks hold, and those points still pass. So $\Theta$ cannot drop below $k_2-c$, which is 481 in the running example, against our 728.

### What a root commits to

**Remark 6 (a root is single-use).** Take $m$ unrelated witnesses and $m$ disjoint sets $T_j\subseteq\mathcal{D}$, and let the oracle hold the honest leaves of witness $j$ on $T_j$. For every seed and every $j$, the honest messages for witness $j$ pass at all points of $T_j$. If two such sets halve each stratum, the run for either witness is accepted with probability about $2^{-t}$, which is $2^{-13}$ in the running example.

If $`|T_j|=A^{*}`$ and the seed is not bad, Lemma 1(a) on $T_j$ shows that the extractor returns witness $j$ from its messages. So one root can hold $`m=\lfloor n/A^{*}\rfloor`$ witnesses, or 316 in the example. A root therefore cannot serve as the digest of a set or as the oracle of an accumulator, and a second run on the same root, with a new $g$, may refer to another table.

Over a small enough field, even a random word is this close to a great many polynomials. On average, a uniform word over $B$ agrees on exactly $a\ge k$ points with $\binom{n}{a}|B|^{k-a}(1-1/|B|)^{n-a}$ polynomials of degree below $k$. We [compute](../../code/short-proofs/seeded-polynomial-pin/uniform.py) that in the running example this mean is at least 1 only up to $a=602$, below $\Theta=728$. But for the parameter sets of Section G in which $B$ has 16 and 20 bits, it is still about $2^{1533}$ and $2^{4710}$ at $`a=A^{*}`$. [Fenzi and Sanso](https://eprint.iacr.org/2025/2197) show how such lists cost soundness when a prover can pick its codeword after the claim is drawn. Theorem 3 is unaffected, because $g$ fixes $S$ and the table before any challenge of $\Pi$.

### Hiding

The verifier's *view* consists of the messages of steps 2 and 4 to 6 and the $t$ opened leaves. If the prover aborts, it consists of those messages up to the abort.

**Theorem 4 (the opening hides).** Fix $(\omega,v)$ and all challenges of steps 1 and 4 to 7. The view has the same distribution for all data with $\langle\omega,W\rangle=v$. Each single leaf is uniform.

Suppose also that a column of $\omega$ outside $\mathcal{J}$ is nonzero, and that some $e'$ has $`R_1\cdots R_{e'}\le w`$ and $`\sum_{i\le e'}(R_i-1)\ge c-1`$. Then, over uniform challenges, Good fails with probability at most $e'\epsilon_F+4\sum_i(R_i-1)/|F|$, where $\epsilon_F$ is the fraction of non-generators in $F$.

*Proof.* For fixed challenges, the view is an additive function of the data and the prover's randomness, which is uniform on a group. So it suffices, for data $\Delta$ with $\langle\omega,\Delta\rangle=0$, to find randomness that makes the view zero. Adding it maps the randomness for $W$ bijectively to that for $W+\Delta$, and keeps the view.

All folded weights vanish on tail and filler, so the $s_i$ and $\langle\omega',f\rangle$ depend on $\Delta$ only. Set the pads to $`p_{d_i}=-s_i`$. Then all $`\tilde{s}_i=0`$, and completeness gives $\langle\omega',f\rangle+\langle l,p\rangle=0$. Whatever else we choose, we set $f_0=-\sum z_if_i$ last, so that $g=0$. This settles the case of an abort.

Under Good we make four more choices, in order.

1. Choose the filler entries so that $\langle l,f\rangle=0$. This is possible because $l_t\ne 0$, the $\varrho_i$ span $F$, and $l$ vanishes on the tail.
2. At a column $d\notin\mathcal{J}$ with $`\omega'_d\ne 0`$, choose $p_d$ so that $\langle\omega',f\rangle+b\langle\omega',p\rangle=0$, with $p$ zero on the remaining columns outside the tail.
3. Choose the tails by interpolation, so that $f_1,\ldots,f_w$ and $p$ vanish at the $t$ points. This changes none of the inner products.
4. Set $p'=-(f+bp)/b^2$.

Then $G=0$, so all the gadget's messages are zero. Also $`e_{-1}=0`$, $e_2=0$ and $e_1=-\langle\omega',f\rangle/b-\langle l,p\rangle/b=0$. At the $t$ points $p'$ vanishes. So do the components of $p$ and $p'$, because the points lie in $B$, and therefore so does $f_0$. The whole view is zero. A single leaf is uniform because the constant terms of all rows and masks are uniform.

It remains to bound the three ways in which Good can fail. First, $`l_t=\Lambda_{2R_e-2}(\xi_e)`$, which has $2R_e-2$ roots. Second, a nonzero column of $\omega$ folds to zero for at most $R_i-1$ challenges in round $i$.

For the span, look at the rows whose digits beyond $e'$ are zero. Their $\varrho_i$ are all the products from the first $e'$ rounds, times a common factor $`\prod_{i>e'}L_0(\xi_i)`$, whose terms have $R_i-1$ roots each. The nodes lie in $B$, so round $i$ replaces the span $\mathcal{V}$ of the products by $\mathcal{V}+\xi\mathcal{V}+\ldots+\xi^{R_i-1}\mathcal{V}$. That is the step $\mathcal{V}\mapsto\mathcal{V}+\xi\mathcal{V}$, repeated $R_i-1$ times. If $\xi$ is a generator and $\xi\mathcal{V}\subseteq\mathcal{V}\ne 0$, then $\mathcal{V}$ is an $F$-space and equals $F$. So if the first $e'$ challenges are generators, each step raises the dimension until it is $c$. ∎

For $c=4$, $|F|=2^{128}$ and radix 3, this bound on an abort is about $2^{-63}$. It affects completeness only.

Theorem 4 is for one opening. With a second one on the same root, the leaves alone show up to $2t$ values of each row, against its $t+1$ random coefficients, and so reveal up to $t-1$ linear combinations of that row's data. Nor does the theorem cover the messages of $\Pi$, weights that depend on them, or the digests of unopened leaves. The page on [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) hides 256-bit digests statistically, with a 72-byte salt per leaf. For the parameter sets of Section G that is 4 to 44 MB of true randomness. The running example and the merging prototype each need 17 MB, which takes about 2 s from the hardware source measured there and can be drawn ahead of time. With salts expanded from a short secret, hiding is computational.

## E. A claim reduction for binary R1CS

Section D proves one linear claim about a table over $B$. The statements that we care about, such as hash computations, are quadratic constraints on bits. So take $B=\mathrm{GF}(2^{\beta})$ and pack $\beta$ witness bits into each data entry of the table, or *cell*. A standard sumcheck turns all the constraints into one linear claim about the bits. But a bit is not a $B$-linear function of its cell, so this is not yet a claim that we can open.

To see the way out, take $\beta=2$, so that a cell is $`W=\mathsf{w}_0+\mathsf{w}_1\vartheta`$ with $\vartheta^2=\vartheta+1$. Then $`\mathsf{w}_1=W+W^2`$, and $`\mathsf{w}_0`$ is also a combination of $W$ and $W^2$. So a linear claim about all the bits has the form $\langle\psi,W\rangle+\langle\psi',W^2\rangle=v'$, where $W$ is now the whole table, squared cell by cell. In characteristic 2, squaring is additive and invertible, so the second term is the square of $y=\langle\sqrt{\psi'},W\rangle$. The prover sends $y$. That leaves two linear claims, $\langle\sqrt{\psi'},W\rangle=y$ and $\langle\psi,W\rangle=v'-y^2$, and a random combination makes them one.

In general the claim involves $\beta$ powers $W,W^2,W^4,\ldots$, and each factor of $\beta$ gets a round that divides their number by that factor. For $\beta=32$, five rounds of one field element each are enough. This is a form of the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504).

### The reduction

The letters $\tau,u,d,y,a,\gamma,M,T$ are local to this section. Write $\mathrm{Fr}(y)=y^2$ for the Frobenius automorphism of $F$, which acts on vectors coordinatewise. Fix an $`\mathbb{F}_2`$-basis $`\epsilon_0,\ldots,\epsilon_{\beta-1}`$ of $B$, with trace-dual basis $`\epsilon_a^{*}`$. The bits of a cell $`W_{\mathsf{c}}\in B`$ are

```math
\mathsf{w}_{\mathsf{c},a}=\sum_{m<\beta}\mathrm{Fr}^m(\epsilon_a^{*}W_{\mathsf{c}}).
```

So every table defines a bit vector $\mathsf{w}$, and nobody has to check that its entries are bits.

The circuit is given by three $`\mathbb{F}_2`$-matrices $M_1,M_2,M_3$, for $2^{\nu}$ constraints, and a statement gives offsets $o_1,o_2,o_3$. Put $u_i=M_i\mathsf{w}+o_i$. The table is a witness if $`u_{1,y}u_{2,y}=u_{3,y}`$ for all $`y\in\{0,1\}^{\nu}`$. As usual, let $\mathrm{eq}(Y,y)=\prod_i(y_iY_i+(1-y_i)(1-Y_i))$, and let $\tilde{u}(Y)=\sum_y\mathrm{eq}(Y,y)u_y$ be the multilinear extension of a vector $u$. The constraints then say that $`\Psi=\tilde{u}_1\tilde{u}_2-\tilde{u}_3`$ vanishes on $`\{0,1\}^{\nu}`$.

For the last step, write $\beta=\beta_1\cdots\beta_T$ and $d_i=\beta_1\cdots\beta_i$, with $d_0=1$. After its round $i$, the claim involves only the powers $\mathrm{Fr}^mW$ with $m$ in $`I_i=\{0\le m<\beta:d_i\mid m\}`$.

1. *Weigh the constraints.* The challenge is $\tau\in F^{\nu}$. Set $v_0=0$.
2. *Sumcheck.* For $i=1,\ldots,\nu$, let $`\Psi_i(Y)=\sum_y\mathrm{eq}(\tau_{>i},y)\Psi(\xi_1,\ldots,\xi_{i-1},Y,y)`$, which has degree at most 2. The prover sends its coefficients $a_1$ and $a_2$, and the challenge is $\xi_i$. Set $`a_0=v_{i-1}-\tau_i(a_1+a_2)`$ and $v_i=a_0+a_1\xi_i+a_2\xi_i^2$.
3. *A claim about bits.* The prover sends $`y_1=\tilde{u}_1(\xi)`$ and $`y_2=\tilde{u}_2(\xi)`$. Set $`y_3=y_1y_2-v_{\nu}`$. The challenge is $\gamma$. The claim is now $\langle\varphi,\mathsf{w}\rangle=v'$, with $\varphi=\sum_i\gamma^{i-1}M_i^{\top}\mathrm{eq}(\xi,\cdot)$ and $`v'=\sum_i\gamma^{i-1}(y_i-\tilde{o}_i(\xi))`$.
4. *Tensor weights (optional).* Run product rounds over all bit indices, with $`\mathcal{M}=\mathcal{M}_0=F`$. They end with a tensor $\varrho'$ of Lagrange values. Replace $\varphi$ by $`\varphi^{*}\varrho'`$, where $`\varphi^{*}=\langle\varphi,\varrho'\rangle`$, and replace $v'$ by the final value.
5. *From bits to cells.* Set $`\psi_{0,\mathsf{c}}^{(m)}=\sum_a\varphi_{\mathsf{c},a}\mathrm{Fr}^m(\epsilon_a^{*})`$ and $`v'_0=v'`$. Run the round below for $i=1,\ldots,T$, and output the claim $`(\psi_T^{(0)},v'_T)`$.

Round $i$ of step 5 splits the claim into $\beta_i$ parts, and takes roots so that all the parts involve the same powers of $W$. With $`d=d_{i-1}`$ and $`0\le j<\beta_i`$, they are

```math
\Xi_{i,j}=\sum_{m\in I_i}\langle\mathrm{Fr}^{-jd}\psi_{i-1}^{(m+jd)},\mathrm{Fr}^mW\rangle.
```

The prover sends $`y_{i,j}=\Xi_{i,j}`$ for $j\ge 1$, and the verifier infers $`y_{i,0}=v'_{i-1}-\sum_{j\ge 1}\mathrm{Fr}^{jd}y_{i,j}`$. The challenge is $\gamma_i$, and the new weights, for $m\in I_i$, and the new value are

```math
\psi_i^{(m)}=\sum_j\gamma_i^j\mathrm{Fr}^{-jd}\psi_{i-1}^{(m+jd)},\qquad v'_i=\sum_j\gamma_i^jy_{i,j}.
```

**Lemma 8 (the reduction for binary R1CS).** This reduction is complete and sound for fixed tables. A challenge of step 1, 2, 3, 4 or 5 has error $\nu$, 2, 2, $2(R-1)$ or $\beta_i-1$ respectively, each divided by $|F|$.

With step 4, if $`\varrho'_{\mathsf{c},a}=\varrho''_{\mathsf{c}}\varrho'''_a`$, the output weight is $`\sum_{m<\beta}\delta_m\mathrm{Fr}^{-m}\varrho''`$ for some scalars $\delta_m$, and the matrices enter only through $`\varphi^{*}`$.

*Proof.* Let $`\Sigma_i=\sum_y\mathrm{eq}(\tau_{>i},y)\Psi(\xi_1,\ldots,\xi_i,y)`$ and $`\Xi_i=\sum_{m\in I_i}\langle\psi_i^{(m)},\mathrm{Fr}^mW\rangle`$. The reduction passes through the claims $\Sigma_i=v_i$, then $\langle\varphi,\mathsf{w}\rangle=v'$, and then $`\Xi_i=v'_i`$.

For every table, $`\Sigma_{i-1}=(1-\tau_i)\Psi_i(0)+\tau_i\Psi_i(1)`$, $\Sigma_i=\Psi_i(\xi_i)$ and $`\Sigma_{\nu}=\Psi(\xi)`$. A quadratic has $(1-\tau_i)a(0)+\tau_ia(1)=a_0+\tau_i(a_1+a_2)$, which is how step 2 infers $a_0$. The formula for the bits gives $\Xi_0=\langle\varphi,\mathsf{w}\rangle$. Each element of $`I_{i-1}`$ is uniquely $m+jd$ with $m\in I_i$, so $`\Xi_{i-1}=\sum_j\mathrm{Fr}^{jd}\Xi_{i,j}`$. Finally, $`\Xi_i=\sum_j\gamma_i^j\Xi_{i,j}`$ and $`I_T=\{0\}`$. So honest messages keep a true claim true, and a witness starts from the true claim $\Sigma_0=0$.

For a table that is not a witness, let each bad set consist of the challenges that make the new claim true while the old one is false. $\Sigma_0$ is a multilinear polynomial in $\tau$ with value $\Psi(y)$ at each $`y\in\{0,1\}^{\nu}`$, so it is nonzero and vanishes with probability at most $\nu/|F|$. In step 2, a false claim makes the verifier's quadratic differ from $\Psi_i$. In step 3 it makes some $`y_i\ne\tilde{u}_i(\xi)`$, so the two sides of the new claim differ by a nonzero polynomial of degree at most 2 in $\gamma$. Step 4 is Lemma 5, whose last state reads $`\varphi^{*}\langle\varrho',\mathsf{w}\rangle=v'`$. In step 5 some $`y_{i,j}\ne\Xi_{i,j}`$, and the two sides differ by a nonzero polynomial of degree below $\beta_i$ in $\gamma_i$.

For the form of the weight, induction gives $`\psi_i^{(m)}=\sum_{m'<d_i}\delta_{i,m'}\mathrm{Fr}^{-m'}\psi_0^{(m+m')}`$, with $`\delta_{0,0}=1`$ and $`\delta_{i,m'+jd}=\gamma_i^j\mathrm{Fr}^{-jd}\delta_{i-1,m'}`$. Also $`\mathrm{Fr}^{-m}\psi_{0,\mathsf{c}}^{(m)}=\mathrm{Fr}^{-m}(\varrho''_{\mathsf{c}})\sum_a\epsilon_a^{*}\mathrm{Fr}^{-m}(\varphi^{*}\varrho'''_a)`$. So $\delta_m$ is $`\delta_{T,m}`$ times the last sum. ∎

Step 4 is for a verifier that cannot afford to fold a whole table of weights. Choose its digits to align with the bits of a cell, with the rows, with the gadget's pieces $`j<\mu`$ and with the remaining column index. By the lemma, the matrices are then needed for one value only, and the weight is a sum of $\beta$ tensors, each of which folds digit by digit during the opening.

Theorem 3 and Lemma 8 together give an oracle proof of knowledge for NP, in which the prover commits to the output of every AND gate. It does not hide. The messages of this section are not padded, so Theorem 4 does not extend to it.

## F. The non-interactive argument

We remove interaction in the usual way, with a Merkle tree and Fiat–Shamir. We want every hash query to be a single compression, so both leaves and transcript are hashed as chains, a block at a time. Here is the format, and a direct proof for it.

### The format

Let $\mathsf{H}$ return a $\sigma$-bit *label*, and any fixed number of further bits. Its inputs are injectively encoded tuples. Certain $\sigma$-bit fields, the *pointers*, are meant to hold the labels of other queries. There are five kinds of query.

- $(\mathsf{leaf},j,y,\text{block})$ absorbs the $j$-th block of a leaf. If $j>1$, the pointer $y$ is the previous label. The last label is the leaf's digest.
- $(\mathsf{node},d,y_1,y_2,\ldots)$ is a tree node at depth $d$, with one pointer per child. The tree has a fixed shape, with $n$ leaves, at most $a\ge 2$ children per node and one subtree per stratum. Its root has the label $\mathrm{rt}$.
- $(\mathsf{init},\mathsf{id},\mathsf{st})$ starts the transcript, and has the label $`\mathrm{cv}_0`$. Here $\mathsf{id}$ names the parameters and the circuit.
- $`(\mathsf{chain},i,\mathrm{cv}_{i-1},m_i,\text{nonce})`$ absorbs the message of round $i$. It has the pointer $`\mathrm{cv}_{i-1}`$ and the label $`\mathrm{cv}_i`$. The first message, $m_1=\mathrm{rt}$, is also a pointer.
- $`(\mathsf{exp},\mathrm{cv}_i,j)`$, with the pointer $`\mathrm{cv}_i`$, supplies more bits for a long challenge such as the seed.

A long clear message is cut into blocks, and each block but the last becomes a round with an empty challenge and an empty bad set. Definition 1 still holds, with $\mathcal{E}$ reading all the blocks of $g$. A long statement is absorbed as a leaf is. Its digest is then a pointer of the $\mathsf{init}$ query, and the proof below reads the statement off by the same descent as a leaf.

The *string* of round $i$ is the whole answer to its chain query, label included, followed by the answers to its $\mathsf{exp}$ queries. A fixed map decodes the string to a challenge, or fails, in which case the prover tries another nonce. On a uniform string the map succeeds with probability at most $2^{-\lambda_i}$, and the challenge is then uniform. So round $i$ has $\lambda_i$ bits of grinding, and the seed round has $\lambda_1=0$. Required zero bits, range checks on query positions, and the conditions $b\ne 0$ and $\zeta\in F^{\circ}$ are all part of this map.

The proof consists of the root, the messages, the nonces, and $t$ leaves with their paths. The verifier recomputes everything, and rejects on any failure.

### Classical attackers

**Theorem 5 (the non-interactive argument).** Let the one-tree protocol, masked or not, satisfy Definition 1 with errors $\varepsilon_i$, for a relation that does not involve $\mathsf{H}$. If a classical adversary and the verifier make at most $q$ queries together, the knowledge error of Definition 2 is at most

```math
q\max_i2^{-\lambda_i}\varepsilon_i+\frac{(a+1)q^2}{2^{\sigma+1}}.
```

The idea is that, barring a coincidence among labels, a chain query's pointers fix the whole transcript so far before its answer is drawn. Each query is then one try at one bad set.

*Proof.* Order the distinct queries in time. A *clash* is a fresh non-$`\mathsf{exp}`$ query whose label equals a pointer of an earlier query, or the label of an earlier non-$`\mathsf{exp}`$ query. The $i$-th query has at most $(a+1)(i-1)$ such targets, which gives the second term.

*Drawing a string at once.* Sample $\mathsf{H}$ lazily. At a fresh chain query, draw its answer, with label $y$, and an independent uniform list of $\mathsf{exp}$ answers. Together they form the *drawn string*, which is uniform given the past. If the query is a clash, discard the list. Otherwise assign it to the inputs $(\mathsf{exp},y,\cdot)$. None of these was defined before, since that would need an earlier pointer or label $y$. So $\mathsf{H}$ stays uniform, and the drawn string is the round's string.

*Reading off a prefix.* Before the first clash, the labels of non-$`\mathsf{exp}`$ queries are distinct. For a list $\mathcal{L}$ of queries, define the oracle $U(\mathrm{rt},\mathcal{L})$ by descending from the root. Replace each label by the pointers and block of the query that has this label and the expected type, depth, arity or index. Set a leaf to zero if its descent fails or does not parse.

Call a fresh chain query of round $i$ *rooted* if its message has the format of that round, and its field $`\mathrm{cv}_{i-1}`$ is the label of an earlier rooted query of round $i-1$ or, for $i=1$, of an earlier $\mathsf{init}$ query with the verifier's $\mathsf{id}$. A rooted query defines a prefix. This consists of the statement, the messages so far, the ancestors' strings and the oracle $`U(\mathrm{rt},\mathcal{L}_1)`$, where $`\mathcal{L}_1`$ is the list of queries at the time of the ancestor in round 1.

A rooted query is *lucky* if no earlier query is a clash, all its ancestors' strings decode, and its drawn string decodes into $`\mathcal{B}_i`$. The prefix is fixed before the draw, so this has probability at most $2^{-\lambda_i}\varepsilon_i$, which gives the first term.

*Extracting.* Suppose that $\mathsf{V}$ accepts, with no clash and no lucky query. If the label of a non-$`\mathsf{exp}`$ query is a pointer of a different query, the former was then asked first. Along the chain, this makes each of the verifier's chain queries rooted, with the verifier's earlier ones as its ancestors. Along each path, it puts all leaf and node queries in $`\mathcal{L}_1`$, so the opened leaves are those of $`U(\mathrm{rt},\mathcal{L}_1)`$. Hence the verifier of the oracle proof accepts this transcript, and no challenge is in its bad set. The extractor computes the oracle, the seed and $g$ from the list, and runs $\mathcal{E}$. ∎

We size proofs for two [profiles](../../conventions.md#security-bounds), each of which asks that every round have error at most $2^{-\lambda}$ after grinding. P1 has $\lambda=128$ and $\sigma=256$, and P2 has $\lambda=256$ and $\sigma=384$. With three children per node, the second term of the bound reaches 1 at $q=2^{127.5}$ in P1 and at $2^{191.5}$ in P2.

To fit a query into one BLAKE3 compression, we put tags and nonces in the counter field and any third child in the key field, and we read all 512 bits of output. We assume that the compression function, [used in this way](../systems/hash-modes.md), behaves as a random function. This layout is for P1. With the 48-byte labels of P2, a pointer and a 64-byte block, or three children, exceed the 96 bytes of key and block, and Section H takes BLAKE2b there.

When the statement itself computes the hash that stands for $\mathsf{H}$, as the BLAKE3 statements of Section G do, Theorem 5 applies only through [the random-oracle heuristic](../../conventions.md#from-proofs-to-witnesses).

### Quantum attackers

[Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) prove a Merkle and Fiat–Shamir compiler secure against quantum queries. Their result applies to our oracle proof, compiled in their way, with messages kept whole. It does not cover the chained format above, or trees with more than two children per node, and for those the quantum case is open.

Their compiler has no grinding, so we move it into the oracle proof. Let the prover append its nonce to the message $m_i$, let the challenge be the whole string, and let the verifier reject unless it decodes. With one nonce the honest prover would pass round $i$ only with probability $2^{-\lambda_i}$, so we take only knowledge soundness from their theorems. In the compiled argument the honest prover tries about $2^{\lambda_i}$ nonces, as before, and the argument is complete. Read $`\mathcal{B}_i`$ as the set of strings that decode into it. Definition 1 then holds with errors $2^{-\lambda_i}\varepsilon_i$.

They need *relaxed* round-by-round knowledge, which assigns a state, 0 or 1, to a transcript together with a candidate witness $W$. While the transcript has at most one challenge, let the state be 1 if $W$ is a witness or $`\chi_1\in\mathcal{B}_1`$. Later let it be 1 if $\mathcal{E}$ outputs a witness or some $`\chi_i\in\mathcal{B}_i`$, and at the end let it be the verifier's decision. Their extractor for round 2 returns the output of $\mathcal{E}$, and for any other round it returns $W$. A change of state from 0, at the witness that the extractor returns, to 1 then forces $`\chi_i\in\mathcal{B}_i`$, as their definition requires.

With $\varepsilon=\max_i2^{-\lambda_i}\varepsilon_i$, inserting their Theorems 6.10 and 8.3 into Theorem 11.3 bounds the knowledge error by $320q^2\varepsilon+6080q^3/2^{\sigma}$, up to lower-order terms. That composition is a hypothesis, as it is for [our Ligero-style argument](ligero-polynomial-challenges.md) and [the deep pin](deep-pin.md#quantum-attackers). The bound reaches 1 at about $2^{60}$ quantum queries in P1 and $2^{123}$ in P2. It counts each whole challenge, the seed included, as the answer to one query. Drawing challenges block by block from a hash with short answers doubles $q$ and costs one bit, if queries are [counted as for the deep pin](deep-pin.md#using-a-single-hash).

## G. Parameters and costs

### The commitment

Here are eight parameter sets for the masked protocol. The first is the running example. Their tables have about the size that Section H needs, for a circuit that verifies one or two *input* proofs and perhaps runs an application as well. The encoded table, meaning all $n$ leaves, is capped at 256 MiB unless another cap is shown.

Each set takes $`A^{*}=k+3r`$ and 20 bits of grinding before the queries. We [check in exact integers](../../code/short-proofs/seeded-polynomial-pin/params.py) that $\varepsilon_1\le 2^{-\lambda}$ and $2^{-20}(\Theta/n)^t\le 2^{-\lambda}$.

| Set | Sized for | $\lambda$ | Bits of $B,K,F$ | $k$ | $\mu$ | $w$ | $t$ | $n$ | $\rho$ | $\Theta$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | One input | 128 | 32, 64, 128 | 414 | 18 | 203 | 13 | 230,685 | 106 | 728 |
| 2 | One input, 64 MiB | 128 | 16, 64, 128 | 486 | 18 | 364 | 17 | 61,965 | 92 | 758 |
| 3 | One input, 1 GiB | 128 | 32, 64, 128 | 342 | 18 | 232 | 11 | 605,748 | 111 | 671 |
| 4 | Two inputs | 128 | 32, 64, 128 | 945 | 27 | 236 | 15 | 226,590 | 200 | 1,541 |
| 5 | Two inputs, application | 128 | 32, 64, 128 | 1,188 | 27 | 283 | 16 | 203,008 | 234 | 1,886 |
| 6 | Two inputs, application | 153 | 20, 80, 160 | 1,647 | 27 | 469 | 21 | 185,955 | 221 | 2,306 |
| 7 | One input | 256 | 32, 64, 256 | 1,175 | 25 | 184 | 33 | 271,854 | 247 | 1,912 |
| 8 | Two inputs | 256 | 32, 64, 256 | 1,944 | 27 | 295 | 41 | 156,907 | 321 | 2,903 |

The next table shows what a query is worth, and what we pay for it in bytes. Its last two columns come from [the same check](../../code/short-proofs/seeded-polynomial-pin/uniform.py) for the uniform multipliers of Corollary 2, also at $`A^{*}=k+3r`$, with their own $\rho$ and $n$.

| Set | Bits per query | Johnson figure | $g$ | $g_2$ | $h$ | Seed | Gap | Uniform multipliers | Their gap |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 8.31 | 4.56 | 4,152 | 1,940 | 368 | 1,696 | 0.81 | 148,544 | 0.70 |
| 2 | 6.35 | 3.50 | 4,616 | 1,258 | 432 | 1,472 | 0.64 | 231,040 | 0.55 |
| 3 | 9.82 | 5.40 | 3,616 | 1,652 | 304 | 1,776 | 0.97 | 174,720 | 0.84 |
| 4 | 7.20 | 3.95 | 9,152 | 4,208 | 560 | 3,200 | 0.71 | 325,984 | 0.61 |
| 5 | 6.75 | 3.71 | 11,368 | 5,180 | 704 | 3,744 | 0.67 | 453,960 | 0.57 |
| 6 | 6.33 | 3.41 | 18,670 | 4,655 | 1,220 | 4,420 | 0.49 | 926,350 | 0.43 |
| 7 | 7.15 | 3.93 | 11,368 | 5,496 | 1,504 | 3,952 | 0.70 | 332,800 | 0.61 |
| 8 | 5.76 | 3.17 | 18,112 | 8,636 | 2,304 | 5,136 | 0.58 | 671,760 | 0.50 |

In every set a query is worth over 1.8 times the Johnson figure, and comes within one bit of the Singleton figure. The seed costs 0.06 to 0.14 bit per query, and shortens the challenge by about two orders of magnitude. The gadget takes nothing from a query, since $`k_2+r<A^{*}`$ throughout.

A larger field $K$ narrows the gap and lengthens $g$. Keep the running example at 13 queries, and choose $\rho$ and $n$ afresh. Fields of 96, 128 and 256 bits then bring the gap from 0.81 down to 0.50, 0.36 and 0.28, while $g$ grows from 4.2 kB to 5.7, 7.2 and 13.8 kB. At 256 bits it is the gadget that sets $\Theta$.

Range checks supply part of the grinding. A stratum of the running example has 17,745 points, so we read a position from 15 bits and reject it if it is out of range. Over 13 queries this gives 11.5 bits, and nine zero bits complete the 20 within one hash call. The other sets get 2 to 19 bits in this way, except set 7, where it would cost 33. There we read 15 bits in place of 14, reject from three times the stratum's size upward, and reduce modulo that size, which gives 13.4.

The algebraic rounds need a little grinding too, since $F$ has only 128 bits in the running example: 8 bits at $\zeta$, and 2 in a product round of radix 3.

Polynomial multipliers also cost arithmetic. By Horner's rule in each $\alpha_j$, computing $g$ takes $\rho w'k$ products in $K$, or 9 million in the running example. Checking it takes $t\rho w'$ products, which is 0.29 million there and up to 4.1 million in the other sets. That is little work outside a circuit, but too much to do gate by gate inside one.

### The non-recursive argument

What does the fully proved argument cost? We compute its sizes and calls from the formats above. Take the unmasked variant and the reduction of Section E without step 4, for $2^{\nu}$ constraints on $2^{\nu}$ witness bits. Use radix 2 and binary trees, with $n=t2^h$, so that $h$ here is the height of a stratum's subtree. The size of a proof in bits is

```math
(k+r)\log_2Q+k_2\beta+tw\beta+(th+1)\sigma+c\beta\Big(H+2\nu+2+2\lceil\log_2w\rceil+2\log_2\mu+\sum_i(\beta_i-1)\Big)+\text{nonces}.
```

The first four terms are $g$, $g_2$, the leaves, and the paths with the root. The fifth counts the messages over $F$.

A prover can buy a shorter proof with a lower rate or more grinding, so we compare sizes at a fixed *budget* of hash calls, as we do for [the Ligero-style argument](ligero-polynomial-challenges.md). Half of the budget pays for the encoding and the tree, and half for grinding. We reserve 4.61 times the mean grinding, so that a search for a nonce ends within its share 99% of the time. That page's prover takes 4 to 22 s on one core at a budget of $2^{32}$, and at its prices the tree and the mean grinding take under half a second at $2^{26}$. Our encoded tables take 0.3 to 0.4 GB at $2^{26}$, and 4 to 33 GB at $2^{32}$.

We [search a grid](../../code/short-proofs/seeded-polynomial-pin/params.py) for the fewest bytes in P1, with every round's error at most $2^{-128.5}$. The search picks fields $F$ of 112 to 140 bits, with up to 25 bits of grinding in an algebraic round, and tests $\zeta$ by Lemma 7(a). Its fields $K$ have 36 to 90 bits, the gap is 0.76 to 1.81 bits, and a query is worth 1.63 to 1.87 times the Johnson figure, or 1.70 in the proof of 48 kB. Each of the verifier's calls absorbs or expands 64 bytes.

The table sets the result beside two rivals, for a statement made of BLAKE3 calls. Each call takes 10,928 witness bits, namely its AND outputs and a 64-byte input. Since our argument does not hide, the first rival is simply to send those inputs and let the verifier rehash them. The second is a proof that folds over several rounds at the Johnson radius, whose size we [estimate](ligero-polynomial-challenges.md) under the same budgets. A dash marks a size that the estimate does not cover.

| $\nu$ | 17 | 20 | 22 | 23 | 24 | 25 | 26 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Calls in the statement | 11 | 95 | 383 | 767 | 1,535 | 3,070 | 6,141 |
| Their inputs (kB) | 0.7 | 6.1 | 25 | 49 | 98 | 196 | 393 |
| Budget $2^{26}$: our verifier's calls | 254 | 413 | 639 | 781 | 1,040 | 1,448 | 2,032 |
| Budget $2^{26}$: our proof (kB) | 8.8 | 15.8 | 26.4 | 35.3 | 48.3 | 69.1 | 102 |
| Budget $2^{26}$: folding (kB) | – | 24.3 | 36.7 | – | 50.6 | 61.9 | 72.7 |
| Budget $2^{32}$: our verifier's calls | 230 | 347 | 545 | 663 | 955 | 1,186 | 1,581 |
| Budget $2^{32}$: our proof (kB) | 8.2 | 13.7 | 22.6 | 30.2 | 40.7 | 55.0 | 77.9 |
| Budget $2^{32}$: folding (kB) | 12.6 | 20.5 | 28.9 | – | 37.6 | 44.1 | 48.9 |

Small statements are better sent whole. Our proof is longer than the inputs below about $\nu=22$. Its verifier starts to save calls at about $\nu=23.0$ on the smaller budget and 22.7 on the larger, by interpolation. Large statements are better folded, since we send $g$ and the opened leaves in full. Folding is shorter from about $\nu=24.3$ on the smaller budget and 23.5 on the larger. So for hash statements in P1, the argument is both shorter than folding and cheaper in calls than rehashing only for $\nu$ from about 23 to 24.

That range is for a statement that fits its one $\mathsf{init}$ call, and for calls that each take 64 fresh bytes, as in a chain over one long message. A longer statement costs one more call for each 64 bytes. If it lists every 32-byte output, our verifier makes 1,808 or 1,723 calls at $\nu=24$, against 1,535 for rehashing. It then saves calls only from about $\nu=24.9$ or 24.5, where folding is already shorter, so the range is empty on both budgets. On Merkle paths only 32 bytes of a call are fresh, so our proof stays longer than the inputs up to about $\nu=23.9$ on the smaller budget and 23.5 on the larger.

The saving is in calls, not in time or gates, since the verifier still does arithmetic linear in the matrices. At $\nu=24$, the check of $g$ alone takes 5.3 million products in $K$ by Horner's rule, each of many gates, while the whole statement has 16 million AND gates. The verifier of the Ligero-style argument, which computes weights of the same kind, takes 0.2 s at that size.

The Ligero-style argument has uniform multipliers, and shortens its clear polynomials by the opened values. Our proofs are up to 13% longer, but their challenges are far cheaper to derive. At $\nu=24$ on the smaller budget, that argument would spend 17,000 calls of 64 bytes on its multipliers, against 109 for our seed.

In P2, with round errors of $2^{-256.5}$ and the larger budget, our proofs take 29.8, 44.0 and 95.8 kB at $\nu=20$, 22 and 25.

## H. A sketch of a recursive verifier, and a prototype

Few queries and short challenges matter most when the verifier runs inside a circuit. For that we need a different claim reduction $\Pi$, one that commits to less and pads its messages. This section is a sketch of such a design, and its soundness and hiding are open.

### The design

The circuit runs the verifier on one or two input proofs, and with two it *merges* them into one proof. Four techniques shape it.

- *Layers.* The prover does not commit to the whole trace of a hash call, but only to its input and some intermediate values, the *advice*. The rest follows from these through four or eight layers of AND gates, which sumchecks verify for all calls in parallel. With four layers a BLAKE3 call takes 3,600 committed bits, against 10,928 in Section G.
- *A sumcheck for the pin.* Field arithmetic uses gates that take inner products of linear forms in the bits. The $t\rho w'$ products that check $g$ are too many for these gates. They become one more sumcheck, over $`\sum y_j\alpha_j^{\,i-1}x_s^{\,j}U_i(x_s)`$, which reads committed tables of powers and shares its rounds with the layers.
- *A deferred claim.* The circuit does not evaluate its matrices. It passes their values on as a claim about a public polynomial, which the last verifier evaluates outside the circuit.
- *Pads.* Every message is padded by a committed cell. A layer ends in a product of two padded values, so there the prover commits to a *triple* $(\pi_1,\pi_2,\pi_1\pi_2)$ of two pads and their product.

These parts are easy to put together wrongly. The sketch follows five rules, and whether they suffice is open.

- The circuit enforces $\zeta\in F^{\circ}$ (Remark 4) and $b\ne 0$. Points at which a sumcheck splits off a factor of $\mathrm{eq}$ avoid 0 and 1. The digits and ranges of the query positions are bound to the challenge bits.
- Gates are weighted by distinct nonconstant monomials in a challenge, and claims are batched with $\alpha,\alpha^2,\ldots$, never with the coefficient 1. Otherwise a wrong triple can absorb an error.
- The sums for the layers, the opening and the arithmetic get distinct powers of a challenge that is drawn no earlier than the gate weights. This is because a wrong triple in a tree of products shifts the claim by a polynomial of the prover's choice.
- In a round that takes a plain sum over an even number of nodes, a term that does not depend on the round's variable would cancel itself in characteristic 2. So in such rounds, and only there, it is multiplied by the selector of node 0.
- The final weights depend on padded messages. So Good becomes an event of the whole view, and includes further rank conditions.

### A cost model

A recursive proof must be large enough to hold its own verifier, and a larger proof has a costlier verifier. We estimate where the two balance by iterating [a cost model](../../code/short-proofs/seeded-polynomial-pin/recursion_model.py) to a fixed point. The model includes masks and salts, uses the weaker form of $\varepsilon_1$, and caps the encoded table at 256 MiB. It may undercount, although under the same cap the prototype below needs 523 and 737 calls per input, where the model gives 556 and 772.

The table counts BLAKE3 calls, with 256-bit digests. Trees have three children per node, except in the last column, where binary trees cost 9 to 25% more.

| Inputs | Application calls | Bits per round | Calls in all | Proof (kB) | Calls per input | Calls per input, binary trees |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | 128 | 556 | 33 | 556 | 661 |
| 2 | 0 | 128 | 1,544 | 45 | 772 | 919 |
| 2 | 1,000 | 128 | 2,942 | 58 | 971 | 1,092 |
| 2 | 4,000 | 128 | 6,652 | 80 | 1,326 | 1,440 |
| 1 | 0 | 153 | 724 | 41 | 724 | 906 |
| 2 | 0 | 153 | 2,054 | 59 | 1,027 | 1,255 |
| 2 | 1,000 | 153 | 3,562 | 73 | 1,281 | 1,426 |

Of the 556 calls in the first configuration, the queries take 305: 182 for leaves and 123 for paths. The seed takes 28, $g$ takes 66, $g_2$ and $h$ take 37, and the rest of the transcript takes 120. A configuration with one input cannot merge, and the model gives it no base case.

The configurations with 153 bits per round keep 128 after a union bound over $2^{25}$ recursive steps, with one extraction per step. They take $F$ with 160 bits, since $\mathrm{GF}(2^{128})$ has no room for that margin. The margin covers round errors only. The same union bound also multiplies the collision term by the number of steps, as Section F of [the BLAKE3 wallet proof](blake3-leaf-proof.md) discusses.

A wider hash needs fewer calls but more gates. With SHAKE128, a merge at 128 bits per round takes 413 calls per input in place of 772, but each has 38,400 AND gates against BLAKE3's 10,416, or 46,400 in the model, which runs five rounds backward. In P2 we model BLAKE2b, with 36,288 gates per call and four children per node. A merge then takes 143 kB and 2,230 calls in all, with five times as many gates as in P1.

How much of the saving is the pin's? We can change one thing at a time in the first two configurations.

| Calls per input | One input | Two inputs |
| --- | --- | --- |
| Seeded pin, with layers | 556 | 772 |
| One-tree test at the Johnson radius, with layers | 802 to 928 | 1,190 to 1,433 |
| Seeded pin, with the whole trace committed | 903 | 1,581 |

The Johnson test has agreement $1.05\sqrt{kn}$, and its ranges are for a clear polynomial with 16 or 24 bytes per coefficient. Given layers, the pin saves 31 to 46% of the calls. Given the pin, layers save 38 to 51%.

### The prototype

[Our prototype](../../code/short-proofs/seeded-polynomial-pin/) is untuned Rust, sized for P1, with BLAKE3 and three children per node. Its seed and query rounds have error at most $2^{-128}$, by the weaker form of $\varepsilon_1$. Each of the other rounds grinds according to its degree.

Each configuration is a proof system of its own, which rejects the proofs of the others. It has two circuits: a base circuit, and a verifier of one or two of its own proofs. With one input it can only *re-prove*, that is, make a fresh proof of the same statement. With two inputs, a private bit selects the output statement, which is either the hash of both input statements or the first of them. So one circuit can merge, and it can also re-prove, at the cost of a merge, by taking the same proof twice. A base proof shows its type, so it must be re-proved once to look like the others.

| Inputs | Application calls | Encoded (MiB) | Calls per input | Calls in all | Proof (kB) | Proving (core-seconds) |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | 59 | 564 | 564 | 34.4 | 0.36 |
| 1 | 0 | 173 | 523 | 523 | 31.7 | 0.47 |
| 1 | 830 | 105 | 774 | 1,604 | 47.0 | 0.57 |
| 2 | 0 | 234 | 737 | 1,475 | 44.3 | 1.32 |
| 2 | 0 | 711 | 676 | 1,353 | 40.1 | 1.79 |
| 2 | 300 | 249 | 795 | 1,891 | 47.4 | 1.48 |

We [count](../../code/short-proofs/seeded-polynomial-pin/prover/count.out) the sizes from the circuits. The [times](../../code/short-proofs/seeded-polynomial-pin/prover/time.out) are medians of seven steps on one Xeon Platinum 8488C core. The private bit adds two products but no hash call.

The 1,475-call configuration has $k=814$ and gets 7.19 bits per query, 1.76 times the Johnson figure. Its proofs take 6 ms to verify. The padded-message variant in Appendix G of our [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) merges with 3,763 calls and 109 kB. So this configuration has about 40% of the calls and of the bytes, thanks to the layers as well as the pin, and on the same core it takes 3.6 times as long to prove. In both timings, the prover expands its own randomness from a short secret.

Computing $g$ is a small part of that proving time, between 3 and 18 ms depending on the configuration. Of this merge, 77% goes to the witness and the deferred claim. The prover carries that claim forward by evaluating the matrices of all circuits in the system along a curve of degree 4. With the public polynomial at degree 171, this means evaluating at $4\cdot 171+1=685$ points. The circuits have their hash layers in common, but not their wiring. A system with tens of circuits would have more to evaluate than this one, which has two.

The prototype is not exactly the protocol of Sections C to F, and it departs from the rules above. It folds with monomials in place of Lagrange polynomials, uses the weight $l+b\omega'$, and keeps one running claim without triples in the opening sum. It does not pad the messages that pass from bits to cells (step 5 of Section E), but hides them with a block of random bits in the witness. Its gate weights are products of at most seven Frobenius powers $`t_1^{4^i}`$ and eight $`t_2^{4^i}`$ of two challenges, each to degree at most 2. Their total degree is at most $2(4^7-1)/3+2(4^8-1)/3=54{,}612$, against 16 bits of grinding. Its leaves are encoded under a key that the prover chooses, as in the unlinkable re-proofs, and the key is absorbed with the root before the seed. Its randomness is seeded, it does not restart after an abort, and it has no margin for depth and no real application.

In our tests the 1,475-call system rejects flipped bits, wrong statements, simple cheating provers and proofs built on tampered inputs. For hiding we have one exact rank computation, on another one-input configuration at one sequence of challenges, and it finds no leak. It catches eight of twelve deliberate weakenings. The other four, one of them an extra opening, pass because the random block has more bits than its own messages use up, and the surplus covers what they expose. The test says nothing about the two-input circuit or its private bit.

### Security through recursion

A recursive circuit computes the hash that makes its own challenges, so Theorem 5 does not apply, and security [is heuristic](../../07-recursion.md). Layers ask more of that heuristic than a fully committed trace does. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in a layered argument whose circuit computes its challenge hash on uncommitted wires. Our uncommitted stretches are short, of degree 16 with four layers and 256 with eight, but whether that rules out such attacks is open. Committing to the whole trace avoids uncommitted wires, at the price that we modeled above.

There is a second difficulty. A step that keeps its statement and hides its depth allows a cycle of proofs, each the witness for the next, so that extraction may never reach a base proof. Appendix D of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) treats such cycles and excludes them with a public clock, which our prototype does not have. Soundness at depth, zero knowledge and simulation-extractability are all open for this design.

## I. Related work, Lean and code

### Related work

Polynomial multipliers are the test of [Frigo and shelat](https://eprint.iacr.org/2026/2481)'s Polygero, and [our page on the general test](reed-solomon-polynomial-multipliers.md#prior-work) compares the analyses. Several steps of the pin have scalar ancestors. Lemma 2 is the analogue for fractions of Ligero's Lemma 4.3. At $\rho=1$, Lemma 4 and the ratio of binomials in Theorem 1 are Lemma 4.1 and Theorem 4.2 of [Jo](https://eprint.iacr.org/2026/1432), and [Chojecki](https://eprint.iacr.org/2026/1463) states them too. [Feneuil and Rivain](https://eprint.iacr.org/2025/061) shorten challenges for the same reason as we do. Their Section 4.4 treats one sequence of powers per repetition, with error $(w/Q)^{\rho}$ in our notation, and a mixed variant for the degree test. [Diamond and Posen](https://eprint.iacr.org/2023/630) and [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) study proximity tests whose scalars come from short seeds.

There are other ways past the Johnson radius. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) keep scalar challenges and plain Reed–Solomon codes, in large characteristic. Their bounds also cover the harder case in which the answer is only committed, while the pin needs $g$ in the clear. Their first-order bound needs characteristic at least $k$, and at the rate of our running example their equation (31) raises a query from 4.56 bits to at most 4.93, against 8.31 for the pin. For long enough codes, their Theorem 1.2 approaches the Singleton figure, at the price of a much larger error term. [Goyal and Guruswami](https://eprint.iacr.org/2025/2054) prove optimal proximity gaps for folded, multiplicity and random Reed–Solomon codes, and [Li et al.](https://eprint.iacr.org/2026/2133) build folding proofs for the first two.

[Diamond and Gruen](https://eprint.iacr.org/2025/2010) and [Crites and Stewart](https://eprint.iacr.org/2025/2046) disprove conjectures that would put Reed–Solomon tests near the Singleton figure, so Theorem 1 may look suspect. Their counterexamples concern scalar challenges and closeness to codewords, while Theorem 1 pays the factor $\binom{n}{A}$ and concludes only fractions. Nor is a random word likely to reach our threshold. For a uniform $U_0$, the mean number of $g$ that pass at $a$ points or more is at most $\binom{n}{a}Q^{N-a}$. In the running example [this falls](../../code/short-proofs/seeded-polynomial-pin/uniform.py) below $2^{-128}$ at $a=618$, just short of $A=625$.

Within these notes, [the Ligero-style argument](ligero-polynomial-challenges.md) opens its fractions through Ligero's linear test, of degree about $2k$, where we use the gadget. [The polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) extends Theorem 1 to other distributions of challenges, and proves Corollary 2 from only $k+2r+1$ points. There, uniform multipliers take 164 kB in our example and give 8.57 bits per query against our 8.31. [Batch proofs with shared challenges](../recursion/shared-challenge-batch-proofs.md) use the seeds of Lemma 3, with one denominator per combination. The pins of [pinned accumulation](../recursion/pinned-accumulation.md) are different objects, evaluations outside the domain. That scheme needs no clear polynomial of length $k$, but it hands over megabytes.

### Lean and code

The [Lean development](../../lean/short-proofs/seeded-polynomial-pin/) checks the core of Sections B to D, in the monomial basis used here, from Lean's three standard axioms.

- *The pin.* `SeededPinCounts.pin_sharp` and `pin_unique` are Theorem 1, with Lemmas 1 to 4 on the way. `pin_prob` is the bound's weaker form, giving $2^{-128}$ at the prototype's six shapes (`OneTreeOpening.weak_form_shapes`) and exceeding 1 at the sets of Section G (`weak_form_sets`). `three_points_tight` is Remark 2.
- *The gadget.* `EvaluationGadget.fold_round_sound`, `final_checks_sound` and `eval_gadget_sharp` give the soundness in Theorem 2 for $\mu'=\mu$, with round polynomials sent whole and checked. Its completeness (`OneTreeOpening.gadget_complete`), Lemma 6, and Lemma 7 without the count $|F|/2$ are proved too.
- *The opening.* `OneTreeOpening.opening_sound_sharp` is the summed form of Theorem 3 for the masked protocol, with the same two restrictions. It bounds the probability that the verifier accepts when $g$ pins no rows that meet the claim, for a linear claim fixed by arbitrary challenges after $g$. The rounds are also proved sound one by one, and `opening_complete` shows that a true claim passes with probability $1-1/|F|$ once the queries fall where honest rows agree, since Lean draws $b$ from all of $F$ and rejects 0. At the running example, `running_example` gives $2^{-108}$ before grinding for the first and $1-2^{-128}$ for the second. By `g_check_needed` the bound fails there if the queries do not check $g$, because words that follow two polynomials, each on about half of every stratum, then open one claim to two values after a single $g$, each with probability at least $2^{-14}$. With the check, the two values need distinct $g$, as in Remark 6. Lean has no missing rows, so on paper we let one appended zero word stand for them. That leaves $U_z$ unchanged, and costs 0.7 of the seed round's 142.0 bits in the running example.
- *Hiding.* `SeededPinCounts.Chal.wi_open` and `leaf_unif` are the bijection and the uniform leaves of Theorem 4. The bijection has two hypotheses. One is Good, which a toy instance meets and whose probability is bounded on paper. The other is that both tables give the same folded claim, net of the true round messages. By `OneTreeOpening.endClaim_eq` that quantity is a public multiple of $\langle\omega,W\rangle$, and we join the two statements on paper.

The rest of Sections B to F is proved on paper. That includes the corollaries, Lemma 5 as stated, the decoder, the unmasked variant, the composition with $\Pi$, the case of an abort, Lemma 8 and Theorem 5.

[A toy implementation](../../code/short-proofs/seeded-polynomial-pin/toy.py) runs the pin and the masked opening interactively, over fields of 6, 12 and 24 bits. Honest runs pass at all 64 points, and the false claim of Remark 5 passes at 37 or 38, against Theorem 2's bound of 43. An exact rank computation finds no leak, and it finds one under five of six deliberate weakenings, the exception being a shorter $f_0$. The toy also checks the identities of step 5 of Section E.
