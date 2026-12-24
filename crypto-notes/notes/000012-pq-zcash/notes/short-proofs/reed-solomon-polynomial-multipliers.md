# Testing Reed–Solomon rows with polynomial multipliers

A hash-based proof consists largely of answers to the verifier's spot checks. The more each check is worth, the fewer are needed and the shorter the proof, which matters if such proofs are to [replace the curve-based ones](../../06-short-proofs.md) in Tachyon, Zcash's proposed next protocol. This page asks how much a spot check on Reed–Solomon codewords can be proved to be worth.

The usual test combines the committed codewords, or *rows*, with random scalars. We combine them with random polynomials of low degree, and have the prover send the result in full. That one message does the work of many scalar combinations. In exchange, it shows only that the rows are fractions with a small common denominator, rather than polynomials (Theorem 1). Fractions turn out to be enough for the linear claims with which many protocols end (Theorems 2 and 3).

At low rates and over large fields, this can nearly double the worth of a check. In our running example each gives 8.31 bits of soundness, against 4.56 by the usual analysis, so 13 checks do the work of 24. The proofs use no conjecture and cover classical attackers. The main theorems are also proved in Lean (Section 10).

## 1. Introduction

### What a query is worth

In Ligero, the proof system of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), the prover arranges its data as $w$ polynomials of degree below $k$, and evaluates each at $n$ points. This gives a table with rows $U_1,\ldots,U_w$, and the prover commits to its columns in a Merkle tree. The verifier sends random *multipliers* $z_i$. The prover's *response* is the combined row $g=\sum z_iU_i$, sent *in the clear*, as a list of coefficients. The verifier then *queries* a few random points: it opens their columns and checks them against $g$.

If a cheating prover can pass this check on at most $\Theta$ of the $n$ points, each query is worth $\log_2(n/\Theta)$ bits. A polynomial with $k$ coefficients can be made to match any $k$ points, so $\Theta=k$ is about the best that we can hope for. The proximity-gap theorems of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) say that a random combination is rarely close to the code unless the rows are, and they give $\Theta\approx\sqrt{kn}$. This is the *Johnson bound*. It yields half as many bits as $\Theta=k$ would, and it is our baseline for fields of characteristic 2.

Because $g$ is sent in the clear, a plain union bound can reach $\Theta=k$. Take $k+1$ points on which some row is not a polynomial of degree below $k$. For the combination to be one there, the multipliers must satisfy a linear equation. If they are uniform in a field of $Q$ elements, they do so with probability $1/Q$.

The trouble is that there are $\binom{n}{k+1}$ such sets, so the union bound costs about $k\log_2(3n/k)$ bits, which runs into the thousands. With scalar multipliers, each further factor of $1/Q$ takes another combination, and another response of $k$ symbols.

### Many equations from one response

Here is the smallest case of a cheaper way. There is one row $U$, and $k=1$, so an honest row is constant. Let the multiplier be a random line, $z=a+bX$. The honest response $zU$ is then a line too.

Now look at four points. A line can match $zU$ at any two of them, and matching the other two imposes two linear equations on $(a,b)$. If these are independent, only $a=b=0$ passes, which has probability $1/Q^2$. If they are dependent, some nonzero line $D$ passes. Then $DU$ equals a line $P$ on all four points, so the row is the fraction $P/D$ there. Either the row is a fraction, or it is caught twice over.

In general, let the multipliers have degree at most $r$. The response grows from $k$ to $k+r$ symbols. A set of $k+2r+1$ points now imposes $r+1$ independent equations on the multipliers, unless

```math
DU_i=P_i\quad\text{on that set, with one } D\ne 0,\quad \deg D\le r,\quad \deg P_i<k+r.
```

So, except with probability $\binom{n}{k+2r+1}Q^{-(r+1)}$, the rows have such a common denominator wherever a response matches $k+2r+1$ points or more. This is the heart of Theorem 1.

Each factor of $1/Q$ now costs one symbol rather than $k$. It also adds two points to the sets, which makes them more numerous, so the field must be large enough to outrun that. One response can pay for the whole union bound if $Q$ exceeds about $(3n/k)^2$. Near that size, the sets have several times $k$ points, and a larger field brings them closer to $k$.

The conclusion is weaker than the usual one: the rows are fractions, and their values at the roots of $D$ are unconstrained. Section 5 gives three ways to check a linear claim that tolerate this, at the cost of $r$ more points.

### A running example

Take $w=211$ rows of 32-bit symbols, with $k=414$ and $n=230{,}685$, so that the rate $k/n$ is 1/557. Let $Q=2^{64}$, and aim for an error of $2^{-128}$ per round. In the round of queries, 20 of these bits come from *grinding*, a proof of work that the prover must do before it learns the challenge. The queries must supply the other 108.

At the Johnson bound a query is worth 4.56 bits, so we need 24. Scalars can reach the ceiling of $\log_2(n/k)=9.12$ bits, but only with 71 responses, which fill 235 kB. With $r=105$, [we compute](../../code/short-proofs/reed-solomon-polynomial-multipliers/running_example.py) that one response of 4.2 kB gives 8.31 bits, so 13 queries suffice.

That figure is for the form that our proof systems use, in which the multipliers are expanded from a few random *seeds*. Seeds matter when the verifier runs inside a circuit, which has to recompute every challenge. Here they take 1.7 kB of hash output, against 164 kB for uniform multipliers at their best degree, $r=96$.

The price of seeds is that $Q/w$ takes the place of $Q$ above, and that the conclusion needs a response to match $k+3r$ points. The extra points give something back. A large set with no denominator contains many small ones, and Theorem 1 divides the error by their number, which gains about 400 bits here.

![The number of points that a cheating prover may pass in the running example. The ceiling is 414, an estimated attack on one form of our protocol reaches 498, five proved bounds lie between 509 and 728, and the Johnson bound is 9,773.](figures/reed-solomon-polynomial-multipliers-1.svg)

In the figure, the implemented form concedes 728 points, where the Johnson bound concedes 9,773 and the best possible is about 414. The other blue marks are refinements from Sections 2, 7 and 9, each at its best $r$. The orange mark is an estimated attack on one form of our protocol (Section 6), and does not apply to the form that concedes 509.

Section 5 turns the test into a polynomial commitment, whose opening takes 24.0 kB at these sizes. We count the messages sent in the clear and, for each of the $t$ queries, a column and $\lceil\log_2(n/t)\rceil+1$ hashes of 32 bytes. To [compare tests](../../code/short-proofs/reed-solomon-polynomial-multipliers/opening_bytes.py), we fix the rate and the amount of data, and let each choose its best $k$. The implemented form then takes 23.3 kB, against 62 kB for scalars with the union bound and 34.7 kB at the Johnson bound. The last figure is for a combined row sent in the clear, and falls to 32.4 kB if that row is committed in turn. Neither charges anything for the error of the proximity-gap theorem or for lists of nearby codewords.

In a larger proof the test is only one part, and the gain is smaller. Our *folding* proofs commit to combined rows level after level, and use this test for the last level. Two of them shrink by 13% and 14%, against the same code with its last level at the Johnson bound and its first level not retuned (Section 8).

### Where it stops

The response must be fixed before the next challenge, either in the clear or by a separate argument that names it. It is part of the commitment, since the Merkle root alone does not bind the prover (Section 6). Our compiler takes one committed table, with all other messages in the clear, and concerns soundness only, not hiding.

The theorems cover the test and the checks around it. A proof system that uses them has inner rounds and a hash format of its own, which need their own analysis (Section 8). Our shortest proofs use multipliers of a different kind, $1/(X-\theta)$, which belong to [the projected-quotient test](projected-quotient-testing.md).

The ingredients have good precedents. The test itself is Ligero's linear check, and [Frigo and shelat](https://eprint.iacr.org/2026/2481) use it as a proximity test in Polygero. [Baum et al.](https://eprint.iacr.org/2023/996) and [Feneuil and Rivain](https://eprint.iacr.org/2025/1085) give the union bound for scalars, which is the case $r=0$. [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153) prove an analogue of our conclusion over the integers. Section 10 says more.

## 2. The basic theorem

The rows have values in a field $B$, and the multipliers have coefficients in a finite field $K\supseteq B$, with $Q=|K|$. Let $\Omega$ be an algebraic closure of $K$. The domain $\mathcal{D}\subseteq B$ has $n$ points. Fix $k,w\ge 1$ and $r\ge 0$, and put

```math
\rho=r+1,\qquad N=k+r,\qquad A_0=k+2r+1.
```

These are the length of a multiplier, the length of a response, and the size of the sets in the union bound.

We write $`K[X]_{<d}`$ for the polynomials of degree below $d$. A *word* on a set $S\subseteq\mathcal{D}$ is a function on $S$, with values in $\Omega$ or in a power of $\Omega$. The words given by polynomials of degree below $d$ form the code $C_d(S)$. We also write $`Z_S=\prod_{x\in S}(X-x)`$.

**The test.** The prover first fixes arbitrary *rows* $U_1,\ldots,U_w:\mathcal{D}\to B$ and an arbitrary *offset* $U_0:\mathcal{D}\to K$, which a protocol can use as a mask. For $\psi\in\Omega[X]^w$, put $\psi\cdot U=\sum\psi_iU_i$, computed point by point.

The verifier then draws its *challenge* $`z\in K[X]_{<\rho}^w`$ in one of two ways. Each has a number $\eta$, which plays the part of the probability of satisfying one equation.

- *Uniform.* All coefficients are uniform, and $\eta=1/Q$.
- *Powers.* Fix a basis $X_0,\ldots,X_r$ of $`K[X]_{<\rho}`$, draw independent uniform seeds $\xi_j,\alpha_j\in K$, and put $z_i=\sum_j\xi_j\alpha_j^{i-1}X_j$. Here $\eta=w/Q$.

A *response* is any $`g\in K[X]_{<N}`$. Its *agreement set* $S(g)$ is the set of points where $g=U_0+z\cdot U$. A set is *consistent* if it lies in $S(g)$ for some response $g$.

A *denominator* of a word $V$ on $S$ is a nonzero $`D\in\Omega[X]_{<\rho}`$ with $`DV\in C_{k+r}(S)`$. The theorem has a weak conclusion, that every combination of the rows has a denominator of its own, and a strong one, that a single denominator serves them all.

**Theorem 1 (polynomial-multiplier test).** Fix a threshold $A\ge A_0$. Except with probability

```math
\epsilon_1=\eta^{\rho}\binom{n}{A_0}\Big/\binom{A-\rho}{N},
```

every consistent set $S$ with $|S|\ge A$ satisfies the following.

- (a) Every combination $`V_{\lambda}=\lambda\cdot U`$, for $\lambda\in\Omega^w$, has a denominator on $S$.
- (b) Suppose that $z$ is uniform, or that $(X_j)$ is a Lagrange basis with nodes in $K$, or that $A\ge k+3r$. Then $DU_i=P_i$ on $S$ for all $i\ge 1$, for one denominator $D$ and polynomials $P_i$ of degree below $k+r$, all over $B$. These depend on $S$, and the fractions $P_i/D$ are unique.

**Remark.** The proof covers two extensions. With $s$ independent repetitions, which must all agree on $S(g)$, the factor $\eta^{\rho}$ becomes $\eta^{s\rho}$. And in place of powers, the vector of coefficients of $X_j$ may be $G_j\xi_j$, for uniform vectors $\xi_j$ and random matrices $G_j$ over $K$, all independent. If $\Pr[\pi G_j=0]\le\delta$ for every nonzero linear functional $\pi$, then $\eta=1/Q+\delta$.

Most of our proof systems that run the test use powers with $A\ge k+3r$, which we call the *implemented form*.

## 3. Proof of Theorem 1

The proof follows the small case of Section 1, with the help of two lemmas. The first says that a large set without a denominator contains many small ones. It supplies the divisor in $\epsilon_1$.

**Lemma 1 (many witnesses).** Let the words $`W_1,\ldots,W_{\nu}`$ be independent modulo $C_d(S)$, where $|S|\ge d+\nu$. Then they stay independent modulo $C_d(T)$ for at least $\binom{|S|-\nu}{d}$ subsets $T\subseteq S$ of size $d+\nu$.

*Proof.* We delete points one at a time. Let $|S|>d+\nu$. If deleting $x$ makes the $`W_{\iota}`$ dependent, then $`\mathrm{span}(W_{\iota})+C_d(S)`$ contains a nonzero word supported on $x$ alone. Suppose that there were such words for $\nu+1$ points. They would be dependent modulo $C_d(S)$, and so would give a nonzero word of $C_d(S)$ with $|S|-\nu-1\ge d$ zeros, which is impossible. So at least $|S|-\nu$ of the points can be deleted safely.

Write $|S|=d+\nu+j$. There are at least $(d+j)\cdots(d+1)$ sequences of safe deletions down to size $d+\nu$, and at most $j!$ of them end at any one $T$. ∎

The second lemma is needed only for Lagrange bases.

**Lemma 2 (growth).** Let $1\le l\le\rho$, and let the subspace $`\mathcal{K}\subseteq K[X]_{<\rho}`$ have dimension above $\rho-l$. Then the span of $`\mathcal{K}\cdot K[X]_{<l}`$ contains $`D'\cdot K[X]_{<\rho}`$ for some $D'\ne 0$ of degree below $l$.

*Proof.* Let $`\mathcal{K}_0=\mathcal{K}`$ and $`\mathcal{K}_{j+1}=\mathcal{K}_j+X\mathcal{K}_j`$, so that the span in question is $`\mathcal{K}_{l-1}`$. Each step raises the top degree, and so adds at least one dimension. If each of the $l-1$ steps adds at least two, then $`\mathcal{K}_{l-1}=K[X]_{<\rho+l-1}`$, and $D'=1$ serves.

Otherwise some step $j$ adds exactly one. Then multiplication by $X$ maps the elements of $`\mathcal{K}_j`$ below the top degree into $`\mathcal{K}_j`$. So $`\mathcal{K}_j=D'K[X]_{<d}`$, where $D'$ is a nonzero element of least degree. Here $d>\rho-l+j$, and so $`\deg D'\le\rho+j-d<l`$. The remaining steps give $`\mathcal{K}_{l-1}=D'K[X]_{<d+l-1-j}`$, and $d+l-1-j\ge\rho$. ∎

### Step 1: the union bound

Call a set *rigid* if it violates the conclusion that we are proving. For uniform multipliers or a Lagrange basis we prove (b) directly, which implies (a), so a set is rigid if the rows have no common denominator on it. For other bases we first prove (a), so a set is rigid if some $`V_{\lambda}`$ has no denominator on it.

Either way, rigidity says that $V,XV,\ldots,X^rV$ are independent modulo $C_N$, where $V$ is the vector-valued word $(U_1,\ldots,U_w)$ or the word $`V_{\lambda}`$. By Lemma 1, a consistent rigid set of size at least $A$ contains at least $\binom{A-\rho}{N}$ consistent rigid sets of size $A_0$. We apply Markov's inequality to the number of these. It is then enough to show that a fixed rigid set $T$ of size $A_0$ is consistent with probability at most $\eta^{\rho}$.

### Step 2: one set

The code $C_N(T)$ has one parity check for each polynomial $f$ of degree at most $r$, namely

```math
V\mapsto\sum_{x\in T}\frac{f(x)V(x)}{Z'_T(x)}.
```

Let $\Lambda_i(f)$ be this sum for $V=U_i$, where now $f$ may have any degree. Both of our notions can be stated with $\Lambda_i$:

- $D$ is a denominator of $U_i$ exactly when $\Lambda_i(Df)=0$ for all $`f\in K[X]_{<\rho}`$.
- $T$ is consistent exactly when $\sum_i\Lambda_i(z_if)=-\Lambda_0(f)$ for all such $f$.

The second is a linear system in the coefficients of $z$, or in the $\xi_j$. Its rank is $\rho$ minus the dimension of the space of $f$ whose equation has an identically zero left side. The multiplier and the check enter only through their product, so a check that no multiplier can affect is itself a denominator.

*Uniform multipliers.* If the left side vanishes for some $f\ne 0$, then $\Lambda_i(f'f)=0$ for all $i\ge 1$ and all $`f'\in K[X]_{<\rho}`$. So $f$ is a common denominator, and a rigid set has none. Hence the rank is $\rho$, and the probability is $Q^{-\rho}$.

*Powers.* Fix the $\alpha_j$. Over the $\xi_j$, the probability is at most $Q^{-\rho}$ times the number of $f$ with

```math
\sum_i\alpha_j^{i-1}\Lambda_i(X_jf)=0\quad\text{for all } j.
```

For fixed $f$ and $j$, this asks that $\alpha_j$ be a root of a polynomial of degree below $w$. That has probability at most $\delta=(w-1)/Q$, unless all the $\Lambda_i(X_jf)$ vanish. For a set $J$ of indices, let $`\mathcal{K}_J`$ be the space of $f$ with $\Lambda_i(X_jf)=0$ for all $i\ge 1$ and $j\in J$. Group each $f$ with the largest $J$ for which $`f\in\mathcal{K}_J`$. The $\alpha_j$ are independent, so if $`\dim\mathcal{K}_J\le\rho-|J|`$ for all $J$, the probability is at most

```math
\sum_JQ^{-|J|}\delta^{\rho-|J|}=\eta^{\rho}.
```

It remains to bound these dimensions. If $`V_{\lambda}`$ has no denominator, then the bilinear form $\sum\lambda_i\Lambda_i(f'f)$ is nondegenerate. The space $`\mathcal{K}_J`$ is orthogonal to the $X_j$ with $j\in J$, and the bound follows. For a Lagrange basis, the $X_j$ with $j\in J$ span $`Z\cdot K[X]_{<|J|}`$ for some $Z$ of degree $\rho-|J|$. If the bound failed, Lemma 2 with $l=|J|$ would give the common denominator $ZD'$.

### Step 3: from (a) to (b) on $k+3r$ points

Suppose that (a) holds on $S$, say $`D_{\lambda}V_{\lambda}=P_{\lambda}`$, and that $|S|\ge k+3r$. The fraction $`\varphi_{\lambda}=P_{\lambda}/D_{\lambda}`$ is unique, because cross-multiplying two candidates gives a difference of degree below $k+2r$ that vanishes on $S$. It is also linear in $\lambda$, because

```math
D_{\lambda}D_{\lambda'}P_{\lambda+\lambda'}-D_{\lambda+\lambda'}(D_{\lambda'}P_{\lambda}+D_{\lambda}P_{\lambda'})
```

has degree below $k+3r$ and vanishes on $S$. This is where we need the extra points.

The polynomials $D$ for which $`D\varphi_{\lambda}`$ is a polynomial equal to $`DV_{\lambda}`$ on $S$ form an ideal. Its monic generator divides $`D_{\lambda}`$, so it is a denominator. By linearity, it also divides the product $`D^{*}`$ of the denominators of the rows. So $\Omega^w$ is the union of the subspaces

```math
\{\lambda:D\text{ is a denominator of }V_{\lambda}\}
```

over the finitely many monic divisors $D$ of $`D^{*}`$. Since $\Omega$ is infinite, one of these subspaces is all of $\Omega^w$, and its $D$ is a common denominator.

In all three cases of (b), cross-multiplying shows that the fractions are unique. Finally, $DU_i=P_i$ is a homogeneous linear system over $B$. Write a solution in a $B$-basis of $\Omega$. Each component is a solution over $B$, and one of them has $D\ne 0$. ∎

## 4. The compiler

Once $g$ is sent, either it agrees with the rows on few points, and the queries will catch it, or Theorem 1 singles out one tuple of fractions. So we may design the rest of a protocol as if the prover had handed over those fractions in advance.

Assume one of the cases of Theorem 1(b), and call a challenge $z$ *good* if the conclusion holds for it. Let $\mathrm{Fr}$ be the set of tuples of fractions $\varphi=(P_i/D)\in B(X)^w$ with $\deg D\le r$ and $`\deg P_i<k+r`$.

We build an interactive oracle proof (IOP), in which the table is an *oracle* that the verifier reads at a few columns. We aim for round-by-round knowledge soundness, the notion that survives Fiat–Shamir: a prover with no witness must get lucky in some single round. The definition is that of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) (their Definition 8.5), with one error per round.

**Definition 1 (round-by-round knowledge soundness).** A public-coin IOP has *round-by-round knowledge errors* $(\epsilon_i)$, with extractor $\mathrm{Ext}$, if some prefixes of transcripts can be called *doomed* so that the following hold.

- The empty prefix is doomed.
- A doomed complete transcript is rejected.
- If a doomed prefix, the $i$-th prover message and a fresh challenge give an undoomed prefix with probability above $\epsilon_i$, then $\mathrm{Ext}$, given the prefix and the message, outputs a witness.

The compiler's input is an *inner protocol* $\Pi$. This is a public-coin protocol on a statement, with all its messages in the clear. It ends with checks on the transcript, and with *final equations* $`E_l(X,\mathsf{U}_1,\ldots,\mathsf{U}_w)=0`$ that the rows should satisfy. The $E_l$ are polynomials over an extension of $B$, fixed by the transcript.

We will substitute fractions into a final equation and clear the denominator. Let $E$ have degree $d$ in $\mathsf{U}$. The degree of $D^dE(X,P/D)$ is then at most the *cleared degree*

```math
\deg^{*}E=\max\big(j+j'(k+r-1)+(d-j')r\big),
```

where the maximum is over the monomials of $E$, and a monomial has degree $j$ in $X$ and $j'$ in $\mathsf{U}$.

**Definition 2 (soundness for fixed fractions).** Let $\Pi$ be an inner protocol. A *reading map* $\mathrm{Rd}$ is a polynomial-time map on $\mathrm{Fr}$, which turns fractions into a candidate witness, or fails and so gives none. We call $\Pi$ *sound for fixed fractions*, with errors $\epsilon_2,\epsilon_3,\ldots$, if the following holds for each $\varphi$ for which $\mathrm{Rd}(\varphi)$ is not a witness. Every prefix has a *bad set* of challenges, of density at most $\epsilon_i$ in round $i$. On every complete transcript that avoids the bad sets, either a check fails or some $E_l(X,\varphi)\ne 0$.

**The compiled IOP.**

1. The prover sends the oracle $(U_0,U)$.
2. The verifier sends $z$, and the prover responds with $g$.
3. They run $\Pi$.
4. The verifier draws a tuple of points from a fixed distribution. It accepts exactly when the checks of $\Pi$ hold and each point $x$ lies in $S(g)$ and *passes*, meaning that $E_l(x,U(x))=0$ for all $l$.

The message formats enforce the degree bounds and the field of each symbol. They also enforce zero offsets where Theorem 1G, in Section 9, asks for them.

Let $q(\Theta)$ be the largest probability that all the points fall in a fixed set of at most $\Theta$ points. For $t$ independent uniform points, it is at most $(\Theta/n)^t$. The verifier may instead take $t$ disjoint parts of the domain, or *strata*, of sizes $n_j$, and draw one independent uniform point from each. Then $q(\Theta)\le(\Theta/t)^t/\prod n_j$, by the inequality of arithmetic and geometric means.

The theorem lets the extractor work from any subset $\mathcal{D}'$ of the columns, since it may not find them all behind a Merkle root.

**Theorem 2 (compiler).** Assume one of the cases of Theorem 1(b). Let $\Pi$ be sound for fixed fractions with errors $\epsilon_2,\epsilon_3,\ldots$, and let $`\Theta\ge\max(A-1,\max_l\deg^{*}E_l)`$ on all transcripts. Then there are bad sets, of densities at most $\epsilon_1,\epsilon_2,\ldots$ for $z$ and the rounds of $\Pi$, outside which the following holds for every $\mathcal{D}'\subseteq\mathcal{D}$. Suppose that the accepted tuples of points inside $\mathcal{D}'$ have probability above $q(\Theta)$. Then solving $DU=P$ on $\mathcal{D}'\cap S(g)$, with $D\ne 0$ and the degree bounds of $\mathrm{Fr}$, and applying $\mathrm{Rd}$ gives a witness.

So the compiled IOP has round-by-round knowledge errors $\epsilon_1,\epsilon_2,\ldots,q(\Theta)$. Its extractor is straight-line: it reads $(U_0,U,z,g)$ and solves one linear system over $B$.

*Proof.* The first bad set consists of the $z$ that are not good. If $|S(g)|\ge A$, let $\varphi=P/D$ be the fractions on $S(g)$, and if $\mathrm{Rd}(\varphi)$ is not a witness, use the bad sets of $\Pi$ for $\varphi$. In all other cases, the later bad sets are empty.

Let $T$ be the set of passing points in $\mathcal{D}'\cap S(g)$. By hypothesis, the checks hold and $|T|>\Theta$. So $|\mathcal{D}'\cap S(g)|\ge A$, and by uniqueness any solution of the linear system gives $\varphi$. For a final equation $E$, the polynomial $D^dE(X,P/D)$ has degree at most $`\deg^{*}E`$. At each $x\in T$ it takes the value $D(x)^dE(x,U(x))=0$, so it is the zero polynomial. Hence all $E_l(X,\varphi)=0$, and since no challenge was bad, $\mathrm{Rd}(\varphi)$ is a witness.

For Definition 1, call a proper prefix doomed if none of its challenges is bad, and a complete transcript doomed if it is rejected. Then take $\mathcal{D}'=\mathcal{D}$. ∎

An analysis by list decoding would multiply errors of $\Pi$ by the number of candidate codewords. Here no round pays such a factor, because $g$ fixes $\varphi$ before the first challenge of $\Pi$.

The proof never looks inside the statement. It may be any data fixed before that challenge, earlier oracles included, and being a witness may be any predicate. So the IOP can replace a message sent in the clear in a larger protocol, provided that the larger protocol's extractor reads nothing later. Section 8 uses it in this way.

The verifier may also merge the final equations, the tests on $g$ and the checks of $\Pi$ into one equation, using an independent challenge drawn with the points. If merging has error $\epsilon'$, the probability of acceptance grows by at most $\epsilon'$, and later rounds may prove the merged equation. Appendix A makes the IOP non-interactive, and Appendix B has further variants.

## 5. Three ways to be sound for fractions

Existing inner protocols are designed for polynomials, not fractions. But many of them, including those built on sumcheck, end in a linear claim: some combination of the rows is a polynomial $h$. Such a claim survives long division.

For example, $X^2/(X-1)$ and $1/(X-1)$ differ by the polynomial $X+1$. Their *polynomial parts*, the quotients in long division, are $X+1$ and $0$, and these differ by $X+1$ too. Taking the polynomial part is linear and leaves polynomials alone. So if fractions satisfy a linear claim, their polynomial parts satisfy it as well, and the extractor can output those.

The verifier still has to check the claim at the queried points. It can do so directly (Section 5.1), or more cheaply through a second polynomial, which takes an extra round whose error grows with $r$ (Section 5.2). A third way reads the fractions modulo a fixed polynomial instead, and asks more of the inner protocol (Section 5.3). We begin with an example of the second.

### A polynomial commitment

The prover has polynomials $`f_1,\ldots,f_w\in B[X]_{<k}`$, the pieces of one long polynomial $\sum_iX^{k(i-1)}f_i$. To *commit*, it sends the oracle $`U_i=f_i|_{\mathcal{D}}`$, receives $z$ and responds with $g=\sum z_if_i$.

After $g$, a point $\chi$ is chosen in a field $F\supseteq B$ of degree $c$. The prover is to *open* the long polynomial's value there,

```math
v=\sum_iy'_if_i(\chi),\qquad y'_i=\chi^{k(i-1)}.
```

In Ligero it would send $`\sum y'_if_i`$. The weights lie in the large field, so this costs $ck$ symbols of $B$. We can do better by writing each weight as a polynomial over $B$, and using it as another polynomial multiplier.

Let $k=\mu H$, and split each $f_i$ by the residues of its exponents modulo $\mu$, as $`f_i=\sum_{u<\mu}X^uf_{i,u}(X^{\mu})`$.

1. The prover sends the short polynomial $`h=\sum y'_i\chi^uf_{i,u}\in F[Y]_{<H}`$. The verifier checks that $h(\chi^{\mu})=v$.
2. The verifier draws $\zeta$ with $B(\zeta)=F$. Each weight can then be written as $`y'_i=[y'_i](\zeta)`$ for one polynomial $`[y'_i]\in B[Y]_{<c}`$.
3. The prover sends $`g_2=\sum[y'_i](X^{\mu})f_i`$, whose coefficients lie in $B$. The verifier splits it in the same way, and checks that $`\sum_u\chi^ug_{2,u}(\zeta)=h(\zeta)`$.
4. The verifier tests $g$ and $g_2$ against the columns at $t$ points.

The columns vouch for $g_2$, which vouches for $h$ at a random point, which vouches for $v$. The two messages cost $cH+k+(c-1)\mu$ symbols in place of $ck$. The extractor ignores $\chi$, so $(U,z,g)$ fixes one long polynomial for all openings.

In the running example, $c=4$, $\mu=18$, $r=105$ and $A=729$. Then $g$, $h$ and $g_2$ take 4,152, 368 and 1,872 bytes. Before grinding, the errors are $2^{-142.0}$ for $z$, $2^{-121}$ for $\zeta$, and $2^{-108}$ for $t=13$ points. Grinding 7 and 20 bits brings the last two to $2^{-128}$.

### Linear claims in general

The example split a polynomial along powers of $X^{\mu}$. In general we split along any monic $\sigma\in B[X]$ of degree $\mu=k/H$, and may also split each symbol over a subfield $B_0\subseteq B$, with $[B:B_0]=\beta$. The weights lie in a field $F\supseteq B_0$ of degree $c$, which need not contain $B$.

Fix a $B_0$-basis $(b_u)$ of $`B[X]_{<\mu}`$. Every $f\in B[X]$ is uniquely $\sum b_uf_u(\sigma)$, with *components* $f_u\in B_0[Y]$, and $`\deg f<\mu j`$ exactly when all $`\deg f_u<j`$. An *array* $`(f_{i,u})`$, with $`\deg f_{i,u}<H`$, holds the components of rows $f_i$.

Let $\Pi_0$ be a protocol that ends in *weights* $`y_{i,u}\in F`$ and a set $`\mathcal{C}\subseteq F[Y]_{<H}`$, with the claim that $`\sum y_{i,u}f_{i,u}\in\mathcal{C}`$. We take $\mathcal{C}$ to be empty if a check of $\Pi_0$ fails. We assume that $\Pi_0$ is *sound for fixed arrays*: for each array that is not a witness, there are bad sets outside which the claim is false. Sumcheck reductions are of this kind.

After $\Pi_0$ the prover sends $h$, and the verifier checks that $h\in\mathcal{C}$. In the example $\Pi_0$ has no rounds, and $\mathcal{C}$ is the set of $h$ with $h(\chi^{\mu})=v$.

To split fractions $\varphi=P/D$ into components, we first make their denominator a polynomial in $\sigma$, much as one multiplies by conjugates to rationalize a denominator. Let $\Delta\in B_0[Y]$ be the characteristic polynomial of multiplication by $\sigma$ on the $B_0$-space $B[X]/(D)$. It has degree $\beta\deg D$. By the Cayley–Hamilton theorem $D$ divides $\Delta(\sigma)$, so $`\tilde{P}_i=\Delta(\sigma)P_i/D`$ is a polynomial, and

```math
\deg\tilde{P}_i<k+r+(\mu\beta-1)\deg D\le\mu(H+\beta r).
```

Its components give us the components of the fractions, and the value that $h$ ought to have:

```math
\varphi_{i,u}=\tilde{P}_{i,u}/\Delta,\qquad h^{*}=\sum y_{i,u}\varphi_{i,u}.
```

Let $`\mathrm{pp}:F(Y)\to F[Y]_{<H}`$ take the polynomial part and reduce it modulo $Y^H$. Our reading map is $`\mathrm{Rd}(\varphi)=(\mathrm{pp}\,\varphi_{i,u})`$, which is the array of components of $`(P_i\ \mathrm{div}\ D)\bmod\sigma^H`$.

The map $\mathrm{pp}$ is $F$-linear and fixes $h$. So if $`h=h^{*}`$, then $`h=\sum y_{i,u}\,\mathrm{pp}\,\varphi_{i,u}`$, and the array $\mathrm{Rd}(\varphi)$ satisfies the claim. Therefore, if $\mathrm{Rd}(\varphi)$ is not a witness, then $`h\ne h^{*}`$ outside the bad sets of $\Pi_0$. This uses no property of the weights, and the extracted array need not be anywhere near $U$. It remains to catch a prover who sends $`h\ne h^{*}`$.

### 5.1 The direct test

Let $B_0=B\subseteq F$ and $\sigma=X$, so that each row is its own single component. The verifier compares $h$ with the columns, using the final equation $`E=h(X)-\sum y_i\mathsf{U}_i`$. Then $`E(X,\varphi)=h-h^{*}`$, so the protocol is sound for fixed fractions. Since $`\deg^{*}E\le k+r-1`$, Theorem 2 applies with $\Theta=A-1$.

### 5.2 A second polynomial

As in the example, the prover can instead send a second combination of the rows, with polynomial multipliers $M_i$, from which a map $\Phi$ recovers $h(\zeta)$.

Fix $k_2\ge k$. After $h$, the verifier draws a uniform $\zeta$ from a set $F^{\circ}\subseteq F$. Choose any additive map $\Phi:B[X]\to F$ and any $`M_i\in B[X]_{\le k_2-k}`$ such that

```math
\Phi(f(\sigma)f')=f(\zeta)\Phi(f')\quad\text{for } f\in B_0[Y],\ f'\in B[X],\qquad\text{and}\qquad\Phi(M_ib_u)=y_{i,u}.
```

That is, $\Phi$ reads $\sigma$ as $\zeta$, and the multipliers as the weights. The prover sends $`g_2\in B[X]_{<k_2}`$, which should be $\sum M_if_i$. The verifier checks that $\Phi(g_2)=h(\zeta)$. The final equation is $`E=g_2-\sum M_i\mathsf{U}_i`$, with $`\deg^{*}E\le k_2+r-1`$.

**Theorem 3 (second polynomial).** The honest prover passes the check $\Phi(g_2)=h(\zeta)$ and the tests at the points. If $`h\ne h^{*}`$, then for all but at most $H+\beta r-1$ values of $\zeta$, the check implies that $E(X,\varphi)\ne 0$. So, after a $\Pi_0$ that is sound for fixed arrays, this round has error $(H+\beta r-1)/|F^{\circ}|$, and Theorem 2 applies with $\Theta=\max(A,k_2+r)-1$.

*Proof.* Suppose that $g_2=\sum M_i\varphi_i$. Then $`\Delta(\sigma)g_2=\sum_{i,u}\tilde{P}_{i,u}(\sigma)M_ib_u`$, and applying $\Phi$ gives

```math
\Delta(\zeta)\Phi(g_2)=\sum\Phi(M_ib_u)\tilde{P}_{i,u}(\zeta)=\sum y_{i,u}\tilde{P}_{i,u}(\zeta),
```

however $\zeta$, $\Phi$ and $M$ are chosen. With $D=1$ this is completeness. In general, the check makes $\zeta$ a root of $`\Delta\cdot(h-h^{*})`$. That is a nonzero polynomial of degree below $H+\beta r$, fixed before $\zeta$. ∎

Here are two ways to choose $\Phi$ and the $M_i$. Both need $B_0(\zeta)=F$ for every $\zeta\in F^{\circ}$. Write $`[y]\in B_0[Y]_{<c}`$ for the polynomial whose value at $\zeta$ is $y$.

*The product form* applies when the weights factor as $`y_{i,u}=y'_iy''_u`$, as they do in the example. Take

```math
M_i=[y'_i](\sigma),\qquad\Phi(f)=\sum y''_uf_u(\zeta),\qquad k_2=k+(c-1)\mu.
```

*The dual form* applies to any weights. Fix a nonzero $B_0$-linear map $\tau:B\to B_0$. Write $f$ in base $\sigma$, as $f=\sum f^{(j)}\sigma^j$ with $`\deg f^{(j)}<\mu`$, and let

```math
\Phi(f)=\sum_j\tau\big(\text{coefficient of }X^{\mu-1}\text{ in }f^{(j)}\big)\,\zeta^j.
```

On $`B[X]_{<\mu}`$, the bilinear form $\Phi(ff')$ has values in $B_0$, because $\deg ff'\le 2\mu-2$ leaves only the term $j=0$. The form is nondegenerate, as we see by pairing $f$ with a suitable scalar multiple of $X^{\mu-1-\deg f}$. So $(b_u)$ has a dual basis $`(b_u^{*})`$, and we take

```math
M_i=\sum_ub_u^{*}\,[y_{i,u}](\sigma),\qquad k_2=k+c\mu-1.
```

A protocol may add a random row whose only purpose is to hide $g_2$. Such a row has zero weights. Its multiplier is the minimal polynomial of $\zeta$ evaluated at $\sigma$, which raises $k_2$ to $k+c\mu$.

Each $M_i$ must be one polynomial, fixed before the points are drawn. If $\zeta$ does not generate $F$, then $[y]$ is not unique, and may not exist. So a circuit that takes $[y]$ as a hint from the prover must test that $\zeta$ generates $F$.

### 5.3 Reading modulo a fixed polynomial

Some protocols treat each row as one element of the ring $B[X]/\sigma$, with $\mu=k$. In that ring, we can try to divide by $D$.

Let $\Pi_0$ end in multipliers $`M_i\in B[X]_{<k}`$ and a set $\mathcal{C}$, with the claim that $\sum M_if_i\bmod\sigma$ lies in $\mathcal{C}$. Let it be sound for each fixed tuple of elements of the ring. The prover sends $g_2$, of degree below $2k-1$, and the verifier checks that $g_2\bmod\sigma\in\mathcal{C}$. The final equation is $`E=g_2-\sum M_i\mathsf{U}_i`$, with $`\deg^{*}E\le 2k+r-2`$.

Write $\varphi=P/D$ in lowest terms, so that $E(X,\varphi)=0$ reads $Dg_2=\sum M_iP_i$. If $D$ is prime to $\sigma$, then $\mathrm{Rd}(\varphi)=\varphi\bmod\sigma$ satisfies the claim, as we want.

Otherwise some irreducible $\sigma'$ divides both, and $\mathrm{Rd}$ fails. But then $\sum M_iP_i=0$ modulo $\sigma'$, for a vector $P$ that is nonzero modulo $\sigma'$ and was fixed before $\Pi_0$. So we need one more assumption: $\Pi_0$ has bad sets against this event too. Theorem 2 then applies with $\Theta=\max(A-1,2k+r-2)$. A factor $\sigma'$ of degree above $r$ divides no $D$, and needs nothing. For one of degree at most $r$, and $w>1$, some $P$ needs bad sets of total density at least about $|B|^{-\deg\sigma'}$. So the irreducible factors of $\sigma$ must have high enough degree.

## 6. Tightness and limits

How much of this is an artifact of the proof? The first four examples below show that the error bound at $A=A_0$, the fractions and the threshold in Theorem 1 cannot be improved in general, and that one cheaper form of seeds fails. The last two are attacks on the protocol built from it.

Throughout, rows and offsets that we do not name are zero, $z$ is uniform unless we say otherwise, and poles lie in $\Omega\setminus\mathcal{D}$. We use two facts, both proved by counting roots. If a proper fraction $p_0/D_0$ is in lowest terms, its denominators on $k+r+\deg D_0$ points are multiples of $D_0$. And $X^{k+r}$ has no denominator on $A_0$ points.

### The union bound is tight at $A=A_0$, in a large field

Take a uniform offset $U_0$ and the row $U_1=X^{k+r}$, so that any consistent set of $A_0$ points violates (a). The number of such sets has mean exactly $\epsilon_1$. By the second-moment method, some offset makes (a) fail with probability at least $\epsilon_1/(\epsilon_1+\exp(n^2/4Q))$. This is close to $\epsilon_1$ when $\epsilon_1$ is small and $Q$ is much larger than $n^2$. [Crites and Stewart](https://eprint.iacr.org/2025/2046) give this bound, for the probability that a random word is close to the code, in their Lemma 1. Tightness is open for zero offsets, for seeds, for $A>A_0$, and for the short multipliers of Section 9.

### Denominators occur

Let $D_0\in B[X]$ have degree $d\le\rho$, and let $n\ge N+d$. The row $U_1=1/D_0$ makes all of $\mathcal{D}$ consistent exactly when $D_0$ divides $z_1$, which has probability $Q^{-d}$. So small denominators cannot be ruled out. Nor can the bound $r$ on their degree be lowered in general. For $d=r$ and $n\ge A$, the row has no denominator of lower degree, and $Q^{-r}$ exceeds $\epsilon_1$ once $Q>\binom{n}{A_0}$.

### The threshold $k+3r$ cannot be lowered in general

Let $0\notin\mathcal{D}$, $r\ge 1$ and $|S|=k+3r-1$, and write $Z_S=p_0+X^rp_1+X^{2r}p_2$ with $`\deg p_0,\deg p_1<r`$. Put $U_1=p_0/X^r$ and $U_2=p_2$. Up to scalars, the only denominator of the first on $S$ is $X^r$, and that of the second is $1$, so the conclusion of (b) fails. Yet (a) holds, because on $S$,

```math
(\lambda_2+\lambda_1X^r)V_{\lambda}=\lambda_1^2p_0-\lambda_1\lambda_2p_1+\lambda_2^2p_2.
```

With powers in the monomial basis, $S$ is consistent if $`\xi_1=\ldots=\xi_{r-1}=0`$ and $\xi_0=\xi_r\alpha_r$. This has probability $Q^{-r}$, which exceeds $\epsilon_1$ for $r\ge 2$ and large $Q$. Whether a lower threshold would do at the sizes that we implement is open.

### Cheaper seeds fail

It is tempting to halve the seeds by dropping the scalars $\xi_j$, and to take $z_i=\sum_j\alpha_j^iX^j$. Then half of the exponent $\rho$ in the error can be lost. Let $\rho=2d$, $`\theta\in B\setminus\{0,1\}`$ and $n\ge A$. Take the two rows $U_i=1/(1+\theta^iX^d)$, for $i=1,2$. Their sum is in lowest terms with a denominator of degree $2d>r$, so it has no denominator on $\mathcal{D}$, and (a) fails. The rows pass if $`\alpha_{j+d}=\theta\alpha_j`$ for $0\le j\le d-1$, and so with probability at least $Q^{-d}$.

### An attack on our last round

In our protocol of Section 5.2, a prover with honest rows and a false claim can spend a few of the coefficients of $g_2$ on the check $\Phi(g_2)=h(\zeta)$, and the rest on matching columns.

Suppose that $\Phi$ maps $`B[X]_{<k_2}`$ onto $F$, so that some $g_2$ meets the check. The prover may add to it any $`f\in B[X]_{<k_2}`$ with $\Phi(Bf)=0$, and these $f$ form a $B$-space of codimension at most $c$. Evaluation at any $k_2$ points is injective on this space, so it is onto on all but $c$ of those points. Hence the prover passes $k_2-c$ points.

In the running example, the dual form has $k_2=485$, so the attack passes 481 points. It costs $2^{135.8}$, grinding included, against the $2^{128.0}$ that we prove for this round. A prover can instead commit to random rows and search without bound for a good set of points. For the same dual form, a first-moment estimate gives that strategy 498 points, if it may also spend luck of $2^{-121}$, the error of the round of $\zeta$ (Sections 7 and 8 of [the page on short agreement sets](small-field-agreement-sets.md)). The last round then costs $2^{135.1}$. Other strategies may come closer still to the proved bound.

### The oracle does not bind before the response

One oracle can hold any $\lfloor n/A\rfloor$ arrays, on disjoint sets of $A$ points, and after seeing $z$ the prover can answer for whichever it likes. Take two arrays, each on half of the domain, or on half of every stratum. A response for either array is correct on its own half, so each of the $t$ queries passes with probability 1/2. The prover retries the last round until all of them do, which takes $2^t$ tries on average, each with its grinding. For $t=13$ and 20 bits of grinding, about $2^{33}$ nonces open the Merkle root to either array, and twice as many to both. A protocol must therefore treat the root and $g$ together as the commitment.

## 7. Short agreement sets

When $`|S(g)|<A`$, Theorem 2 gives up, and lets the prover pass on all of $S(g)$. For the direct test we can do better. Restricted to so small a set, the code has a high rate. A prover who passes more than halfway between $k$ and $|S(g)|$ points is within the unique-decoding radius there, so random weights $y_i$ act as a second proximity test. This about halves the distance from $k$ to $\Theta$.

Say that a word *fits* on $T$ if it lies in $C_k(T)$. We need to know that, within the unique-decoding radius, the words themselves fit wherever a random combination of them does. This property is known as *mutual correlated agreement*. Over finite fields, [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) derive it for that radius in their Corollary 4.11 from Theorem 6.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) We will use it over fields that contain indeterminates, and give a direct proof.

**Lemma 3 (agreement within half the distance).** Let $|S|=n'\ge k+2r'$, and let $`W_{\Xi}=\sum_{j\le\bar{d}}\Xi^jW_j`$, for scalar words $W_j$ over an algebraically closed field. For all but at most $n'\bar{d}$ values $\theta$, the following holds. If $`W_{\theta}`$ fits on a set $T\subseteq S$ with $|T|\ge n'-r'$, then every $W_j$ fits on $T$.

*Proof.* Call $\theta$ *near* if such a $T$ exists. The polynomial $f$ that fits is then unique, and we take $T$ to be as large as possible.

For $S'\subseteq S$, consider the $D$ of degree at most $l$ with $`DW_{\Xi}\in C_{k+l}(S')`$. They form the kernel of a matrix with $l+1$ columns, whose entries have degree at most $\bar{d}$ in $\Xi$. We look at the pairs $(S',l)$ with $|S\setminus S'|+l\le r'$ for which this kernel is nonzero when $\Xi$ is an indeterminate. There are three cases.

*There is no such pair.* Then some maximal minor of the matrix for $(S,r')$ is a nonzero polynomial, of degree at most $(r'+1)\bar{d}$. It vanishes at every near $\theta$, because there $`Z_{S\setminus T}`$ is in the kernel.

*Some pair has $l=0$.* Then every $W_j$ fits on $S'$, and we take $S'$ to be as large as possible. An exceptional $\theta$ must make $`W_{\theta}`$ fit at one of the at most $r'$ other points too, and for each point this is a nonzero equation of degree at most $\bar{d}$.

*The least $l$ in a pair is positive.* Take a pair with that $l$. A nonzero kernel vector has no root in $S'$, or else dividing out the root and deleting the point would lower $l$. So the kernel is a line, spanned by the vector $`D_{\Xi}`$ of signed minors of some $l$ rows. The $`D_{\Xi}(x)`$, for $x\in S'$, are nonzero polynomials in $\Xi$ with at most $n'l\bar{d}$ roots in all. It is therefore enough to show that $l$ of them vanish at each near $\theta$.

All of them do if $`D_{\theta}=0`$. Otherwise $`D_{\theta}`$ spans the kernel at $\theta$. Its numerator agrees with $`D_{\theta}f`$ on at least $k+l$ points, so the two are equal, and $`D_{\theta}`$ vanishes on $S'\setminus T$. Conversely, all multiples of $`Z_{S'\setminus T}`$ of degree at most $l$ are in the kernel. Since the kernel is a line, $|S'\setminus T|=l$. ∎

**Theorem 4 (short agreement sets).** In the direct test of Section 5.1, let the weights $y_i$ be polynomials in challenges $\theta_1,\theta_2,\ldots\in F$ of $\Pi_0$, drawn one per round. Suppose that these polynomials are fixed before $\theta_1$, are linearly independent over $B$, and have degree at most $`\bar{d}_l`$ in $\theta_l$. Then Theorem 2 holds for $\mathcal{D}'=\mathcal{D}$ with

```math
\Theta+1=\max\big(k+r,\ \lceil(A-1+k)/2\rceil\big),
```

and the round of $\theta_l$ gains at most $`(A-1)\bar{d}_l`$ bad values. If only Theorem 1(a) is known, it gains at most $`n\bar{d}_l`$. When $`|S(g)|<A`$, and for every $S(g)$ if only (a) is known, the extractor decodes each row uniquely.

*Proof.* Under (b), the case $|S(g)|\ge A$ is as before. So let $`\Theta<|S(g)|<A`$, and put $r'=|S(g)|-\Theta-1$. By the choice of $\Theta$, we have $|S(g)|\ge k+2r'$. So at most one array matches $U$ on more than $\Theta$ points of $S(g)$. Decode it, and use its bad sets.

In the round of $\theta_l$, apply Lemma 3 to $y\cdot U$, treating the later challenges as indeterminates, and add its exceptional values to the bad set. Now suppose that $h$ passes on a set $T$ with $|T|>\Theta$. Working back through the rounds, $y\cdot U$ fits on $T$ with all the challenges indeterminate. The $y_i$ are independent over $B$, so each row fits on $T$, and $h=\sum y_if_i$ for the decoded array.

Under (a) alone, the case $|S(g)|\ge A$ remains. There an $h$ that passes $k+r$ points equals the fraction $\varphi_y$ of the combination $y\cdot U$. So it passes everywhere on $S(g)$ except at the roots of a denominator, and we argue as before with $r'=r$. ∎

At $A=A_0$, this lowers $\Theta$ from $k+2r$ to $k+r-1$. In the running example, with uniform multipliers and $r=96$, that is from 606 to 509, the lowest proved mark in the figure of Section 1. Over our commitment's 128-bit field $F$, each round that draws the weights needs at least 10 bits of grinding. The other blue marks hold for the direct test with any weights, and for a second polynomial with $k_2\le 468$, as in our commitment.

## 8. The test in our proof systems

The proof systems in these notes that send such a response fall into twelve *families* (Appendix C), and all but the last use such tests. Here we follow family 2 through [the cell prototype's prover](../../code/shared/cell-prototype), and measure the gain. A figure in bits is $-\log_2$ of one round's error, with grinding included and the verifier's randomness taken to be ideal.

### Two folding proofs

A folding proof does not send its combined row, which would be too long. It commits to that row as the table of a smaller *level*, and repeats until what is left is short enough to send. The last level suits our test well. It sends a polynomial in the clear in any case, and it is small enough to be encoded at a very low rate. The responses of earlier levels are too long to send, and [another page](multilevel-reed-solomon-johnson.md) explores sending a random linear hash of them instead.

We take two parameter sets from [the sealed-cell design](../systems/sealed-cell-design.md), a shielded pool that proves value and spend authority separately. Set 1 is for a wallet's proof of value, and set 2 for the final proof that goes in a block (`P_S` and S in its Section B.13). Both have two levels and aim for 132 bits per round.

Each has a baseline, which proves the same statement with the same prover and target, but has its last level at the Johnson bound, with the error from Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). (Section B.13 has a larger baseline for set 2, because there the proofs that it verifies grow too.)

| | Set 1 | Its baseline | Set 2 | Its baseline |
|-|-|-|-|-|
| Whole proof (bytes) | 42,880 | 49,168 | 58,672 | 68,160 |
| Last level: queries $t$ | 17 | 28 | 16 | 26 |
| Last level: points $n$ | 34,816 | 57,344 | 131,072 | 212,992 |
| Last level: bits of grinding | 18 | 19 | 14 | 18 |
| Proving time on one core (ms) | 42 | 43 | 175 | 188 |

The test saves 13% and 14%. [Our search for a baseline](../../code/short-proofs/reed-solomon-polynomial-multipliers/johnson_baseline.py) keeps our first level, without retuning it, and allows the last table to be twice as large as ours.

We [measured](../../code/systems/sealed-cell-design/proof-system/times.out) the sizes and times on a Xeon Platinum 8375C, using a test circuit that fills each shape with a chain of hash calls. The baselines' times are 3% and 8% higher. With powers, computing $g$ needs $\rho wk$ products in $K$, and checking it needs $t\rho w$.

### The last level as an instance

The level uses the second polynomial of Section 5.2. The field $B_0=B=K$ has $2^{64}$ elements, and $F$ has degree $c=3$ over it. Put $\sigma_0=X$ and $`\sigma_{j+1}=\sigma_j^2+\sigma_j`$, and let $X_u$ be the product of the $\sigma_j$ over the bits $j$ that are set in $u$. The challenge is powers in this basis, and we split rows with $`\sigma=\sigma_{\log_2\mu}`$ and $b_u=X_u$.

The statement is the earlier transcript, with its oracles. The array is the combined row of the previous level, which the scheme would send in the clear if it stopped there. All the challenges of $\Pi_0$ come after $g$: first the queries to the previous level, and then those of a sumcheck. They end in weights $`y'_i\,\mathrm{eq}(\theta,u)`$, where the $\theta_j\in F$ are challenges of the sumcheck. The product $\mathrm{eq}(\theta,u)$ has a factor $\theta_j$ for each bit $j$ that is set in $u$, and $1+\theta_j$ for each that is not.

We use the dual form with $\tau$ the identity, because here the dual basis is simple: $`b_u^{*}`$ is the product of the $1+\sigma_j$ over the bits that are not set in $u$, as follows from $`\sigma_j(1+\sigma_j)=\sigma_{j+1}`$. The weights $\mathrm{eq}(\theta,u)$ then combine into a product,

```math
\hat{y}=\sum_u\mathrm{eq}(\theta,u)\,b_u^{*}=\prod_j\big(1+(1+\theta_j)\sigma_j\big),
```

and at a point $x$ the multiplier $M_i$ has the value $`[y'_i\,\hat{y}(x)]\big(\sigma(x)\big)`$. The verifier divides $\hat{y}$ and $h$ by the scalar $\prod(1+\theta_j)$, and so rejects if some $\theta_j=1$. It also rejects if $\zeta$ lies in a fixed $K$-plane through $1$, which ensures that $\zeta$ generates $F$. An honest proof fails these checks with probability about $2^{-64}$.

The two checks at each point, for $g$ and $g_2$, have values in $K$ and are packed into one element of $F$. The points are drawn from strata. One more challenge, drawn with them, merges these $t$ packed checks with the claim $h\in\mathcal{C}$, which here is one linear equation over $F$, at an error of $t/|F|$. Sumchecks then prove the merged equation.

Theorems 1 to 3 give [the following errors](../../code/short-proofs/reed-solomon-polynomial-multipliers/round_errors.py). The threshold $A$ appears only in the analysis.

| | Set 1 | Set 2 |
|-|-|-|
| $k$, $w$, $\mu$ | 200, 24, 8 | 448, 48, 16 |
| $r$, $A$ | 37, 325 | 92, 781 |
| Bits in the round of $z$ | 134.8 | 169.3 |
| Bits in the round of $\zeta$ | 186.1 | 185.1 |
| Bits in the last round | 132.7 | 132.3 |
| Cost in bits of the attack on that round (Section 6) | 142.2 | 142.9 |

The last round is about ten bits short of the attack, and other multipliers would close part of that gap. With the degree and threshold tuned for $\epsilon_1\le 2^{-132}$, [we compute](../../code/short-proofs/reed-solomon-polynomial-multipliers/tuned_sets.py) 133.6 and 133.8 bits for the basis above, and 136.0 and 136.3 for powers in a Lagrange basis. [A sharper analysis](small-field-agreement-sets.md) does as well with the protocol unchanged, because these weights meet its Hypothesis (P). The first levels would still hold the whole proofs below those figures, at [132.5 bits](../../code/systems/sealed-cell-design/round_errors.py) each.

Published proximity gaps give a much weaker guarantee for the same protocol. They make each query worth less, and their own error is at least $1/Q$, where $Q$ is only $2^{64}$. We apply them to one pair of seeds, by Lemma 6 of [our analysis of folding](folded-tower-openings.md), where a second pair adds a few bits. For the weakest round of these two sets, [we compute](../../code/short-proofs/reed-solomon-polynomial-multipliers/published_bounds.py) 29 to 34 bits by unique decoding, and 39 to 42 by the results that hold up to the Johnson bound.

### What the theorems cover

The oracle proofs of families 1 and 2 are instances of the theorems, provided that their inner protocols are sound. Some commit to $g$, and so use Theorem 2 twice. Other pages analyze the inner protocols of [the tower design](tower-inner-protocols.md), which stacks four fixed levels of proof, and of [four proofs](recursive-inner-proofs.md) that the recursive design verifies inside its mergeable proofs.

In families 3 to 11, not every member is an instance, and family 12 uses a different test. The theorems do not cover a protocol that does any of the following:

- uses a second oracle in its inner protocol;
- rebuilds messages from the opened columns;
- chooses a set of provers after $\Pi$;
- tests the rows against an array fixed before $z$;
- uses a basis that depends on the seeds.

Hiding and recursion need arguments of their own, and so does the hash format. We count grinding as in Theorem 5 (Appendix A). The count needs each challenge to come from the hash call that takes its grinding nonce. [The verifier above](../../code/shared/cell-prototype/prover/src/verify.rs) draws its points in this way, though it separates its calls by keys where the theorem has tags.

## 9. The general theorem

The proof of Theorem 1 asks little of the challenge: only that it is unlikely to satisfy many independent linear equations at once. We now make that a hypothesis, so that one theorem serves many kinds of seed. We also widen the test in three ways.

- The rows have values in $B^m$, as when $m$ provers share one challenge.
- There are $s$ repetitions, each with its own $z^{(a)}$, $g^{(a)}$ and $U_0^{(a)}$. The set $S(g)$ is where all of them agree.
- The multipliers have degree below $e$, which need not be $\rho$, so a response has length $N=k+e-1$. Denominators still have degree at most $r=\rho-1$.

Multipliers are *short* if $e\le r$. They shorten the response and lower the threshold $A$. In the running example, with uniform coefficients and no offset, they bring $\Theta$ from 606 down to 568.

### Which equations count

A uniform challenge satisfies any $\nu$ independent equations with probability $Q^{-\nu}$. Seeds cannot promise as much. With powers, the single event $\xi_0=0$ makes the coefficient of $X_0$ vanish in every multiplier, and so satisfies $w$ equations. We can count equations only if they are spread over different $X_j$.

To say this in general, split the space of multipliers into *groups*, $`K[X]_{<e}=\bigoplus_{\gamma}\mathcal{X}_{\gamma}`$, of dimensions $`d_{\gamma}`$. A group of dimension one, such as the span of one $X_j$, is a *line*. Fix an integer $\kappa\ge 1$, the number of equations that we may count for each dimension of a group.

A linear map $L$ on $`K[X]_{<e}^w`$ has *spread* at least $\nu$ if $`L\psi_1,\ldots,L\psi_{\nu}`$ are independent for some vectors $`\psi_{\iota}`$, where each $`\psi_{\iota}`$ lies in some $`\mathcal{X}_{\gamma}^w`$, and at most $`\kappa d_{\gamma}`$ of them lie in any one $`\mathcal{X}_{\gamma}^w`$.

The challenge may now have any distribution. All that we use is a bound $\mathsf{p}(\nu)\ge 0$ with

```math
\Pr\big[Lz^{(a)}=v^{(a)}\text{ for all } a\big]\le\mathsf{p}(\nu),
```

for all $v$ and all $L$ of spread at least $\nu$ whose matrix in the monomial basis is over $B$. (In family 11 of Appendix C, the proof of one hash call relies on this restriction to $B$.)

In place of Lagrange bases, we use *coprime* splittings. These have

```math
\mathcal{X}_{\gamma}=\prod_{\gamma'\ne\gamma}Z_{\gamma'}\cdot K[X]_{<d_{\gamma}}
```

for pairwise coprime $`Z_{\gamma}\in K[X]`$ of degree $`d_{\gamma}`$. A single group is coprime, and so are the lines of a Lagrange basis. Finally, we write the ratio of binomials in the union bound as

```math
\mathsf{b}(d,\nu)=\binom{n}{d+\nu}\Big/\binom{A-\nu}{d}.
```

**Theorem 1G (general test).** Let $r\le 2e-2$ and $A\ge k+e+r$. If $r\ge e$, assume also that the offsets are zero, that the splitting is coprime, and that $\kappa\ge m+1$, or $\kappa\ge 2$ if there is one group. Then, except with probability

```math
\epsilon_1=\mathsf{b}(N,\rho)\,\mathsf{p}(\rho)+\sum_{\omega=0}^{r-e}\mathsf{b}(k+\omega,2\omega+1)\,\mathsf{p}(e+\omega),
```

every consistent set of at least $A$ points satisfies conclusion (a) of Theorem 1. It also satisfies conclusion (b) if the splitting is coprime or $A\ge k+3r$.

The first term is the union bound of Theorem 1. The sum appears only for short multipliers, and comes from sets that have no denominator and yet impose fewer than $\rho$ equations.

For example, a single row has one multiplier, with only $e$ coefficients, so it can impose no more than $e$ equations. But every set that imposes all $e$ of them asks for the same thing, namely $z=0$, so we need not pay for each set separately. The sum counts such systems of equations rather than sets. An offset would spoil this, by giving each set its own right side, and the bound can then fail. The Lean theorem `tight_offsets` has an example with one row and a uniform multiplier, for which $\mathsf{p}(\nu)=Q^{-\nu}$: sets with no denominator over $K$ occur more often than $\epsilon_1$.

Sections 4, 5 and 7 apply unchanged, with the $wm$ coordinates as rows. The exception is that (a) covers only the vector-valued words $`V_{\lambda}`$, and not every combination of coordinates. The results that use (a) alone, in Theorem 4 and in variant 8 of Appendix B, need $m=1$ and $`r<e`$.

### Seeds

To use the theorem, we need to know $\mathsf{p}$. With powers, the coefficients of each $X_j$ were a random vector $(1,\alpha_j,\ldots,\alpha_j^{w-1})$ times a uniform scalar $\xi_j$. Many seeds have this shape, a random matrix times a uniform vector.

Let $z$ be a sum of *blocks*. Block $l$ *covers* some pairs $(a,\gamma)$ of a repetition and a group, and lies in the direct sum of their spaces $`\mathcal{X}_{\gamma}^w`$. It has the form $G_l\xi_l+o_l$. Here $G_l$ is a random matrix over $K$, and the shift $o_l$ depends only on $G_l$. The vector $\xi_l$ is independent of $G_l$, and has independent uniform entries in a set $\mathcal{Y}\subseteq K$. The pairs $(G_l,\xi_l)$ are independent.

Once $G_l$ is known, only $\xi_l$ is random, so what matters is how much rank $G_l$ loses. Let

```math
\eta_l(\nu)=\max_{\pi}\mathbb{E}\,|\mathcal{Y}|^{-\mathrm{rk}\,\pi G_l},\qquad\delta_l=\max_{\pi}\Pr[\pi G_l=0],
```

where $\pi$ runs over the linear maps on the block's space, of rank $\nu$ in the first maximum and rank 1 in the second. The next lemma says that we may share out the equations among the blocks, and multiply these bounds.

**Lemma 4 (seeds).** Let $`L\psi_1,\ldots,L\psi_{\nu}`$ be independent, with each $`\psi_{\iota}`$ in some $`\mathcal{X}_{\gamma}^w`$. Give each pair $(a,\iota)$ to a block that covers repetition $a$ and the group of $`\psi_{\iota}`$, and let block $l$ receive $\nu_l$ pairs. Then

```math
\Pr\big[Lz^{(a)}=v^{(a)}\text{ for all } a\big]\le\prod_l\eta_l(\nu_l).
```

Moreover, $\eta_l(1)\le\delta_l+(1-\delta_l)/|\mathcal{Y}|$, and if $\mathcal{Y}=K$ then $\eta_l(\nu)\le Q^{-\nu}+\delta_l$.

*Proof.* Let $L_l$ be the restriction of $L^{\oplus s}$ to the space of block $l$. We keep a list of independent vectors, which starts with one copy of each $`L\psi_{\iota}`$ in each repetition. We reveal the $G_l$ in turn, and each time exchange the block's vectors for columns of $L_lG_l$.

At step $l$, let $\pi$ send the $\nu_l$ vectors of block $l$ to a basis of $K^{\nu_l}$, and the rest of the current list to zero, and extend it linearly to the whole space. It depends only on earlier matrices, and $\pi L_l$ has rank $\nu_l$. Replace the block's vectors by $`\nu'_l=\mathrm{rk}\,\pi L_lG_l`$ columns of $L_lG_l$ whose images under $\pi$ are independent. The list stays independent.

Now fix all the matrices, and all entries of the $\xi_l$ outside the chosen columns. At most one value of the remaining entries solves the equations. So the probability is at most $`\mathbb{E}\prod|\mathcal{Y}|^{-\nu'_l}`$, and taking conditional expectations, last block first, gives the product.

The bound on $\eta_l(1)$ is immediate. For the last bound, $`Q^{\nu-\mathrm{rk}\,\pi G_l}`$ is the number of functionals on $K^{\nu}$ that vanish on the image of $\pi G_l$, and this number has mean at most $1+Q^{\nu}\delta_l$. ∎

Here are five kinds of challenge. All seeds are uniform and independent, and those called $\alpha$ are drawn from a set $\mathcal{A}$ in S2 and S3.

| | Challenge | Groups and blocks | Bound |
|-|-|-|-|
| S1 | Coefficients uniform in $\mathcal{Y}$ | One group, any $\kappa$ | $\mathsf{p}(\nu)=\vert\mathcal{Y}\vert^{-s\nu}$ |
| S2 | Powers | $\kappa$ blocks for each line and repetition | $\mathsf{p}(\nu)=\eta(1)^{s\nu}$, with $\delta=(w-1)/\vert\mathcal{A}\vert$ |
| S3 | Tensors, $\xi'\otimes\xi$ or $`\xi\bigotimes_{\iota\le j}(1,\alpha_{\iota})`$ | As in S2 | As in S2, with $\delta=1/\vert\mathcal{Y}\vert$ or $\delta=j/\vert\mathcal{A}\vert$ |
| S4 | $\xi\alpha^{i-1}$ in a field $K'\supseteq K$, mapped linearly onto the block's coefficients of $z_i$ | Any | $\eta(\nu)\le Q^{-\nu}+\delta$, with $\delta=(w-1)/\vert K'\vert$ |
| S5 | Any distribution whose nontrivial characters have bias at most $\delta'$ | One group | $\mathsf{p}(\nu)=Q^{-s\nu}+\delta'$ |

Each $\delta$ comes from counting roots. In S4, a nonzero functional has the form $v\mapsto\mathrm{Tr}\sum\pi_iv_i$, and it vanishes on all multiples of $(1,\alpha,\ldots,\alpha^{w-1})$ only if $\sum\pi_i\alpha^{i-1}=0$. The bound for S5 is Fourier inversion.

S4 comes closest to uniform multipliers. Take $s=1$, $e=\rho$ and a single *field block*, with $[K':K]=\rho$. Its two seeds take no more hash output than powers do, and yet $\mathsf{p}(\rho)=w/Q^{\rho}$, against $(w/Q)^{\rho}$. A larger $K'$ also serves short multipliers. The catch is arithmetic in a very large field, of 6,208 bits in the running example, where its best degree is $r=96$.

### Relations among the rows

Section 3 looked at the parity checks that no multiplier can affect. Here we look instead at the multipliers that pass, which we call *relations*. We raise their degree one step at a time, and ask how many new equations $\ell_d$ they must satisfy at degree $d$.

For a single row with no structure, nothing passes, and the $\ell_d$ are $1,1,1,\ldots$. For the row $1/D_0$ with $D_0$ quadratic, the multiples of $D_0$ pass, and the $\ell_d$ are $1,1,0,0,\ldots$. The lemma says that this is the general pattern. The numbers never rise, and if they reach zero, there is a common denominator whose degree is at most their sum.

**Lemma 5 (relations).** Let $V_1,\ldots,V_w:S\to\Omega^m$ and $k',e'\ge 1$. Put

```math
R_d=\{\psi\in\Omega[X]_{\le d}^w:\psi\cdot V\in C_{k'+d}(S)\},
```

and let $\nu$ be the codimension of $`R_{e'-1}`$. If $|S|\ge k'+e'+\nu$, there are integers $`\ell_0\ge\ldots\ge\ell_{e'-1}=\ell\ge 0`$ with the following properties.

- (i) For $`d<e'`$, the space $R_d$ has codimension $\ell_0+\ldots+\ell_d$. So $\nu\ge e'\ell$.
- (ii) If $`\ell_d=\ell_{d-1}`$, then $`R_d=R_{d-1}+XR_{d-1}`$.
- (iii) If $\ell=0$, then some square matrix $\Gamma$ with rows in $`R_{e'-1}`$ has $D=\det\Gamma\ne 0$, $\deg D\le\nu$ and $`DV_i\in C_{k'+\nu}(S)`$ for all $i$.
- (iv) For $j\ge 0$, the space $`R_{e'-1+j}`$ has codimension at most $\nu+j\ell$.

*Proof.* We first find a value $\theta$ at which the rows have no pole. Put $N'=k'+e'-1$ and $`\mathcal{W}=\Omega[X]_{<e'}^w\cdot V+C_{N'}(S)`$, so that $`\mathcal{W}/C_{N'}(S)`$ has dimension $\nu$. Call $\theta\in\Omega\setminus S$ *special* if $v/(X-\theta)\in\mathcal{W}$ for some nonzero $v\in\Omega^m$.

Such words for $\nu+1$ values $`\theta_{\iota}`$ would be independent modulo $`C_{N'}(S)`$. Indeed, a dependency, multiplied by $`\prod(X-\theta_{\iota})`$, has degree at most $`N'+\nu<|S|`$. It is therefore an identity, and setting $`X=\theta_{\iota}`$ shows that its coefficients are zero. So at most $\nu$ values are special, and we fix a $\theta\notin S$ that is not.

A relation that vanishes at $\theta$ can now be divided by $X-\theta$. Let $`d<e'`$ and $(X-\theta)\psi\in R_d$, say

```math
(X-\theta)\psi\cdot V=(X-\theta)P+v,\qquad\deg P<k'+d-1.
```

Then $v/(X-\theta)=\psi\cdot V-P$ lies in $\mathcal{W}$, so $v=0$ and $`\psi\in R_{d-1}`$.

Hence evaluation at $\theta$ maps $R_d$ onto a space $`\mathcal{E}_d\subseteq\Omega^w`$, with kernel $`(X-\theta)R_{d-1}`$. The $`\mathcal{E}_d`$ increase, because the $R_d$ do. Put $`\ell_d=w-\dim\mathcal{E}_d`$, and (i) and (ii) follow. For $d\ge e'$, the image and kernel still contain $`\mathcal{E}_{e'-1}`$ and $`(X-\theta)R_{d-1}`$, which gives (iv).

For (iii), take a basis of $\Omega^w$ that contains a basis of each $`\mathcal{E}_d`$. Lift its $i$-th vector to $`R_{d(i)}`$, with $d(i)$ as small as possible, and make that row $i$ of $\Gamma$. Then $\Gamma(\theta)$ is invertible. Exactly $\ell_d$ of the $d(i)$ exceed $d$, so they sum to $\nu$, which bounds $\deg D$. Finally, $`DV=\mathrm{adj}(\Gamma)\,\Gamma V`$, where column $i$ of the adjugate has degree at most $\nu-d(i)$, and entry $i$ of $\Gamma V$ lies in $`C_{k'+d(i)}(S)`$. ∎

### Proof of Theorem 1G

Words over $K$ have the same rank over $K$ and over $\Omega$, and a common denominator descends to $B$ as in Section 3. So we may work over $\Omega$ whenever that is convenient.

**Step 1 (sets of large spread).** Let $`\nu^{*}(S)`$ be the spread of the map $\psi\mapsto\psi\cdot U\bmod C_N(S)$, whose matrix is over $B$. A set $T$ is consistent exactly when its map sends each $z^{(a)}$ to $-U_0^{(a)}$. If $`\nu^{*}(T)\ge\rho`$, this has probability at most $\mathsf{p}(\rho)$. Lemma 1, applied to the words $`\psi_{\iota}\cdot U`$, and Markov's inequality then give the first term of $\epsilon_1$, as in Section 3. From now on, fix $S$ with $|S|\ge A$ and $`\nu^{*}(S)\le r`$.

**Step 2 (coprime splittings).** We turn the small spread into a small rank. By Rado's theorem, the largest number of independent vectors that can be drawn from distinct members of a list of subspaces is the minimum, over sublists, of the dimension of the sublist's sum plus the number of members left out.

List the image of each group $\gamma$, repeated $`\kappa d_{\gamma}`$ times. Some best sublist has all copies of a group or none. So

```math
\nu^{*}(S)=\nu_J+\kappa\bar{e}
```

for a set $J$ of groups whose image has dimension $\nu_J$, and whose own dimensions sum to $e'=e-\bar{e}$. This set is nonempty, because $\kappa e>r$. Its groups span $`Z\cdot K[X]_{<e'}`$, where $`Z=\prod_{\gamma\notin J}Z_{\gamma}`$ has degree $\bar{e}$.

Apply Lemma 5 to the rows $ZU_i$, with $k'=k+\bar{e}$, and suppose that $\ell=0$. Then $D=Z\det\Gamma$ has degree at most $\bar{e}+\nu_J\le r$, and numerators of degree below $k+r$. So it is a common denominator.

For uniqueness, write $Z\Gamma U=P''$ on $S$, with $`\deg P''<N`$, and let $D'U=P'$ for any common denominator $D'$. Then $Z\Gamma P'-D'P''$ has degree below $N+r$ and vanishes on $S$, so $P'/D'=(Z\Gamma)^{-1}P''$. This proves (b) when $\ell=0$. If $`r<e`$, then $`\nu_J<e'`$, which forces $\ell=0$.

**Step 3 (short multipliers with $\ell\ne 0$).** Now $\nu_J\le 2e'-2$, so $\ell=1$. Let $R_d(S)$ and $\nu$ be the relations and codimension of Lemma 5 for $U$, $k$ and $e$. We first show that the spread is all of $\nu$.

By (iv), the $\psi$ of degree below $e$ with $`Z\psi\cdot U\in C_{N+\bar{e}}(S)`$ have codimension at most $\nu_J+\bar{e}$. The words $V$ with $`ZV\in C_{N+\bar{e}}(S)`$ form a space of dimension at most $m(N+\bar{e})$, since a root of $Z$ in $S$ frees one value and forces one zero. That space contains $C_N(S)$, of dimension $mN$. Hence, by the bound on $\kappa$, or because $\bar{e}=0$ for one group,

```math
\nu\le\nu_J+(m+1)\bar{e}\le\nu^{*}(S)\le\nu.
```

So $\nu\le r$, and Lemma 5 gives numbers $\ell_d$ for $U$ itself. If $`\ell_{e-1}=0`$, we argue as in Step 2 with $Z=1$. Otherwise $`\ell_{e-1}=1`$, and we call $\omega=\nu-e$ the *type* of $S$. It satisfies $\omega\le r-e\le e-2$.

The numbers $\ell_d-1$ do not increase and sum to $\omega$, so $\ell_d=1$ for $d\ge\omega$. Thus $`R_{\omega}(S)`$ has codimension $2\omega+1$, and by (ii) it generates $`R_{e-1}(S)`$.

Small subsets already determine $`R_{\omega}(S)`$. By Lemma 1, at least $\binom{A-2\omega-1}{k+\omega}$ sets $T\subseteq S$ of size $k+3\omega+1\le A$ have $`R_{\omega}(T)=R_{\omega}(S)`$. So the sets of type $\omega$ give at most $\mathsf{b}(k+\omega,2\omega+1)$ different spaces $`R_{e-1}(S)`$, all fixed before $z$.

With zero offsets, $S$ is consistent exactly when every $z^{(a)}$ lies in $`R_{e-1}(S)`$. Since $`\nu^{*}(S)=\nu`$, this has probability at most $\mathsf{p}(e+\omega)$. That gives the sum in $\epsilon_1$.

**Step 4 (any splitting, with $`r<e`$).** Take a basis $(X_j)$ inside the groups. Suppose that $\rho$ of the words $`X_jV_{\lambda}`$ were independent modulo $C_N(S)$. Expanding their exterior product would give $\rho$ independent words $`X_jU_{i(j)}`$, and so $`\nu^{*}(S)\ge\rho`$. Hence these words have rank at most $`r<e`$, and Lemma 5(iii) for the single row $`V_{\lambda}`$ gives (a). For $A\ge k+3r$, Step 3 of Section 3 then gives (b), word for word. ∎

## 10. Prior work and Lean

### Prior work

**The test** is the linear check in Figure 3 of [Ligero](https://eprint.iacr.org/2022/1608), by Ames, Hazay, Ishai and Venkitasubramaniam. [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) also multiply rows by polynomials, to correct their degrees in STIR (Definition 4.11). Step 3 of Section 3 follows Ligero's Lemma 4.3.

**Polynomial challenges** as a proximity test are the idea of Polygero, by [Frigo and shelat](https://eprint.iacr.org/2026/2481). As here, each row gets an independent multiplier of low degree, the prover supplies the combination, the proof is by counting, and Lean checks it. They build on it a recursive proof system in Ligero's style, beyond unique decoding. [Chiesa, Weissenberg, Yogev and Zheng](https://arxiv.org/abs/2611.15128) show that degree one already gives mutual correlated agreement down to the Johnson bound, in any field, with error $O(1/Q+n^2/Q^2)$ and a loss of one position (Theorem 1.1). In their account, Polygero gives this notion with error $O(1/Q)$ and a loss of up to $r$ positions, at degree $r=\Omega(n/\log Q)$. These results, like those of Ligero and STIR, conclude that the rows agree with codewords, which cannot be had with an error below $1/Q$: a row $1/D_0$ with $\deg D_0=1$ passes everywhere with that probability (our Section 6). Theorem 1 concludes less, that the rows are fractions, and in exchange has error $Q^{-(r+1)}$ times a count of sets. That is what lets a field of $2^{64}$ elements give 128 bits at a threshold below $2k$. [Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/outer-proof.md#fold-error-at-the-johnson-bound) joins a multiplier of degree one with five out-of-domain samples, for folds whose result is only committed, and proves an error of about $3.5/Q$ at the Johnson bound.

**The union bound** for scalars and a response in the clear, our case $r=0$, appears in Theorem 2 of [Baum et al.](https://eprint.iacr.org/2023/996) on VOLE-in-the-head, and in Theorem 1 of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573) on threshold computation in the head. The same two authors' [SmallWood](https://eprint.iacr.org/2025/1085) is the closest work to ours. Its Theorem 1 allows offsets and any distribution of scalars, and its Theorems 3, 5 and 9 are the counterparts at $r=0$ of our direct test, our commitment and our Theorem 5. In [CAPSS](https://eprint.iacr.org/2025/061), they take the scalars as powers of one random value per repetition (their Section 4.4). [Jo](https://eprint.iacr.org/2026/1432) has the ratio of binomials, in a bound on mutual correlated agreement (Theorem 4.2).

**Fractions** are familiar from proofs over the integers. For their range proof Sharp, [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153) prove the analogue of conclusion (b) at $k+3r$ points, for one modulus and uniform challenges (Theorem 3.3). Extracted fractions also appear in Dew, by [Arun et al.](https://eprint.iacr.org/2022/419), and in the dot-product proofs of [Bitansky et al.](https://eprint.iacr.org/2024/1138) More recent examples are Zinc, by [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316), Zinc+, by [Abdugafarov et al.](https://eprint.iacr.org/2026/855), and LaBinius, by [Osadnik and Seiler](https://eprint.iacr.org/2026/2103).

**Our tools** have precedents too. Parts of Theorem 3 appear in Ligero, in Zinc+, and in Aurora, by [Ben-Sasson et al.](https://eprint.iacr.org/2018/828) The theorem's random $\zeta$ amounts to reducing modulo a random irreducible polynomial, which [Bois, Cascudo, Fiore and Kim](https://eprint.iacr.org/2020/1526) use as a hash (their Theorem 3). With one coordinate, S4 is the small-bias set of [Alon, Goldreich, Håstad and Peralta](https://doi.org/10.1002/rsa.3240030308), in the form of Lemma 2.5 of [Ben-Sasson et al.](https://eprint.iacr.org/2016/324) Lemmas 1, 2 and 5 are related to classical results on counting the bases of a matroid, on Hankel matrices and on partial realization.

**Beyond the Johnson bound,** other work takes on the harder case in which the response is only committed. In characteristic above $k$, [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) approach $\sqrt{kn/2}$ at low rates (Theorem 1.1), and reach $k$ plus any fixed fraction of $n$ (Theorem 1.2). Over prime fields, [Jeronimo](https://eccc.weizmann.ac.il/report/2026/169/) proves mutual correlated agreement as far. In the other direction, [Diamond and Gruen](https://eprint.iacr.org/2025/2010) and [Crites and Stewart](https://eprint.iacr.org/2025/2046) refute conjectured proximity gaps for agreement close to $k$. Over binary fields, [Dao, Kominers, Thaler and Zheng](https://eccc.weizmann.ac.il/report/2026/237/) show that gaps for scalars can fail just beyond the Johnson bound, at rate 1/4 on additive domains that fill a constant fraction of their field, which supports our choice of baseline. All these counterexamples are consistent with Theorem 1, which allows fractions, and whose error pays for the number of sets of points.

### Lean

[The Lean development](../../lean/short-proofs/reed-solomon-polynomial-multipliers/README.md) checks Theorem 1 (`basic_uniform_form`, `basic_powers_form`), Theorems 1G and 2 to 5, the five lemmas, the bounds S1 to S5, and each variant of Appendix B on its own, the last clause of variant 7 for an extractor that reads the whole domain. It has the three methods of Section 5, and the running example's commitment with its numbers. It also has the examples of Section 6, mostly as lower bounds, with $B=K$ for those on the test. For cheaper seeds it shows only that (b) fails (`tight_unscaled`, `tight_frobenius`, `tight_shifts`). Probabilities are rational, and running time is not modeled. Theorem 5 is proved for any hash format that meets the grinding bound, and every protocol has one that grinds hardly more than it must (`format_ground`, `format_success`).

For the running example's commitment, Lean fixes a format with 256-bit labels, which grinds 7 bits for $\zeta$, and 20.4 for the points because it reads them from a whole number of bits. It proves the bound $\mathcal{Q}/2^{128}+3\mathcal{Q}^2/2^{257}$ for extraction (`example_noninteractive`), and for opening one root, with the same seeds and response, to two values at a point (`example_binding`). An honest prover commits to the polynomial's rows and responds with their combination, the extractor returns that polynomial, and every true value opens (`example_commitment_complete`). Fields and sets of the example's sizes meet all the hypotheses (`example_witness`). If the verifier drops any one of its four checks, Lean shows that this extractor no longer meets the example's round errors.

The level of Section 8 is modeled by hand, with its final sumchecks, and carried through Theorem 5 (`familyLast`, `familyLast_final`, `familyLast_noninteractive`). The model assumes that $h\in\mathcal{C}$ is a linear equation fixed before $h$, and that the scheme is knowledge sound when it sends the array in the clear. Lean proves neither for a program, and the first does not hold for a verifier inside a circuit.

[A second development](../systems/trusting-proximity-bound.md) restates the implemented form of Theorem 1(b) as a count of seeds, using only Mathlib's definitions (`plain_power_bound`, and `mathlib_power_bound` with the uniqueness of the fractions). It also writes out three interactive verifiers, from the oracle onward, at the sizes of our proof systems. For four wallet proofs it proves knowledge soundness, if $\Pi_0$ is sound for fixed arrays (`leaf_built`). For four last levels of folding proofs it extracts a valid combined row of the previous level, for any linear layout of that row in the array, under conditions on that level's batching and queries (`recursive_ends_tower`). It does the same for 19 more, whose points are numbers reduced modulo $n$ (`seal_rows`, `seal_valid`).

Lean shows that the hypotheses can be met at each size, but only by toy inner protocols or layouts (`leaf_built_closed`, `four_closed`, `seal_closed`). These models leave out grinding, hashing and missing columns, and take the prover's hints to be correct.

We also [test the lemmas, theorems and examples](../../code/short-proofs/reed-solomon-polynomial-multipliers/README.md) over small fields.

## Appendix A. The non-interactive argument

We make the IOP of Theorem 2 non-interactive in the usual way, that of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). The table goes in one Merkle tree, and each challenge comes from hashing the transcript so far. An attacker can then retry any round, at one query to the random oracle for each try. So it should succeed with about the largest round error times its number of queries, unless it finds a collision. In this appendix, a *query* is always one to the random oracle.

Fix the parameters independently of the random oracle: fields, domain, strata, degrees, bases, $\Pi$ and grinding. The relation being proved must not call the random oracle. Each answer consists of a *label* of $\mathsf{L}$ bits and as many further bits as we need. Each input can be read in only one way, as a query with one of four tags.

| Tag | Input |
|-|-|
| leaf | A column |
| node | A depth and two labels |
| init | The parameters |
| chain | A round number $i$, the previous label, a message and a nonce |

The labels inside a query are its *pointers*. The first message is the Merkle root, which is also a pointer. The statement is sent with $g$ or earlier.

The answer to the chain query of round $i$ decodes either to failure or, with probability at most $`2^{-\mathsf{g}_i}`$, to a challenge with the verifier's distribution. This models $`\mathsf{g}_i`$ bits of grinding, as in Section 3 of [Bloemen et al.](https://eprint.iacr.org/2026/2141) The verifier recomputes the chain, starting from the one init query, and the Merkle paths, in a tree of fixed shape.

**Theorem 5 (non-interactive argument).** Under the hypotheses of Theorem 2, let the attacker and the verifier together make $\mathcal{Q}$ classical queries, and give the extractor the proof and the list of these queries and their answers. The probability that the verifier accepts and the extractor finds no witness is at most

```math
\mathcal{Q}\max_i2^{-\mathsf{g}_i}\epsilon_i+3\mathcal{Q}^2/2^{\mathsf{L}+1},
```

where the last $\epsilon_i$ is $q(\Theta)$.

*Proof.* A *clash* is a new query whose label equals the label or a pointer of an earlier query. Each earlier query offers at most three targets, which gives the second term.

Until there is a clash, a root and a list of queries define a table. We descend from the root through queries of the expected tag and depth, and put a zero column wherever the descent or the parsing fails.

Call a well-formed chain query of round 1 *rooted* if its previous label is that of the init query, asked earlier. Call one of round $i>1$ rooted if its previous label is that of an earlier rooted query of round $i-1$ whose answer decodes. A rooted query defines a prefix of a transcript, whose table we read at the time of the query's ancestor in round 1.

Theorem 2 gives bad sets for all rounds but the last. There, let the bad set be the accepted tuples of points if their probability is at most $q(\Theta)$, and empty otherwise. A rooted query's prefix is fixed before its answer is drawn, so the first term bounds the probability that some rooted query decodes into its bad set.

Suppose that neither event happens, and that the verifier accepts. Since there is no clash, a query whose label is a pointer of another was asked first. So the verifier's chain queries are rooted, and its leaf and node queries were asked before round 1. The opened columns are therefore those of the prefix. No challenge is bad, and Theorem 2 gives a witness. ∎

Let $\epsilon$ be the largest round error, grinding included. With 256-bit labels, [we compute](../../code/short-proofs/reed-solomon-polynomial-multipliers/query_bounds.py) that the bound reaches 1/2 at $\mathcal{Q}=2^{126.42}$ for $\epsilon=2^{-128}$, and at $2^{127.16}$ for $\epsilon=2^{-132}$. The second term alone reaches 1/2 at $2^{127.21}$, so smaller round errors gain almost nothing more until the labels grow.

The same proof serves any IOP that has bad sets and sends at most one Merkle root per message, if we read each table at the query that carries its root. Lean has this in full, as `noninteractive_trees`. Several roots, as in variant 7 of Appendix B, can go in successive messages with empty challenges. Such rounds have no bad set, and add one chain query each.

The two events in the proof do not single out one proof. So the bound also holds for the probability that any of many accepted proofs with the same parameters has no extracted witness, if $\mathcal{Q}$ counts every verification, and Lean states it in this form. An attacker who sees honest proofs is covered if we count their provers as part of it, so that their queries, grinding included, are listed and add to $\mathcal{Q}$. The theorem says nothing about an attacker who sees simulated proofs.

Bounds of this shape are standard: see Theorem 3.15 of [Block et al.](https://eprint.iacr.org/2023/1071) and Theorem B.4 of [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753). [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove a bound against quantum attackers (Theorem 8.6). Theorem 1(b) of [our quantum analysis](../quantum-proofs/depth-bounded-quantum-soundness.md) gives one too, $6\mathcal{Q}^2\epsilon+6.02\mathcal{Q}^3/2^{\mathsf{L}}+2\mathcal{Q}/2^{\mathsf{L}}$. With 256-bit labels it reaches 1/2 at $2^{62.2}$ queries for $\epsilon=2^{-128}$ and at $2^{64.2}$ for $\epsilon=2^{-132}$, and it reaches 1 half a bit later. It does not cover our format as it stands, because it asks that every input name its position in the tree, and that the statement come with the first message.

## Appendix B. Variants

Our proof systems depart from Section 4 in small ways. The proofs tolerate nine such departures, each on its own.

**Variant 1 (strata).** The verifier may draw $t_j$ distinct points from stratum $j$. Then $q(\Theta)$ is the maximum of $\prod_j\binom{\Theta_j}{t_j}/\binom{n_j}{t_j}$, over all $\Theta_j\le n_j$ with $\sum\Theta_j\le\Theta$.

**Variant 2 (scalars).** Let $r=0$ and $e=1$. Any $k$ points can be interpolated, so conclusion (b) holds on them for free. A threshold of $A=k+1$ therefore counts as $k$ in the formula for $\Theta$, which allows $\Theta=k-1$. Here we may also drop the seed $\xi$. The *unscaled* powers $z_i=\alpha^i$, with $\alpha$ uniform in $\mathcal{A}$, give $\mathsf{p}(1)=(w/|\mathcal{A}|)^s$.

**Variant 3 (partial tests).** A final equation $E$ may be tested at only some of the points. The last round's error is then the largest of $q(A-1)$ and, for each $E$, the probability that its own points fall in a fixed set of $`\deg^{*}E`$ points. If the fractions fail $E$, only that many points of $S(g)$ pass it.

**Variant 4 (erasures and errors).** If the extractor lacks some columns, it fills them with zeros and takes $\mathcal{D}'$ to be the rest. It can also work from $j$ wrong columns and $k+2r+j$ true ones in $S(g)$, by solving with $r+j$ in place of $r$. The extra degree lets $D$ vanish at the wrong columns, and cross-multiplying on the true ones shows that every solution gives $\varphi$.

**Variant 5 (packed rows).** The first test may run on rows $`\sum_a\theta_aU_{i,a}`$ over a field $L$ with $B\subseteq L\subseteq K$, for a basis $(\theta_a)$ of $L$ over $B$. The extractor solves over $L$, and multiplies through by the conjugates of $D$ to get a denominator over $B$. So the rows $`U_{i,a}`$ are fractions over $B$, and the later rounds use $[L:B]\,r$ in place of $r$.

**Variant 6 (candidate columns).** A point may carry several candidate columns, fixed before $z$, and the prover may open any of them. With $`n^{*}`$ candidates in all, each $\binom{n}{j}$ in $\epsilon_1$ becomes the number of ways to choose $j$ points and a candidate at each, which is at most $`(n^{*}/n)^j\binom{n}{j}`$. In a case of Theorem 1(b), one tuple of fractions then serves every choice of candidates that agrees with $g$ on a set of $A$ points. The proof is in Lean (`variant_candidates`).

**Variant 7 (several provers).** Let $`r<e`$, and let each of $m$ provers hold one coordinate of the rows. The challenge $z$ comes after all their oracles, and any subset of them may respond. Theorem 1, for each prover separately, has error $m\epsilon_1$. In a case of Theorem 1(b), one denominator for all who respond, on their common agreement set, has error $`\sum_{j=1}^{\rho}\binom{m}{j}\epsilon_1`$. The sum stops at $\rho$ because the lack of a denominator shows in one nonzero minor of size $\rho$, which involves at most $\rho$ provers.

If each prover has its own final equation and may drop out later, every later round pays a factor $m$ as well. An equation may also span provers with different denominators. The extractor then solves prover by prover and multiplies the denominators. So the round of $z$ has error $m\epsilon_1$, in a case of Theorem 1(b). The threshold $A$ and $\epsilon_1$ keep $r$, while $\mathrm{Fr}$, the cleared degree and the errors of $\Pi$ use $mr$.

**Variant 8 (conclusion (a) alone).** For the direct test of Section 5.1, conclusion (a) is enough to give $\Theta=A-1$, provided that $\Pi_0$ also has bad sets against $\langle y,v\rangle=0$ for each nonzero $v\in B^w$.

To see this, take the span of the $\lambda$ for which $`V_{\lambda}`$ fits on $A$ points of $S(g)$. It is a sum of solution spaces of linear systems over $B$. On this span, $`\varphi_{\lambda}`$ is a polynomial of degree below $k$, and is linear in $\lambda$. We prove that by adding one such $\lambda$ at a time, and comparing on $A-r\ge k+r$ points.

If the span is a proper subspace, take $v\in B^w$ orthogonal to it. Outside the bad sets for $v$, the weights $y$ miss the span, so no $h$ passes $A$ points. If the span is everything, the extractor decodes row by row.

**Variant 9 (early challenge).** A round can be saved by drawing the first challenge of $\Pi$ together with $z$, once the statement and the earlier messages of $\Pi$ are fixed. The response has not yet singled out $\varphi$, so we pay for a list. The round has error $\epsilon_1+\mathcal{L}\epsilon_2$, where $\mathcal{L}$ is the number of tuples $\varphi$ that match $U$ on $A$ points.

To bound $\mathcal{L}$, let $A>k^{+}=k+2r-1$. The sets of points for two such tuples share at most $k^{+}$ points, so Johnson's argument gives

```math
\mathcal{L}(A^2-nk^{+})\le n(A-k^{+}).
```

If $A$ is too small for this to help, we count only the sets that contain $j$ fixed points. That costs a factor $\binom{n}{j}/\binom{A}{j}$, and lowers $n$, $A$ and $k^{+}$ by $j$. At $j=k+2r$, at most one set is left.

**Combinations.** Variant 1 only computes $q$, so it combines with all the others. Variant 7, with one $h$ for each prover, combines with variant 8 and with Theorem 4: after $g$, fix one prover who has no witness. The proof of variant 6 does not allow the merging challenge of Section 4, since the prover would pick among its candidates after seeing it.

## Appendix C. Families

The proof systems in these notes that send such a response fall into twelve families, by how they draw the challenge and what they do with the fractions. Most use one of the three methods of Section 5. Those listed under Section 4 argue about fractions in their own inner protocols.

| Family | Challenge | Analysis | Examples |
|-|-|-|-|
| 1. One oracle | Powers, uniform or tensors | Section 5.2 | [Seeded multipliers](seeded-polynomial-pin.md) |
| 2. Last level of folding | Powers | Section 5.2 | The [cell](../systems/cell-design.md), [sealed-cell](../systems/sealed-cell-design.md) and [hash-node](../systems/hash-node-design.md) designs; [a proof that verifies its own kind](../recursion/self-verifying-proof-format.md) |
| 3. Several responses | Uniform | Section 5.2 | [A short batch proof](short-batch-proof.md) |
| 4. Direct test | Powers or uniform | Section 5.1 | [A proof of a hidden signature](../signing/product-lane-signature-proof.md) |
| 5. Provers who share $z$ | Powers or uniform | Section 5.1 | [Notes with no hash in any circuit](../systems/feed-forward-notes.md) |
| 6. The same, with (a) alone | Powers or uniform | Section 7, with variant 8 of Appendix B | [Batch proofs across wallets](../recursion/shared-challenge-batch-proofs.md) |
| 7. Short multipliers | Uniform | Section 5.3 | [Ligero with polynomial challenges](ligero-polynomial-challenges.md) |
| 8. Fractions kept | Powers | Section 4 | [Batching across provers](../recursion/cross-prover-batching.md) |
| 9. Early challenge | Powers | Section 4, with variant 9 of Appendix B | [A proof with three challenges](release-absorb-proofs.md) (Part A) |
| 10. Blocks | S4 or S5 | Section 5.2 or 4 | Families 3 and 8 with these challenges, and the same later rounds |
| 11. Scalars, $r=0$ | Unscaled powers | Section 5.1 | [Proofs made on a signing device](../signing/seed-device-proofs.md); [a proof of one hash call](../signing/one-call-device-signatures.md) |
| 12. Quotients | $1/(X-\theta)$ | [The projected-quotient test](projected-quotient-testing.md) | [A standalone wallet proof](standalone-leaf-proof.md) |

We sample families 1 to 11 with [906 parameter sets](../../code/short-proofs/reed-solomon-polynomial-multipliers/parameter_sets.jsonl), of which 900 are distinct. A set is one choice of sizes, queries and grinding for one use of the test, with a target in bits. The targets run from about 100 to 256 bits, and most are 128 or 132.

For each, [we compute](../../code/short-proofs/reed-solomon-polynomial-multipliers/round_errors.py) the errors in the rounds of $z$, of $\zeta$ and of the points, in exact arithmetic. The factors for grinding, rejection and union bounds are inputs to this calculation. So, for some sets, are the bound on the challenge and the error in the round of $\zeta$. The extra bad sets of Section 5.3 are not counted.

In these three rounds, every set meets its target, nine of them with the help of Theorem 4 or of variants 1 and 2. Lean repeats the arithmetic, round by round, on [the same sets](../../code/short-proofs/reed-solomon-polynomial-multipliers/lean_rows.py) (`shapes_hold`). A figure is proved only where the theorems cover the protocol, which in families 3 to 11 they do not always do (Section 8).

In the 396 sets of family 2, $\Theta$ lies between $1.31k$ and $4.16k$. Their last round has 128 to 150 bits, against 77 to 90 by the Johnson bound alone, and the attack of Section 6 costs 5.1 to 13.5 bits more than our figure. [The script's output](../../code/short-proofs/reed-solomon-polynomial-multipliers/round_errors.out) ends with such ranges for each of the eleven families. Family 9 stands out. It pays for a list, and most of its sets put $\Theta$ above $\sqrt{kn}$, so there the Johnson figure can be the higher one.
