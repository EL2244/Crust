# Testing Reed–Solomon rows with projected quotients

In a [hash-based proof](../../06-short-proofs.md), the prover commits to a table whose rows are Reed–Solomon codewords: polynomials of degree below $k$, evaluated at $n$ points. The verifier opens a few random columns, and these with their Merkle paths are often most of the proof. If a cheater can make fewer than $A$ columns pass, each one opened is worth about $\log_2(n/A)$ bits. The usual analyses need this *threshold* $A$ to be at least the Johnson bound $\sqrt{nk}$, above which only a few codewords can agree with a given row. The proximity gap of [Ben-Sasson, Carmon, Ishai, Kopparty and Saraf](https://eprint.iacr.org/2020/654) (Theorem 1.2) holds up to that bound. How much lower can it go?

At low *rates* $k/n$, our parameters bring it to between $1.3k$ and $2.6k$ with no conjecture, and a column is worth nearly twice as much. That far down, our bound on the list of things that the prover might have meant is exponential in $k$. We pay for that list once. The prover evaluates a random combination of its rows at a random point of a huge extension field, and this one long answer singles out a member of the list. Checking the answer means testing a quotient with values in the huge field, which would be far too long to send. So the prover sends only a random *projection* of it to the small field. We call this the *projected-quotient test*.

The price is that we extract fractions $P/D$, with a denominator of very small degree, rather than polynomials. Others have extracted fractions before, and section 10 of [our page on polynomial multipliers](reed-solomon-polynomial-multipliers.md) describes that work. The protocol that uses the commitment must be sound for fractions, and section 4 below shows how to arrange that when it ends in a linear claim, as a sumcheck does. Its rounds then pay nothing for the list. In our running example, 13 columns do the work of 24, and we compute 21 kB for a commitment with one opening.

## 1. The idea and the main theorem

### One row

Let $B$ be a small field of $Q$ elements, say $Q=2^{32}$, whose elements we call *symbols*. The prover commits to a row $U$ on $n$ points of $B$, which honestly holds the values of a polynomial $f$ of degree below $k$. As in the out-of-domain sampling of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), the verifier draws a point $\xi$ that generates an extension $K$ of degree $e$, and the prover answers $v=f(\xi)$. If row and answer are honest, the *quotient word* $(U(x)-v)/(x-\xi)$ is a polynomial in $x$ of degree below $k-1$.

Our $e$ is in the hundreds, because $\xi$ has to tell apart the members of an exponentially long list. With $k=414$ and $e=354$, the quotient's coefficients would take 585 kB. But a word with values in $K$ is just $e$ words with values in $B$, one for each coordinate. The verifier draws a random combination of the coordinates, and the prover sends that one polynomial, in 1.7 kB. The verifier then compares it with the committed row at a few random points.

Why should one combination be enough? Fix a set $S$ of $A$ points, and count how many coordinates of the quotient word are linearly independent on $S$, modulo polynomials of degree below $k-1$. Call this number $\nu$ the *cost* of $S$. A random combination has low degree on $S$ with probability exactly $Q^{-\nu}$, and $s$ independent ones all do with probability $Q^{-s\nu}$. Four cases show how the cost behaves.

- An honest row with its true answer has cost 0.
- Change the row at one point of $S$. Every coordinate is now wrong at that point alone, so the cost is 1.
- Keep the row and change the answer. The error is a multiple of $1/(x-\xi)$, whose coordinates are as independent as they can be. The cost is $\min(e,A-k+1)$, which is 316 in the example below.
- Take as the row a fraction $P/(X-\theta)$, with $\deg P\le k$ and a pole $\theta\in B$ outside $S$, and answer with its true value. Every coordinate is a low-degree polynomial plus a multiple of $1/(x-\theta)$, so the cost is again 1.

The last row agrees with no polynomial of degree below $k$ on more than $k$ points of $S$. Yet it passes with probability $Q^{-s}$, which for one or two combinations is far too large to neglect. That is why we extract fractions.

The proof shows that these cases are nearly the whole story. Sets whose cost exceeds a *cutoff* $r$ pass so rarely that we can afford a union bound over them. A cheaper set is explained by pairs $(D,P)$ with $DU=P$ on $S$ and $P(\xi)=D(\xi)v$. If they are all multiples of one fraction, each of its poles and each point that it misses adds to the cost. Otherwise two different fractions take the same value at $\xi$, and such collisions are rare. Two fractions that could each pass with the same $v$, on different sets, collide there too. So the error in drawing $\xi$ carries the square of a list size, in which each fraction is weighted by how likely it is to pass.

### Many rows and a final claim

The full protocol has $w$ rows, and uses the same projection to check a second claim about them.

1. The prover commits to rows $U_1,\ldots,U_w$, honestly the values of $f_1,\ldots,f_w$.
2. The verifier draws the *sample*: the point $\xi$ and coefficients $\psi_i\in K$. The prover's *answer* is $v=\sum\psi_if_i(\xi)$.
3. The two run an *inner protocol*, which proves something about the $f_i$ without opening a column. It ends in a *final claim*, that $`\sum\psi'_if_i=v'`$ modulo a polynomial $M'$. This claim has a quotient word too, with $X$ modulo $M'$ in place of $\xi$.
4. The verifier draws the projection $\gamma$, a linear map that takes a value of each quotient word to $s$ symbols. The prover's *response* $g$ is the projection of the quotients, which is $s$ polynomials of degree below $k-1$.
5. The verifier opens the columns at a few random *query points*, and checks $g$ against them.

The theorem says that the answer *names* a fraction: once $v$ is sent, and before the inner protocol starts, at most one fraction remains with which the prover can expect to pass.

**Main theorem (Theorem 1 with $s=2$).** Fix a domain $\mathcal{D}\subseteq B$ of $n\ge 2A$ points, where $|B|=Q$, and any rows $U:\mathcal{D}\to B^w$. Let $[K:B]=e$, $k,c'\ge 2$ and $\epsilon>0$, and fix a cutoff $r\ge 1$ with $A>k+r$ and $e>r$. Put $\mathsf{b}(\nu)=\binom{n}{k-1+\nu}/\binom{A-\nu}{k-1}$. Draw $\xi$ from $`K^{\circ}=\{\xi:B(\xi)=K\}`$ and $\psi$ from $K^w$ uniformly. Except with probability

```math
\frac{k+2r}{|K^{\circ}|}\Big(\frac{7(r+1)}{\epsilon}\binom{n}{k}\Big/\binom{A}{k}\Big)^2+\frac{2(r+1)\,\mathsf{b}(r+2)}{\epsilon\,Q^e},
```

each $v\in K$ names at most one fraction $P/D$, with $P\in B[X]^w$, in the following sense. Take any monic $M'$ over $B$ whose irreducible factors have degree at least $c'$, and any $\psi',v'$ over $B[X]/M'$. Draw a uniform linear map $\gamma$ into $B^2$. Except with probability $Q^{-2r-2}\mathsf{b}(r+1)+2\epsilon+1.3Q^{-2c'}$ over $\gamma$, whenever polynomials of degree below $k-1$ equal

```math
\gamma\Big(\frac{\sum\psi_iU_i(x)-v}{x-\xi},\ \frac{\sum\psi'_iU_i(x)-v'}{x-X}\Big)
```

at $A$ points $x$, linear algebra on those points finds the named $P/D$. It equals $U$ on at least $A-r$ of them, it has $`\deg D<c'`$ and $`\deg P<k-1+c'`$, and it satisfies the final claim: $`\sum\psi'_iP_i=Dv'`$.

The ratio $\binom{n}{k}/\binom{A}{k}$ plays the part of the list size. The bound asks for an answer with a little more than twice as many bits as this number, and the inner protocol pays nothing for it. This theorem and Theorem 1 are proved in Lean (section 10).

### A running example

Take $w=211$ rows of 32-bit symbols, with $k=414$ and $n=230{,}685$, and ask for error $2^{-128}$ per round. We open them with the polynomial commitment of section 4 (at $\mu=18$, $c'=4$ and $r_0=3$ in its notation). *Grinding*, a proof of work before a challenge, supplies 5 of the 128 bits in the inner round, 3 at the projection and 20 at the queries.

The Johnson bound would ask for $A\approx 9{,}770$. A query would be worth 4.6 bits, and we would need 24. At $A=729$ it is worth 8.3 bits, and 13 suffice. Their columns take 17.6 kB, allowing 16 hashes of 32 bytes for each path. The ratio that stands for the list size is about $2^{3653}$. [We compute](../../code/short-proofs/projected-quotient-testing/example_rows.py) the following sizes, leaving out roots and nonces:

| Bound | Projections $s$ | Cutoff $r$ | Sample | Symbols in $v$ | Proof, bytes | Randomness in the sample, kB |
| --- | --: | --: | --- | --: | --: | --: |
| Main theorem | 2 | 70 | one long, $\psi$ uniform | 242 | 22,540 | 205 |
| Theorem 1 | 1 | 174 | one long, $\psi_i=\alpha^{i-1}$ | 354 | 21,336 | 2.8 |
| Theorems 1G and 4 | 1 | 174 | 73 short, of degree 4 | 292 | 21,088 | 2.3 |

Dropping to one projection lengthens the answer, but it halves the response, which saves more. The last line replaces the one *long sample* by many *short samples* from a 128-bit field (sections 5 and 6). That saves only 248 bytes. What it buys is easier arithmetic, with about 0.2 million products in the 128-bit field for the verifier, in place of products in an extension of degree 354. In the terms of section 5, these 73 samples are unpacked classes with $`\bar{\epsilon}=\mathrm{pr}_0`$, and without Theorem 4 it would take 95. Packed rows, as in section 9, need 78 (one set) or 82 (classes).

Section 9 evaluates the bounds on 191 further parameter sets. Their symbols have 16 to 32 bits, the rate runs from $2^{-6}$ to $2^{-18}$, the threshold from $1.3k$ to $2.6k$, and the answer from $0.4k$ to $1.8k$ symbols. Each range is taken separately.

### Comparison with polynomial multipliers

Our [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) also goes below the Johnson bound by extracting fractions. It sends a response of more than $k$ symbols before the inner protocol, and another after it. Here only the answer comes before, and in this example it is shorter.

![Bytes of the clear messages in the running example, for two forms of each test](figures/projected-quotient-testing-1.svg)

*The messages of one commitment and opening. Section 4 explains $h$ and $v'$. In the polynomial-multiplier test, $g$ and $g_2$ are the two responses.*

With multipliers made from powers of random seeds, the form of its own running example, that test takes 24.0 kB here. Its theorems allow a better form, which needs a fourteenth query unless we grind one more bit. Against that form we save 5 to 12%, either [at the example's $k$](../../code/short-proofs/projected-quotient-testing/example_bytes.py) or [at the best $k$ that we found](../../code/short-proofs/projected-quotient-testing/example_best.py) for each test at the same rate and data size:

| | Bits ground at the queries | Polynomial multipliers (better form), kB | Projected quotients, kB |
| --- | --: | --: | --: |
| $k=414$ | 20 | 23.3 | 21.1 |
| $k=414$ | 21 | 22.0 | 20.9 |
| Best $k$ | 20 | 21.2 | 18.6 |
| Best $k$ | 21 | 20.3 | 18.4 |

The gap can be smaller: the first script also tries a parameter set with 24-bit symbols, which has 14.7 against 14.3 kB. In exchange we have one more round, and our extractor must wait for the prover's last message.

### Limits

The rates are low. In either test, the running example encodes 349 kB of data as a table of 195 MB, and we have counted bytes rather than the prover's work. One table is tested, and the commitment binds nothing until $v$ is sent.

The results concern soundness alone, with answers and responses in the clear, and we prove no hiding. The non-interactive form covers classical attackers, since its extractor reads the list of random-oracle queries.

For $T$ quantum queries, Theorem 1(b) of [the page on depth-bounded attackers](../quantum-proofs/depth-bounded-quantum-soundness.md) takes bad sets of the same kind. Its term for them is $6T^2\epsilon$, which reaches 1/2 at $T=2^{62.2}$ for 128 bits per round. It has its own format, with hash inputs tagged by position and the statement in the first message, so it covers neither sorted trees nor a claim chosen after $v$. To approach $2^{128}$ queries it needs hashes of about 384 bits and an error of about $2^{-256}$ per round. At the same $A$ and grinding, the running example would then [open 29 columns](../../code/short-proofs/projected-quotient-testing/hashed_example.py) in place of 13. It would also need a larger field $F$ in section 4: with 128 bits, our bounds give the fold 123.3 bits before grinding and, for $s=1$, the projection at most 128.

The shortest block proofs in these notes are stacks of proofs, in which each but the last sends only hashes of its messages. The theorems here cover each of them only as an oracle proof with its messages in the clear. [The page on such stacks](recursive-backend-block-proof.md) takes the step to hashed messages at the price of one heuristic step for each proof that hashes them (its Theorem 5), and states what it assumes of the hash. Some of those proofs also order the siblings in a Merkle tree by hash value, so that a leaf is not bound to a position (section 5), or expand challenges from seeds shorter than a hash (section 9). We analyze both with an idealized hash, in formats chosen for the proof. For short seeds the analysis bounds a round of the oracle proof, and neither it nor that Theorem 5 covers a seeded proof that hashes its messages.

## 2. The test and the basic theorem

The field $B$ has $Q$ elements, and the domain $\mathcal{D}\subseteq B$ has $n$ points. Fix $k\ge 2$ and $w,s\ge 1$, a cutoff $r\ge 0$ and a threshold $A\ge k+r$. Fix also a bound $r_0\ge 0$ on the degree of the extracted denominator, an integer $c'\ge 2$, and reals $\epsilon',\epsilon''>0$ that trade the error of the sample against that of the projection. Put

```math
d=k-1,\qquad\rho=r+1,\qquad\bar{A}=A-d,\qquad\mathsf{b}(\nu)=\binom{n}{d+\nu}\Big/\binom{A-\nu}{d},\qquad Z_S=\prod_{x\in S}(X-x).
```

The rows $U=(U_1,\ldots,U_w):\mathcal{D}\to B^w$ are arbitrary, and are fixed first. The letters $a,j,l,t,\nu,\iota,\eta$ stand for nonnegative integers and $\theta$ for a field element, with meanings local to each argument.

### Claims

The answer lies in a field, and the final claim in a ring $B[X]/M'$. To treat them alike, call a *module* a finite-dimensional $B$-space $\mathcal{R}$ on which $X$, and hence $B[X]$, acts linearly. On the field $K=B(\xi)$, it acts as multiplication by $\xi$.

A module has *gap* $c\ge 2$ if all irreducible factors of the minimal polynomial of $X$ have degree at least $c$. Then $x-X$ is invertible for every $x\in B$. The *order* $`\mathrm{ord}\,v`$ of an element is the least degree of a monic $G$ with $Gv=0$, and it will measure the cost of being wrong by $v$. It is 0 for $v=0$ and at least $c$ otherwise, and $`\mathrm{ord}(f_1v_1+f_2v_2)\le\mathrm{ord}\,v_1+\mathrm{ord}\,v_2`$ for any polynomials $f_1,f_2$.

For $\psi\in\mathcal{R}^w$ and $P\in B[X]^w$ write $\psi\cdot P=\sum P_i\psi_i$. A *claim* $(\mathcal{R},\psi,v)$, with $v\in\mathcal{R}$, says that the honest rows $`f\in B[X]_{<k}^w`$ have $\psi\cdot f=v$. Its *defect* at a pair $(D,P)\in B[X]^{1+w}$ says by how much $P/D$ fails it, and its quotient word is built from the defect:

```math
\partial(D,P)=\psi\cdot P-Dv,\qquad\mathrm{qu}(x)=(x-X)^{-1}\partial(1,U(x)).
```

If the claim is true, then $\mathrm{qu}(x)=\sum\frac{f_i(x)-f_i(X)}{x-X}\psi_i$ has degree below $d$ in $x$. On the field $K$, this is the quotient $(\sum\psi_iU_i(x)-v)/(x-\xi)$ of section 1.

**The test.** The verifier draws the sample $(\mathcal{R},\psi)$, and the prover answers $v$. Later, any final claim $(\mathcal{R}',\psi',v')$ of gap $c'$ is fixed, with defect $\partial'$ and quotient word $\mathrm{qu}'$. The verifier draws a uniform linear map $\gamma:\mathcal{R}\oplus\mathcal{R}'\to B^s$. A response $`g\in B[X]_{<d}^s`$ *agrees* at $x$ if $g(x)=\gamma(\mathrm{qu}(x),\mathrm{qu}'(x))$.

### Fractions

The *norm* of a pair $(D,P)$ is $\max(\deg D,\deg P-d)$. It says how far the pair is from an honest one $(1,f)$, which has norm 0. A *fraction* is a pair $\varphi=(D,P)$ with $D$ monic and no common factor. It *fits* a point $x$ if $D(x)U(x)=P(x)$, which forces $D(x)\ne 0$. Its *type* is $(p,m)$, where $p$ is its norm and $m\ge 0$ is the least number such that it fits $A-m$ points. A *candidate* is a fraction with $p+m\le r$.

On a set that a single candidate explains, each unit of norm and each missed point will cost the prover a factor $Q^{-s}$, though it may choose which points to miss. So the probability of passing in this way is at most

```math
\mathrm{pr}(p,m)=\mathrm{pr}_0\,Q^{-s(p+m)}n^m/m!,\qquad\mathrm{pr}_0=\exp(n/Q^s).
```

The candidate's *weight* is this bound with a cap, $\mathrm{wt}=\min(\epsilon',\mathrm{pr})$. Lemma 3 will show that the number of candidates of type $(p,m)$ is at most

```math
\mathsf{L}(p,m)=\min_{p<j\le\min(2p+1,\bar{A}-m)}\frac{Q^{2p+2-j}-1}{Q-1}\binom{n}{d+j}\Big/\binom{A-m}{d+j},
```

which for polynomials that fit $A$ points is $\mathsf{L}(0,0)=\binom{n}{k}/\binom{A}{k}$. The weighted list size is $`\mathsf{L}_{*}=\sum_{p+m\le r}\mathsf{L}\,\mathrm{wt}`$.

The extractor finds its fraction by solving a linear system. For a set $S$ of $d+j$ points, let $`\mathcal{V}_S`$ be the space of pairs $(D,P)$ of norm below $j$ with $P=DU$ on $S$. Let $`\ker S\subseteq\mathcal{V}_S`$ hold the pairs that also satisfy both claims, $\partial=\partial'=0$.

**Theorem 1 (one long sample).** Let $[K:B]=e>\max(r,1)$. Let $\xi$ be uniform in a set $K^{\circ}$ of elements with $B(\xi)=K$, and let $\psi$ be independent of it, with $\Pr[\sum\theta_i\psi_i=0]\le\delta$ for every nonzero $\theta\in K^w$. Let $\epsilon_1$ be the sum of a *pair term* and a *split term*,

```math
\epsilon_1=\frac{\mathsf{L}_{*}^2}{\epsilon^{\prime 2}}\Big(\frac{d+2r}{|K^{\circ}|}+\delta\Big)+\frac{\delta}{\epsilon''}\Big(\frac{Q}{Q-1}\Big)^2\sum_{\nu\le\min(r,\bar{A}-2)}Q^{(2-s)\nu}\,\mathsf{b}(\nu+2),
```

and put

```math
\epsilon_{\gamma}=Q^{-s\rho}\,\mathsf{b}(\rho)+\epsilon'+\epsilon''+\mathrm{pr}_0Q^{-s\min(r_0+1,c')}.
```

Except with probability $\epsilon_1$ over the sample, each $v$ names at most one candidate $`\varphi^{*}`$ with the following property. For every final claim, except with probability $`\epsilon_{\gamma}`$ over $\gamma$, if a response agrees on a set $S$ of $A$ points, then $`\varphi^{*}`$ exists, has norm at most $r_0$, has $`\partial'\varphi^{*}=0`$, and fits all but at most $r$ points of $S$. Moreover $\ker S$ is nonzero and consists of multiples of $`\varphi^{*}`$.

The four terms of $`\epsilon_{\gamma}`$ are the four ways to cheat. The prover may pass on a set of high cost, or with a fraction other than the named one, or on a set that two independent pairs explain. Or it may pass with the named fraction although its norm is too large or the final claim is false. The pair term pays for the samples on which the second way is too likely, and the split term does the same for the third.

Uniform $\psi$ has $\delta=Q^{-e}$, and the powers $\psi_i=\alpha^{i-1}$ of a uniform $\alpha$ have $\delta=(w-1)Q^{-e}$.

The main theorem is the case $s=2$, where the weights fall as fast as the list grows. Let $n\ge\max(A,4)$, and take the largest $j$ in $\mathsf{L}$. Each unit of $j-1$ or of $m$ multiplies the ratio of binomials by at most $n\le Q$, so $`m!\,\mathsf{L}\,\mathrm{pr}\le 2\,\mathrm{pr}_0\binom{n}{k}/\binom{A}{k}`$. As $`\mathrm{pr}_0\le\exp(1/4)<1.3`$ and $2\exp(5/4)<7$, summing over types gives $`\mathsf{L}_{*}\le 7\rho\binom{n}{k}/\binom{A}{k}`$. Now put $\epsilon'=\epsilon''=\epsilon$ and $r_0=c'-1$, use $\delta=Q^{-e}\le 1/|K^{\circ}|$ and $(Q/(Q-1))^2\le 2$, and note that $\mathsf{b}$ is increasing when $n\ge 2A$. This simple form ignores the cap on weights, which in group 1 of section 9 [is worth](../../code/short-proofs/projected-quotient-testing/weight_cap.py) 1 to 5 symbols of $v$.

## 3. Proof of Theorem 1

The *rank* of a set of pairs $(D,P)$ is taken over the field of rational functions $B(X)$, so rank 1 means that they all represent one fraction. Dimensions are over $B$, and $\Omega$ is an algebraic closure of $B$.

### Four lemmas

The first lemma connects cost with fractions. The parity checks of a Reed–Solomon code are indexed by polynomials $D$ of low degree, and the check $D$, applied to a quotient word, turns out to compute the defect of the pair with denominator $D$. So if few checks fail, many pairs satisfy the claims.

**Lemma 1 (duality).** Let $|S|=d+j$, and put $`\mathrm{im}\,S=Z_S^{-1}(\partial,\partial')\mathcal{V}_S`$ and $`\mathrm{cost}\,S=\dim\mathrm{im}\,S`$.

- (i) The map $(D,P)\mapsto D$ gives $`\mathcal{V}_S\cong B[X]_{<j}`$, so $`\mathrm{cost}\,S=j-\dim\ker S`$.
- (ii) Some response agrees on $S$ if and only if $\gamma$ kills $`\mathrm{im}\,S`$, which has probability $`Q^{-s\,\mathrm{cost}\,S}`$.
- (iii) For $T\subseteq S$ of at least $d$ points, multiplication by $`Z_{S\setminus T}`$ maps $`\mathcal{V}_T`$ into $`\mathcal{V}_S`$ and $\ker T$ into $\ker S$, and $`\mathrm{im}\,T\subseteq\mathrm{im}\,S`$.
- (iv) For $`\nu\le\mathrm{cost}\,S`$, any $d$ points of $S$ lie in a set $T\subseteq S$ of size $d+\nu$ and cost $\nu$.

*Proof.* (i) Given $D$, the only possible $P$ interpolates $DU$ on $S$.

(ii) A word on $S$ has degree below $d$ exactly when it is orthogonal to the vectors $`D(x)/\dot{Z}_S(x)`$ with $`\deg D<j`$, where $`\dot{Z}_S`$ is the derivative. By Lagrange's formula,

```math
\sum_{x\in S}D(x)\,\mathrm{qu}(x)/\dot{Z}_S(x)=-Z_S^{-1}\partial(D,P),
```

and likewise for $\mathrm{qu}'$. Part (iii) is direct.

(iv) Let $S_0$ be the $d$ points. Carried into $`\mathcal{V}_S`$ by the multiplication of (iii), the lines $`\mathcal{V}_{S_0\cup x}`$ for $x\in S\setminus S_0$ span it. So the spaces $\mathrm{im}(S_0\cup x)$ span $`\mathrm{im}\,S`$, and we add to $S_0$ any $\nu$ points for which they are nonzero and independent. ∎

A union bound over all sets of $A$ points would be wasteful. A costly set on which the prover passes contains a great many small sets of the same kind, so we count those and divide. This is where $\mathsf{b}$ comes from.

**Lemma 2 (deletion).** Let $|S|=A$, and let a family of *good* subsets of $S$ contain $S$ and be closed under supersets. Suppose that any $d$ points of a good set lie in a good subset of it of size at most $d+l$. Then for $l\le j\le\bar{A}$, at least $\binom{A-l}{\bar{A}-j}$ sets of size $d+j$ are good.

*Proof.* Let $S_1$ be good with $|S_1|>d+l$. A point whose deletion destroys goodness lies in every good subset of $S_1$. Apply the hypothesis to $d$ points, taking as many as possible among the other points. If there were fewer than $d$ others, the good subset would be all of $S_1$, which is too large. So the subset holds $d$ others, and at most $l$ points cannot be deleted. Now count the sequences of deletions from $S$ down to size $d+j$. Each set is reached by at most $(\bar{A}-j)!$ of them. ∎

The third lemma deals with two pairs that represent different fractions. Their cross difference $N$ is a nonzero vector, and if both satisfy the sample's claim then $\psi\cdot N=0$, an equation in which the prover's answer no longer appears.

**Lemma 3 (rank two).**

- (i) A finite-dimensional space $J\subseteq B[X]^{1+w}$ of rank at least 2 has $\dim(J+XJ)\ge\dim J+2$.
- (ii) At most $\mathsf{L}(p,m)$ candidates have type $(p,m)$.
- (iii) Let $|T|=d+j$. For $`\varphi_1,\varphi_2\in\mathcal{V}_T`$ of rank 2, the vector $N=(D_1P_2-D_2P_1)/Z_T$ is nonzero and has degree at most $j-2$, and $`Z_T\,\psi\cdot N=D_1\partial\varphi_2-D_2\partial\varphi_1`$.
- (iv) Fix a subspace $`W\subseteq\mathcal{V}_T`$, a nonzero $\varphi_1\in W$ and $\nu$. There is one list of at most $Q^{\nu+1}/(Q-1)$ vectors that serves every $J\subseteq W$ of rank at least 2 and codimension at most $\nu$: up to a scalar, it holds the $N$ of some $\varphi_2\in J$ that has rank 2 with $\varphi_1$.

*Proof.* (i) Over $\Omega$, evaluation at some $\theta$ maps $J$ onto a space of dimension at least 2. It kills $(X-\theta)J$, which lies in $J+XJ$ and has the dimension of $J$.

(ii) Fix $j$ in the range of the minimum. A candidate of this type fits at least $\binom{A-m}{d+j}$ of the $\binom{n}{d+j}$ sets $T$ of size $d+j$, and for each it lies in the part of $`\mathcal{V}_T`$ of norm at most $p$. If this part has rank 1, it holds one fraction. Otherwise $j-1-p$ steps of (i) stay inside $`\mathcal{V}_T`$, which has dimension $j$. So the part has dimension at most $2p+2-j$, and each of its lines holds at most one fraction.

(iii) The numerator vanishes on $T$, and it is nonzero because $D_1\ne 0$. The rest is direct.

(iv) $N$ depends only on the image of $\varphi_2$ in $W/(W\cap B(X)\varphi_1)$. There the image of $J$ is nonzero and has codimension at most $\nu$, so it meets a fixed subspace of dimension at most $\nu+1$. List one vector for each line of that subspace. ∎

Now let $S$ have $A$ points and low cost, $`\nu=\mathrm{cost}\,S\le r`$. Since $`r<\bar{A}`$, its kernel is nonzero. Call $S$ *whole* if $\ker S$ has rank 1, and *split* otherwise. On a whole set, poles, missed points and false claims all add to the cost.

**Lemma 4 (whole sets).** Let $S$ be whole, with $\ker S\subseteq B[X]\varphi$ for a fraction $\varphi$ of norm $p$, and let $E\subseteq S$ hold the points that $\varphi$ does not fit. Then $\nu\ge p+|E|+\mathrm{ord}(\partial\varphi,\partial'\varphi)$, and $`\mathrm{im}\,S`$ depends only on $(\varphi,E)$.

*Proof.* Let $G$ generate the annihilator of $(\partial\varphi,\partial'\varphi)$. By the gaps, it has no root in $B$. If $f\varphi\in\ker S$, then $`\deg f<\bar{A}-p`$ and $GZ_E$ divides $f$. So $\bar{A}-\nu=\dim\ker S\le\bar{A}-p-|E|-\deg G$.

At a fitted point, $G(x)D(x)\mathrm{qu}(x)=(x-X)^{-1}\partial\big((G\varphi)(x)-G\varphi\big)$, and likewise for $\mathrm{qu}'$. Together these form a polynomial $\Gamma(x)$ of degree at most $d+p+\deg G$, which is below $|S\setminus E|$ because $`\nu<\bar{A}`$. So $g$ agrees on $S$ if and only if $GDg=\gamma\Gamma$ as polynomials and $g$ agrees on $E$. This condition mentions only $\varphi$ and $E$, and by Lemma 1(ii) it determines $`\mathrm{im}\,S`$. ∎

The last clause matters because a fraction may fit many more than $A$ points. All the whole sets with the same fraction and the same missed points give the prover a single try at the projection.

### The proof

**Split sets.** We first show that a split set $S$ of cost $\nu$ contains many small sets like itself. Call $S_1\subseteq S$ good if it has cost $\nu$ and $\ker S_1$ has rank at least 2. By Lemma 1(iv), extend any $d$ points of a good $S_1$ to a set $T_0$ of size $d+\nu$ and cost $\nu$. Then $\ker T_0=0$, and each $\ker(T_0\cup x)$ is a line with $D(x)\ne 0$. Carried into $\ker S_1$ by the multiplication of Lemma 1(iii), these lines are independent, so by dimension they span it. Two of them therefore have rank 2, and Lemma 2 applies with $l=\nu+2$.

Let $`\mathrm{Sp}_{\nu}`$ hold the sets $T$ of size $d+\nu+2$ such that, for some $v$, the kernel of $\partial$ on $`\mathcal{V}_T`$ has codimension at most $\nu$ and rank at least 2. This family depends only on the sample, and we have shown that $S$ contains at least $\binom{A-\nu-2}{d}$ of its members, each of cost $\nu$.

A given $T$ is rarely a member. Its kernel would meet a fixed subspace of dimension $\nu+1$ in some nonzero $\varphi_1$. Guess the line of $\varphi_1$ and apply Lemma 3(iii) and (iv). Then $`T\in\mathrm{Sp}_{\nu}`$ forces $\psi\cdot N=0$ for one of at most $(Q^{\nu+1}/(Q-1))^2$ fixed vectors $N$. Each has $N(\xi)\ne 0$, since $`\deg N\le\nu<e`$, so each equation has probability at most $\delta$.

**Bad samples.** Two distinct candidates have $N=D_1P_2-D_2P_1\ne 0$, of degree at most $d+2r$. They *collide* if $\psi\cdot N=0$, which has probability at most $(d+2r)/|K^{\circ}|+\delta$. Call the sample bad if

```math
\sum_{\text{ordered colliding pairs}}\mathrm{wt}_1\mathrm{wt}_2\ge\epsilon^{\prime 2}\qquad\text{or}\qquad\sum_{\nu}|\mathrm{Sp}_{\nu}|\,Q^{-s\nu}\Big/\binom{A-\nu-2}{d}\ge\epsilon''.
```

Markov's inequality bounds the probabilities of these two events by the pair term and the split term.

Fix a sample that is not bad, and any answer $v$. The candidates with $\partial\varphi=0$ collide pairwise. Let $`\varphi^{*}`$ be the first of them with the largest weight $`\mathrm{wt}^{*}`$, and let $\mathrm{wt}^{-}$ be the total weight of the others. The ordered pairs among all these candidates weigh at least $`(\mathrm{wt}^{*}+\mathrm{wt}^{-})^2-\mathrm{wt}^{*}(\mathrm{wt}^{*}+\mathrm{wt}^{-})\ge(\mathrm{wt}^{-})^2`$. So $`\mathrm{wt}^{-}<\epsilon'`$. In particular none of the others reaches the cap, and each has $\mathrm{wt}=\mathrm{pr}$.

**Bad projections.** Fix a final claim. Call $\gamma$ bad if it kills $`\mathrm{im}\,S`$ for a set $S$ of $A$ points of one of four kinds.

1. $S$ has cost at least $\rho$. By Lemmas 1(iv) and 2, $\gamma$ then kills the images of at least $\binom{A-\rho}{d}$ sets of size $d+\rho$ and cost $\rho$. By Markov's inequality, this has probability at most $Q^{-s\rho}\mathsf{b}(\rho)$.
2. $S$ is split. The same argument on the members of the $`\mathrm{Sp}_{\nu}`$ gives probability at most $\epsilon''$.
3. $S$ is whole, with $`\varphi\ne\varphi^{*}`$. By Lemma 4, $\varphi$ is a candidate, since $|E|\ge m$, and $\partial\varphi=0$, since its order is below the gap $e$. Each choice of $E$ succeeds with probability at most $Q^{-s(p+|E|)}$. Summing over $E$, with $`\binom{n}{m+l}\le n^{m+l}/(m!\,l!)`$, gives $\mathrm{pr}(p,m)$. Summing over $\varphi$ gives $`\mathrm{wt}^{-}<\epsilon'`$.
4. $S$ is whole, with $`\varphi=\varphi^{*}`$, but its norm exceeds $r_0$ or $`\partial'\varphi^{*}\ne 0`$. Then $\nu\ge|E|+\min(r_0+1,c')$, and summing over $E$ gives the last term of $`\epsilon_{\gamma}`$.

If $\gamma$ is not bad, every set of $A$ points where a response agrees is whole, and its fraction is $`\varphi^{*}`$, with the properties claimed. ∎

The name is the right one for an honest prover. If $n\ge A$, $\epsilon'\le 1$ and $v$ is true, the fraction $(1,f)$ has weight $\epsilon'>\mathrm{wt}^{-}$, so it is $`\varphi^{*}`$ whenever the sample is not bad.

## 4. The compiler and the block fold

### Computing a projection

The verifier need not divide in a huge field at each query point. In the next lemma $K\supseteq B$ is any finite field, $M\in K[X]$ is monic and $\mathcal{R}=K[X]/M$. For a long sample, take $K=B$ and let $M$ be the minimal polynomial of $\xi$. Write $`\{v\}`$ for the representative of $v$ of degree below $\deg M$, and $\mathrm{top}(v)$ for its coefficient of $X^{\deg M-1}$. Fix a nonzero $B$-linear map $\tau:K\to B$.

**Lemma 5 (residue form).** The $B$-linear functionals on $\mathcal{R}$ are the maps $`\tau\,\mathrm{top}(\gamma_0\,\cdot)`$ with $\gamma_0\in\mathcal{R}$. At any point with $M(x)\ne 0$,

```math
\mathrm{top}(\gamma_0\mathrm{qu}(x))=\Big(\sum\{\gamma_0\psi_i\}(x)\,U_i(x)-\{\gamma_0v\}(x)\Big)\Big/M(x).
```

*Proof.* The kernel of $`\tau\,\mathrm{top}`$ holds no nonzero ideal, so distinct $\gamma_0$ give distinct functionals, and by counting these are all of them. For $v_1=v_0/(x-X)$ we have $`(x-X)\{v_1\}-\{v_0\}=-\mathrm{top}(v_1)M`$. Put $X=x$. ∎

The $s$ projections use independent $\gamma_0$. For $K=B$, with $\tau$ the identity, and leaving aside the part of $\gamma$ that acts on the final claim, the check at a point reads $\sum z_iU_i=z_0$, with $`z_i=\{\gamma_0\psi_i\}`$ and $`z_0=gM+\{\gamma_0v\}`$. This is the equation of the polynomial-multiplier test, with multipliers $z_i$ and response $z_0$. What is new is the order of the messages. The remainder of $z_0$ modulo $M$ is $`\{\gamma_0v\}`$, and $v$ is sent before $\gamma$, once for all $s$ projections. It names the fraction on its own, whereas the other test's theorems need the whole response.

### The compiler

An *interactive oracle proof* (IOP) is one in which the verifier reads only a few places of the prover's table, its *oracle*. To make one non-interactive we need an error for each round, since a cheater can then retry each challenge separately.

Fix a relation between statements and witnesses. A *bad set* is a set of values of one challenge that depends only on the earlier transcript, oracle included. An IOP is *round-by-round knowledge sound* with errors $\epsilon_l$ if its challenges have bad sets of these densities, and a polynomial-time extractor, given the transcript before the last challenge, finds a witness whenever the verifier accepts and no challenge is bad.

Let the inner protocol $\Pi$ be public-coin, with messages in the clear, and let it end in some checks and a final claim of gap $c'$. To turn a fraction into a would-be witness we use a *reading* Rd, a polynomial-time map on all fractions of norm at most $r_0$. Call $\Pi$ *sound for fractions* if, for each such $\varphi$ whose reading is not a witness, its challenges have bad sets of densities $\epsilon_2,\epsilon_3,\ldots$, outside which a check fails or $\partial'\varphi\ne 0$.

The *compiled IOP* is the five steps of section 1. The statement may be chosen after $v$, as long as it precedes the first challenge of $\Pi$, and the message formats enforce all fields and degrees. Let $q(\Theta)$ be the largest probability that all query points fall in a fixed set of at most $\Theta$ points. For $t$ independent uniform points it is at most $(\Theta/n)^t$.

**Theorem 2 (compiler).** Under the hypotheses of Theorem 1, let $\Pi$ be sound for fractions. Then the compiled IOP is round-by-round knowledge sound with errors $`\epsilon_1,\epsilon_2,\ldots,\epsilon_{\gamma},q(A-1)`$. The extractor takes any set $S$ of $A$ points where $g$ agrees and any nonzero element of $\ker S$, reduces it to a fraction, and applies Rd.

*Proof.* The first bad set holds the bad samples. Outside it, $v$ names $`\varphi^{*}`$. If this exists, has norm at most $r_0$ and does not read to a witness, take the bad sets of $\Pi$ for it. Next take the bad projections. Last, if $g$ agrees at fewer than $A$ points, take all tuples of those points.

Suppose that the verifier accepts and no challenge is bad. Then the checks pass and $A$ points agree. By Theorem 1 the extractor finds $`\varphi^{*}`$, which has norm at most $r_0$ and $`\partial'\varphi^{*}=0`$. So it reads to a witness. ∎

No round of $\Pi$ pays for a list, because $`\varphi^{*}`$ is fixed before $\Pi$ starts, even though the extractor can compute it only after $g$.

The test is often one step of a larger proof. Its statement may then concern earlier oracles, and later rounds may prove the checks at the query points so that the verifier need not make them.

**Lemma (earlier oracles, later rounds).**

- (i) Theorem 2 holds if the statement is any data fixed before $\gamma$ and the first challenge of $\Pi$, including earlier oracles with one value at each place. The relation, Rd, and the checks, final claim and bad sets of $\Pi$ may all read it.
- (ii) Let a public-coin protocol $\tilde{\Pi}$ follow the query points, and replace the checks at those points and any of the checks of $\Pi$. Let the opened columns be fixed before its first challenge: either each point has one column, or, where points may have several (section 5), the prover sends one column for each point drawn and the verifier tests that it lies in the oracle. Let $\tilde{\Pi}$ be *sound for the checks*: after each transcript, columns included, on which a replaced check fails, its challenges have bad sets of densities $`\tilde{\epsilon}_1,\tilde{\epsilon}_2,\ldots`$, outside which it rejects. Then the IOP is round-by-round knowledge sound with errors $`\epsilon_1,\epsilon_2,\ldots,\epsilon_{\gamma},q(A-1),\tilde{\epsilon}_1,\tilde{\epsilon}_2,\ldots`$ and the extractor of Theorem 2.
- (iii) If each point has one column and no message precedes the first challenge of $\tilde{\Pi}$, that challenge may be drawn together with the points, independently of them, in one round of error $`q(A-1)+\tilde{\epsilon}_1`$.

All three parts also hold for Theorem 1G and for Theorem 6 of [the supplement on the staggered test](projected-quotient-staggered.md), with their errors.

*Proof.* (i) Theorem 1 reads only the rows, the sample, $v$ and the final claim, and it holds for every final claim. In the proof of Theorem 2, the statement enters only the test of whether $`\mathrm{Rd}(\varphi^{*})`$ is a witness and the bad sets of $\Pi$, and it precedes them.

(ii) Keep the bad sets of Theorem 2. For the later challenges, take those of $\tilde{\Pi}$ if a replaced check fails, and none otherwise. The earlier transcript decides which, because the columns are fixed. If the verifier accepts and no challenge is bad, every replaced check holds. So the verifier of Theorem 2 accepts the transcript up to the points, in which no challenge is bad.

(iii) Call the tuple of points and the challenge bad together if the tuple is bad, or if the challenge is bad for that tuple's columns. ∎

For example, let $j$ checks say that $\theta_1=\cdots=\theta_j=0$ in a finite field $\tilde{F}$. A uniform $\vartheta\in\tilde{F}$ merges them into $\sum\vartheta^{l-1}\theta_l=0$ with error $(j-1)/|\tilde{F}|$. A sumcheck round of degree $a$, on a polynomial that the transcript fixes, then has error $a/|\tilde{F}|$.

### The non-interactive form

Take a classical random oracle that the relation does not call. Each of its outputs is a $\lambda_0$-bit *label*, followed by as many further bits as the grinding and the challenge need. Commit to the table by one Merkle tree with a leaf for each point. Derive the challenges from a *chain* of tagged oracle queries that holds the root, the statement, the messages and the nonces, with $`\mathsf{g}_l`$ bits of grinding in round $l$.

The chain starts from all the parameters: the fields and their bases, $\mathcal{D},k,w,s$, the distribution of the sample with its sets, exponents and rule for refusing values, any masks (section 5), $\tau$, $\Pi$, the distribution of the query points, and the grinding. It therefore fixes $\mathcal{R}',\psi',v'$ before $\gamma$. If adversary and verifier make $\mathcal{Q}$ oracle queries, the probability that the verifier accepts and the extractor finds no witness is at most

```math
\mathcal{Q}\max_l2^{-\mathsf{g}_l}\epsilon_l+3\mathcal{Q}^2/2^{\lambda_0+1}.
```

This is Theorem 5 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md), whose proof uses only bad sets. With 256-bit labels, [we compute](../../code/short-proofs/projected-quotient-testing/hashed_example.py) that the bound stays below 1/2 up to $\mathcal{Q}=2^{126.4}$ for 128 bits per round, and up to $2^{127.1}$ for 132, where the second term leads.

The theorem asks that an answer decode to failure or, with probability at most $`2^{-\mathsf{g}_l}`$, to a challenge of exactly the stated distribution. So $`\mathsf{g}_l`$ need not be whole, and failing on a refused value counts as grinding. Points need care when $n$ is not a power of two. By the same script, in the running example 13 independent points are worth 108.001 bits, where 108 are needed. Reducing $b$-bit numbers modulo $n$ multiplies the bound on $q$ by $(n\lceil 2^b/n\rceil/2^b)^t$, which costs 0.0007 bits at $b=32$. Reading 18-bit values, and failing if any is $n$ or more, is exact and supplies 2.39 of the 20 bits of grinding.

The sample and the projection are far longer than a label. If the random oracle returns only labels, we expand a long challenge by further oracle queries (expand, label, counter), which count toward $\mathcal{Q}$, and the same bound holds. Unless labels clash, these queries come after the chain query that produced the label, so the proof can draw their answers along with it. The bound does not cover expansion from a *short seed*, one shorter than a label. The Lemma (seeds) of section 9 gives the error of such a round in the IOP.

The verifier can work out the value of $g$ at each query point from the opened column, so the proof may leave out that many coefficients.

**Lemma (rebuilt messages).** Let $\mathsf{V}$ be the verifier of the non-interactive form, or of a format of section 5.

- (i) Let Dec be a deterministic algorithm, which may call the random oracle, that maps a statement and a string $\pi^{\circ}$ to a string $\pi$. Let $\mathsf{V}^{\circ}$ accept $\pi^{\circ}$ only if $\mathsf{V}$ accepts $\pi$. Then the bound for $\mathsf{V}$ holds for $\mathsf{V}^{\circ}$, with $\mathcal{Q}$ counting the distinct oracle queries of the adversary, Dec and $\mathsf{V}$, whose list the extractor reads.
- (ii) Let $\pi^{\circ}$ hold a set $T$ of $t\le d$ distinct points in the order drawn, their columns and paths, all other messages and nonces, and in place of $g$ a vector $`g^{\circ}\in B[X]_{<d-t}^s`$. Let $\mathsf{V}^{\circ}$ follow the chain to $\gamma$ and put $g=Z_Tg^{\circ}+g^1$, where $`g^1\in B[X]_{<t}^s`$ takes on $T$ the values that agreement prescribes, which are $\gamma(\mathrm{qu},\mathrm{qu}')$ if there are no masks. It then hashes all of $g$ at its place in the chain, tests that the distinct points drawn are those sent, and makes all the other tests of $\mathsf{V}$. Then (i) applies with no further oracle query, and every $\pi$ that $\mathsf{V}$ accepts with $t$ distinct points comes from an accepted $\pi^{\circ}$. The same holds for $`g_{-}`$ and $`g_{+}`$ of section 7, and for a root computed from a path.

*Proof.* (i) The adversary followed by Dec is an adversary against $\mathsf{V}$ on the same statement.

(ii) Let Dec write $g$ for $g^{\circ}$ and drop the points. Then $`\deg g<d`$, and $g$ agrees on $T$, the points that $\mathsf{V}$ draws. Dec and $\mathsf{V}^{\circ}$ make only queries that $\mathsf{V}$ makes. Conversely, divide an accepted $g$ by $Z_T$, and the remainder is $g^1$. The values of $`g_{-}`$ on $T$ need the chain only up to $`\gamma_{-}`$, and a path to a root is a list of queries of $\mathsf{V}$. ∎

The chain must hold the whole of $g$. One that holds only $g^{\circ}$ is not covered.

### A polynomial commitment

We still need an inner protocol. Suppose that the prover has committed, by sending the oracle and answering the sample, and is to open $`\sum y'_if_i(\chi)`$, where $`y'_i`$ and $\chi$ lie in a larger field $F\supsetneq B$. Sending the polynomial $`\sum y'_if_i`$ would take $k$ elements of $F$. Instead, arrange its coefficients as a table of $\mu$ by $H$, where $k=\mu H$. The prover folds the table along one side with the powers of $\chi$, and then along the other with the powers of a random $\zeta$. The verifier checks that the two folds are consistent. This is the *block fold*.

In formulas, write $`f_i=\sum_{u<\mu}X^uf_{i,u}(X^{\mu})`$.

1. The prover sends $`h=\sum y'_i\chi^uf_{i,u}\in F[Y]_{<H}`$, whose value at $\chi^{\mu}$ must be the claimed one.
2. The verifier draws $\zeta$ with $B(\zeta)=F$.
3. The prover sends $`v'=\sum y'_if_i`$ in $\mathcal{R}'=F[X]/(X^{\mu}-\zeta)$, and the verifier checks that $`\{v'\}(\chi)=h(\zeta)`$.

The value $v'$ is the final claim, of gap $[F:B]$, and the projection, the response and the queries follow. By Theorem 3 below, at most $H-1+r_0$ values of $\zeta$ are bad. In the running example $F$ has 128 bits, and $h$ takes 23 of its elements. The residue $v'$ takes 17, since the check implies one of its 18 coefficients. That is 40 in place of 414.

Outside the bad sets, all interactive openings that use the same parameters concern one array $`(f_{i,u})`$, which is the polynomial-part reading of $`\varphi^{*}`$ defined below. After an honest commitment, except with probability $\epsilon_1$ over the sample, this array meets every claim that the committed one meets, provided that the errors of the fold, the projection and the query points are below 1.

A non-interactive opening extends the chain that ends in $v$, with $y'$, $\chi$ and $h$ before $\zeta$. Extraction alone says little here, since linear algebra finds an array for any claim that some array meets. What matters is binding, and the proof of the non-interactive bound gives it too. Let $\mathcal{Q}$ count the queries of the adversary and of the verifiers of all openings. Except with the probability in that bound, nothing clashes and no rooted chain query, in the terms of that proof, gives a bad challenge. Accepted openings that share the chain up to $v$ then share the table, the sample and $v$, hence $`\varphi^{*}`$, and by the proof of Theorem 2 its reading meets all their claims. The commitment must therefore include the nonce of the sample's round, since another nonce gives another sample. Lean checks this for openings that share the root, the sample and $v$ (`binding_noninteractive`).

### The block fold in general

The general form allows any linear combination of the array's entries, a polynomial $\sigma$ in place of $X^{\mu}$, and a witness over a subfield of $B$. Let $B_0\subseteq B$ with $[B:B_0]=\beta$, and let $F\supseteq B_0$. Let $\sigma\in B[X]$ be monic of degree $\mu$, and let $(X_u)$ be a $B_0$-basis of $`B[X]_{<\mu}`$. Each $f\in B[X]$ is uniquely $\sum X_uf_u(\sigma)$, with *components* $f_u\in B_0[Y]$.

Let $\Pi$ fix polynomials $`h,y_{i,u}\in F[Y]`$, where honestly $`h=\sum y_{i,u}f_{i,u}`$. It then draws $\zeta$ uniformly from a set $F^{\circ}$ of elements with $B_0(\zeta)=F$. Write $`M_{\zeta}`$ for the minimal polynomial of $\zeta$ over $B_0$. We need an additive map $\Phi:B[X]\to F$ and coefficients $`\psi'_i\in B[X]`$ such that

```math
\Phi(G(\sigma)f)=G(\zeta)\Phi(f)\ \text{ for all }G\in B_0[Y],\qquad\Phi(\psi'_iX_u)=y_{i,u}(\zeta).
```

These make $\Phi(\psi'\cdot f)=h(\zeta)$ for honest rows. If $`y_{i,u}(\zeta)=y'_iy''_u`$, take $`\Phi(f)=\sum y''_uf_u(\zeta)`$ and $`\psi'_i=G_i(\sigma)`$, where $`G_i(\zeta)=y'_i`$. Section 5 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md) gives a choice for any $`y_{i,u}`$. There the prover sends all of $g_2=\psi'\cdot f$. But $\Phi$ depends only on the residue in $`\mathcal{R}'=B[X]/M_{\zeta}(\sigma)`$, so here the prover sends just that residue $v'$, in $\mu[F:B_0]$ symbols. The check is $\Phi(v')=h(\zeta)$, and the final claim is $(\mathcal{R}',\psi',v')$.

For soundness we must split a fraction $\varphi=(D,P)$ of norm at most $r_0$ into components, and for that its denominator has to be a polynomial in $\sigma$. Let $\Delta\in B_0[Y]$ be the characteristic polynomial of multiplication by $\sigma$ on the $B_0$-space $B[X]/(D)$. By Cayley–Hamilton, $`\tilde{P}_i=\Delta(\sigma)P_i/D`$ is a polynomial, and its components have degree at most $\lfloor d/\mu\rfloor+\beta r_0$. The components of the fraction are then $`\tilde{P}_{i,u}/\Delta`$.

**Theorem 3 (block fold).** Let $BF$ be the field that $B$ and $F$ generate, and assume $c'=[BF:B]>1$. The final claim has gap $c'$. For a fraction $\varphi$ of norm at most $r_0$, suppose that $`\Psi=h\Delta-\sum y_{i,u}\tilde{P}_{i,u}\ne 0`$. Unless $\zeta$ is a root of $\Psi$, passing the check gives $\partial'\varphi\ne 0$. So the error of this round is $\big(\beta r_0+\max(\deg h,\deg y+\lfloor d/\mu\rfloor)\big)/|F^{\circ}|$.

*Proof.* A root $\theta$ of $`M_{\zeta}(\sigma)`$ has $\sigma(\theta)$ conjugate to $\zeta$, so $B(\theta)\supseteq BF$, which gives the gap. If $\partial'\varphi=0$, multiply $\psi'\cdot P=Dv'$ by $\Delta(\sigma)/D$ and apply $\Phi$. With the check, this gives $\Psi(\zeta)=0$. ∎

The gap doubles to $2c'$ if $`M_{\zeta}(\sigma)`$ has no root in $BF$. In characteristic 2 with $B\subseteq F$, for example, take $\sigma=\sigma_1^2+\sigma_1$ and $\zeta$ of absolute trace 1.

It remains to get $\Psi\ne 0$ from an inner protocol that knows nothing of fractions. Suppose that it is sound for arrays of polynomials: for each array $`(f_{i,u})`$ that is not a witness, outside its bad sets, passing the checks gives $`h\ne\sum y_{i,u}f_{i,u}`$. Now $\Psi=0$ says that $`h=\sum y_{i,u}\tilde{P}_{i,u}/\Delta`$. So any reading that carries this equation over to the array that it reads makes the protocol sound for fractions. Here are two.

- *Polynomial part.* Let the $`y_{i,u}`$ be constants, $k=\mu H$ and $`\deg h<H`$. Read $`\tilde{P}_{i,u}/\Delta`$ as its polynomial part modulo $Y^H$. This map is $F$-linear and fixes $h$.
- *Fixed modulus.* Let $M_0\in B_0[Y]$ be such that $M_0(\sigma)$ has no irreducible factor of degree at most $r_0$. Then $\Delta$ is prime to $M_0$, and we read $`\tilde{P}_{i,u}/\Delta`$ modulo $M_0$. Arrays are taken modulo $M_0$ too, and the inner protocol must give its inequality modulo $M_0$.

## 5. The general theorem

Theorem 1 leans on the size of its sample. The gap $e$ exceeds the cutoff, so a fraction that contradicts the answer never explains a cheap set. With 73 short samples of degree 4, a fraction can contradict one of the 73 answers and add only 4 to the cost. We can no longer ignore such fractions. We discount their weights instead, by a factor $\omega$ for each unit in the order of their defect.

The general theorem makes that change, in the first two items below. The other two allow for features of real protocols.

- *Samples.* $(\mathcal{R},\psi)$ may have any distribution in which $\mathcal{R}$ has gap $c$. Let $\mathrm{col}(j,\omega)$ bound $`\mathbb{E}\,\omega^{\mathrm{ord}\,\psi\cdot N}`$ for all nonzero $N\in B[X]^w$ of degree at most $j$, with $0^0=1$. At $\omega=0$ this bounds the probability of a collision, and a larger $\omega$ counts near collisions too.
- *Cap.* Fix $\bar{\epsilon}$ with $`\epsilon'\le\bar{\epsilon}\le\mathrm{pr}_0`$, and now put $\mathrm{wt}=\min(\bar{\epsilon},\mathrm{pr})$. The discount is $`\omega=Q^{-s}(\mathrm{pr}_0/\bar{\epsilon})^{1/c}`$, which must be at most 1. If $c>r$, we may take $\omega=0$ instead.
- *Columns.* A cheater may be able to open several columns at one point, or none. So a column is now a pair $(x,U)$, with *abscissa* $x$, and the oracle is the set of all columns that the cheater can open. Its size is at most $n$, where $n\le Q^s$. A set of points now means a set of columns with distinct abscissas, and the query error $q$ counts abscissas. For $t$ independent uniform points of $\mathcal{D}$, its bound is $(\Theta/|\mathcal{D}|)^t$, even when $n$ is larger than $|\mathcal{D}|$.
- *Masks.* Some rows $`i\in O\subseteq\{1,\ldots,w\}`$, honestly of degree below $d$, may serve as masks for the response. Then $\gamma$ projects their values $U_i(x)$ along with the quotient words, and $\ker S$ also asks that $`\deg P_i<|S|-1`$ for $i\in O$.

We need one more quantity, for split sets. For $j\ge 2$, let $\mathrm{sp}(j,\nu)\ge 0$ bound the following probability for every set $T$ of size $d+j$: that for some $v$, the kernel of $\partial$ on $`\mathcal{V}_T`$ has codimension at most $\nu$ and rank at least 2.

**Theorem 1G (general samples).** In this setting, fix $`j_{\nu}`$ with $`\nu+2\le j_{\nu}\le\bar{A}`$ for each $\nu\le\min(r,\bar{A}-2)$. Then Theorems 1 to 3 hold with the same $`\epsilon_{\gamma}`$ and with

```math
\epsilon_1=\sum\frac{(\mathsf{L}\,\mathrm{wt})(p_1,m_1)\,(\mathsf{L}\,\mathrm{wt})(p_2,m_2)}{\epsilon^{\prime 2}}\,\mathrm{col}(d+p_1+p_2,\omega)+\sum_{\nu}\frac{\mathrm{sp}(j_{\nu},\nu)}{\epsilon''Q^{s\nu}}\binom{n}{d+j_{\nu}}\Big/\binom{A-\nu-2}{\bar{A}-j_{\nu}},
```

where the first sum runs over ordered pairs of candidate types. One may always take $`\mathrm{sp}(j,\nu)=(Q^{\nu+1}/(Q-1))^2\,\mathrm{col}(j-2,0)`$.

*Proof.* We follow section 3. The columns that a fraction fits have distinct abscissas, and every count there is a count of sets of columns. Masks add minus the coefficients of $X^{|S|-1}$ in their $P_i$ to $`\mathrm{im}\,S`$, and the polynomials $GP_i$ to $\Gamma$, after which Lemmas 1 and 4 hold as written.

For split sets, define $`\mathrm{Sp}_{\nu}`$ with sets of size $`d+j_{\nu}`$. By Lemma 2, a split set of cost $\nu$ contains at least $`\binom{A-\nu-2}{\bar{A}-j_{\nu}}`$ members, which gives the second sum. Guessing two vectors as before gives the stated value of sp.

To name a fraction, give each candidate the discounted weight $`\mathrm{wt}\cdot\omega^{\mathrm{ord}\,\partial\varphi}`$, and let $`\varphi^{*}`$ be the first of the heaviest. Since $\psi\cdot N=D_1\partial\varphi_2-D_2\partial\varphi_1$ and orders are subadditive, the product of two discounted weights is at most $`\mathrm{wt}_1\mathrm{wt}_2\,\omega^{\mathrm{ord}\,\psi\cdot N}`$, whatever $v$ is. So Markov's inequality gives the first sum, and outside that event the other candidates again have total weight $`\mathrm{wt}^{-}<\epsilon'`$.

It remains to bound case 3 of the bad projections. There a candidate passes with probability at most $`\mathrm{pr}\cdot Q^{-s\,\mathrm{ord}\,\partial\varphi}`$, and this is at most its discounted weight. Indeed, at order 0 the cap is inactive, because the weight is below $\epsilon'$. Any other order is at least $c$, so the discount includes a factor of at least $`\mathrm{pr}_0/\bar{\epsilon}`$, which makes up for the cap since $`\mathrm{pr}\le\mathrm{pr}_0`$. If we took $\omega=0$, such an order would give $\nu\ge c>r$, so it does not occur. ∎

The cap $\bar{\epsilon}=\epsilon'$ suits $s\ge 2$ or $c>r$, and $`\bar{\epsilon}=\mathrm{pr}_0`$ suits short samples with $s=1$. The conclusion can also be sharpened. If we add $\mathrm{pr}(0,r_0+1)$ to $`\epsilon_{\gamma}`$, then the norm of $`\varphi^{*}`$ and the number of points of $S$ that it misses satisfy $p+|E|\le r_0$. For $r_0\ge r$ this is Lemma 4. Otherwise $r_0+1\le n$, and the whole sets of $`\varphi^{*}`$ with $p\le r_0$ and $|E|\ge r_0+1-p$ pass with probability at most $\mathrm{pr}(p,r_0+1-p)\le\mathrm{pr}(0,r_0+1)$, because $n^m/m!$ increases for $m\le n$.

**Other mask coefficients.** The theorem also holds, with $\ker S$ taken without the condition on masks, if $\gamma$ acts on the mask values by any linear map $\gamma_O$, fixed or drawn independently of the rest. To see this, define cost, ker and im without the masks. Agreement on $S$ is then either impossible or prescribes $\gamma$ on $`\mathrm{im}\,S`$, so it has probability at most $`Q^{-s\,\mathrm{cost}\,S}`$. Read "kills $`\mathrm{im}\,S`$" as this event throughout. In Lemma 4, agreement now means that $`GDg=\gamma\Gamma+\gamma_O(GP_i)_{i\in O}`$ and that $g$ agrees on $E$, which is still an event of $(\varphi,E)$ alone.

### Sorted trees

An ordinary Merkle tree has one leaf for each point, and so gives each point one column. A *sorted* tree pairs its nodes by the order of their hash values. Siblings then have nearby values, and a path can send their differences in fewer bytes. But a leaf is no longer bound to a position, so a cheater can spend many leaves on one abscissa. That is why Theorem 1G lets abscissas repeat. All that it needs is a bound on the total.

**Hypothesis C (cap on columns).** Once the roots of sorted trees with whole hashes and room for $n$ leaves in all are sent, there is one set of at most $n$ columns outside which the cheater opens nothing.

We prove it here, with its error, for a tagged format over a random oracle. For a real tree, the assumption is that its hash calls act as the queries of this format. Lemma 11′ of [the page on terminals](recursive-backend-block-proof.md) and section 2 of [the page on their options](terminal-proof-dials.md) prove the hypothesis for their own formats, also with ideal hashes, classical queries and whole digests.

**A format for sorted trees.** Keep the hypotheses and the chain of the non-interactive form of section 4, and change the trees as follows.

- The trees use queries (leaf, $x$, $U$) and (node, height $j\ge 1$, two labels, any further string). The labels inside a query are its *pointers*. An input parses in at most one way as a tagged query, and no query has more than $\mathsf{m}\ge 2$ pointers.
- The oracle is sent as roots of heights $`\mathsf{h}_1,\mathsf{h}_2,\ldots`$, which are fixed among the parameters, and $`n=\sum 2^{\mathsf{h}_{\iota}}`$. The roots are pointers of chain queries, up to the one that draws the sample. With one root in each chain query, and no challenge drawn by the earlier ones, we have $\mathsf{m}=2$.
- An *opening* of $(x,U)\in\mathcal{D}\times B^w$ under root $\iota$ is its leaf query followed by node queries of heights $`1,\ldots,\mathsf{h}_{\iota}`$. Each holds the label of the one before as either of its pointers, and the label of the last is the root.
- The verifier draws abscissas in $\mathcal{D}$, never places in a tree. For each it makes the queries of an opening of one column, under any root, and it need not test order or place. If later rounds follow, the opened columns enter the chain before the next challenge.

**Lemma (sorted trees).** Let adversary and verifier make $\mathcal{Q}$ classical queries to the random oracle.

- (i) Except with probability $(\mathsf{m}+1)\mathcal{Q}^2/2^{\lambda_0+1}$, the following holds for each chain query that has a root of height $`\mathsf{h}_{\iota}`$. The queries before it determine a set of at most $`2^{\mathsf{h}_{\iota}}`$ columns, which includes every column that has an opening under this root among all the queries.
- (ii) Take the hypotheses and the errors $\epsilon_l$, for $n$ columns, of Theorem 2 as in Theorem 1G, or of Theorem 6 of [the supplement](projected-quotient-staggered.md), with those of any later rounds. The probability that the verifier accepts and the extractor, given the list of queries, finds no witness is at most $`\mathcal{Q}\max_l2^{-\mathsf{g}_l}\epsilon_l+(\mathsf{m}+1)\mathcal{Q}^2/2^{\lambda_0+1}`$.

*Proof.* A *clash* is a new query whose label equals a label or a pointer of an earlier one. The $j$-th query has at most $(\mathsf{m}+1)(j-1)$ such values to hit, which gives the last term. Until a clash, labels are distinct, and a query whose label is a pointer of another came first.

(i) Descend from the root through the queries that precede this chain query. A label at height $j\ge 1$ leads to the node query of height $j$ with that label, if there is one, and on to its two pointers at height $j-1$. At height 0, keep the leaf query with that label if it has $x\in\mathcal{D}$. This keeps at most $`2^{\mathsf{h}_{\iota}}`$ columns. In an opening, each label is a pointer of the next query, and the last is a pointer of the chain query. So all of its queries came before the chain query, and the descent passes through them.

(ii) We follow the proof of Theorem 5 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md). Call a chain query *rooted* if earlier chain queries link it to the start, and each of these that draws a challenge passed its grinding and gave one. It then defines a prefix of a transcript. As the oracle of this prefix take the union of the sets of (i), each read at the chain query that holds its root. This has at most $n$ columns, so the bad sets have the stated densities. In the round of the query points, the bad set holds the tuples of abscissas that carry an agreeing column, if fewer than $A$ abscissas do.

The prefix is fixed before the random oracle answers. So a rooted query passes its grinding and gives a bad challenge with probability at most $`2^{-\mathsf{g}_l}\epsilon_l`$, with expansion treated as in section 4. Suppose that this never happens, nothing clashes and the verifier accepts. Then its chain is rooted, and by (i) its columns lie in the oracle. So the IOP accepts with no bad challenge, and the extractor takes one agreeing column at each of $A$ abscissas. ∎

*A sketch of some extensions.* The proof is the same if a leaf is a chain of a fixed number of tagged, numbered blocks with whole labels, one of which holds $x$. Further tests, such as for zero bits in a label, only refuse more, and siblings sent as differences fall under the Lemma (rebuilt messages). Ordinary trees under one or several roots have the same bound, with Theorem 2 or the supplement's Theorem 6, if we read them by place and put zero for a missing column.

The lemma does not cover shortened labels, nonces chained across rounds, or quantum queries. Theorems 1 and 2 of [the page on trees with short digests](../sets/short-digest-merkle-trees.md) treat the first and the last, for its own format.

### Short samples

Short samples keep all the arithmetic in one field $K$ of about 128 bits, with $[K:B]=c$. The verifier draws $\ell$ points $\xi_t$ and $\ell$ elements $\alpha_t$, and the prover answers with the $\ell$ values $\sum_i\lambda_i\alpha_t^{a_i}f_i(\xi_t)$. As a module this is $\mathcal{R}=K^{\ell}$, with $X$ acting as $\xi_t$ on factor $t$, and $`\psi_i=(\lambda_i\alpha_t^{a_i})_t`$.

The exponents $`0\le a_i<w'`$ and the coefficients $\lambda_i\in K$ are fixed, and rows with the same exponent must have $\lambda_i$ that are independent over $B$. The rows are *unpacked* if their exponents are distinct, and *packed* otherwise. Packing treats up to $c$ rows over $B$ as one row over $K$, and so needs fewer powers of $\alpha_t$. Put $\delta=(w'-1)/|K|$.

All the draws are independent and uniform: $\alpha_t$ in $K$, and $\xi_t$ in a set $K_t^{\circ}$ of elements with $B(\xi_t)=K$. Any such sets serve if the verifier rejects on other values. If it redraws instead, $K_t^{\circ}$ holds the values that it keeps. Lemma 5 computes the projection on each factor.

Two points that are conjugate over $B$ have the same minimal polynomial, so being wrong at both costs no more than being wrong at one. We can rule this out, or pay for it. The samples use *classes* if no two of the $K_t^{\circ}$ hold conjugate elements, and *one set* if they all equal some $K^{\circ}$.

**Lemma 6 (short samples).** Let $0\le\omega\le 1$, and put

```math
\Xi(j,\pi)=\Big(\frac{j+\pi\sum|K_t^{\circ}|}{\ell}\Big)^{\ell}\Big/\prod|K_t^{\circ}|.
```

With classes, one may take $\mathrm{col}(j,\omega)=\Xi(j,\delta+\omega^c)$. With one set, one may take $`\mathrm{col}(j,\omega)=\prod_{t<\ell}\big((j+ct)/|K^{\circ}|+\delta+\omega^c\big)`$.

*Proof.* Some $`\hat{N}_a=\sum_{a_i=a}\lambda_iN_i\in K[X]`$ is nonzero. Say that it has $j_t$ roots in $K_t^{\circ}$. If $\xi_t$ is not one of them, coordinate $t$ of $\psi\cdot N$ is a nonzero polynomial in $\alpha_t$ of degree below $w'$, and vanishes with probability at most $\delta$. Each nonzero coordinate whose $\xi_t$ is conjugate to no earlier point adds $c$ to the order. With classes, the expectation is therefore at most $\prod(j_t/|K_t^{\circ}|+\delta+\omega^c)$, where $\sum j_t\le j$, and the inequality of arithmetic and geometric means gives $\Xi$. With one set, $\xi_t$ must avoid at most $j$ roots and $ct$ conjugates. ∎

Theorem 1 with powers is the case $\ell=1$, $c=e$, $\bar{\epsilon}=\epsilon'$, $\omega=0$ and $`j_{\nu}=\nu+2`$, where an $N$ of degree below $e$ has no root in $K^{\circ}$.

## 6. A sharper bound for split sets

The general value of sp has a factor $Q^{2\nu}$, because it guesses two vectors of the kernel. With two projections this cancels against the $Q^{-2\nu}$ that the prover pays to pass. With one projection a factor $Q^{\nu}$ is left, and the split term then usually sets the number of samples. We now make the first guess cheaper, by working on larger sets $T$. This brings $Q^{2\nu}$ down toward $Q^{\nu}$, and the running example from 95 samples to 73.

The idea is to go through the short samples in turn. While the kernel is large in two directions, a sample rarely has low cost, whatever its answer, and we can cut the space down without guessing that answer. What remains in the end is nearly the multiples of one vector of small norm, and such a vector is cheap to guess. Lemma 7 deals with the end, and Lemma 8 with a step.

### The end

Fix a set $T$ of size $d+j$, with $j\ge 2$. A *slice* is a nonzero intersection $W$ of $`\mathcal{V}_T`$ with a $B[X]$-submodule of $B[X]^{1+w}$, such as the kernel of $\partial$. Write $W^{\iota}$ for its part of norm below $j-\iota$, so that $XW^{\iota}\subseteq W^{\iota-1}$.

The *height* $`\mathrm{ht}\,W`$ is $j$ minus the least norm of a nonzero element. The multiples of that element fill $`\mathrm{ht}\,W`$ dimensions of $W$. No subspace of rank 1 has more, since its elements of any one norm have proportional leading terms. So $`\dim W-\mathrm{ht}\,W`$ measures how far $W$ is from the multiples of a single vector.

**Lemma 7 (end).** Fix a slice $W$, $\nu\ge 0$ and $\eta\ge 1$ before the sample. The probability that, for some $v$, the kernel $J$ of $\partial$ on $W$ has codimension at most $\nu$, rank at least 2 and height at least $\eta$ is at most

```math
(\nu+2)\Big(\frac{Q}{Q-1}\Big)^2Q^{\max(\nu,\,2\nu-\eta+1)}\,\mathrm{col}(j-2,1/Q).
```

*Proof.* The images $I^{\iota}=\partial W^{\iota}$ satisfy $I^{\iota}+XI^{\iota}\subseteq I^{\iota-1}$, and $\dim I^0\le\nu$.

Suppose first that no $I^{\iota}$ with $`1\le\iota<\eta`$ is stable under $X$. Then each is smaller than the one before, and $\dim I^{\eta-1}\le\nu-\eta+1$. So $J$ meets a fixed subspace of $W^{\eta-1}$, of dimension at most $\nu-\eta+2$, in some nonzero $\varphi_1$. Guess its line, and then $N$ by Lemma 3(iv). This gives the exponent $2\nu-\eta+1$.

Suppose instead that one of them is stable, of dimension $\nu_1$. Now we need no first guess. Let $\varphi_1$ be a fixed nonzero element of least norm in $W$, which lies in $W^{\iota}$. The preimage of $I^{\iota}$ in $W$ has codimension at most $\nu-\nu_1$, and holds both $\varphi_1$ and $J$. By Lemma 3(iii) and (iv), one of at most $Q^{\nu-\nu_1+1}/(Q-1)$ fixed vectors $N$ has $\psi\cdot N\in I^{\iota}$, and so has $`\mathrm{ord}\,\psi\cdot N\le\nu_1`$. By Markov's inequality, each does so with probability at most $Q^{\nu_1}\mathrm{col}(j-2,1/Q)$. Sum over $\nu_1$. ∎

### A step

From here on the samples are short. Put $\kappa=2c-2$ for unpacked rows, and $\kappa=2c^2-2c$ for packed rows. Call $W$ *thick* if it holds a slice $J$ with $`\dim J-\mathrm{ht}\,J>\kappa`$.

For one sample $(\xi,\alpha)$, with $`\hat{P}_a=\sum_{a_i=a}\lambda_iP_i`$, put

```math
\mathrm{ev}(D,P)=\big(D(\xi),(\hat{P}_a(\xi))_a\big),\qquad\Upsilon(D,P)=\Big(D(\xi),\sum_a\alpha^a\hat{P}_a(\xi)\Big)\in K^2.
```

A pair satisfies the answer $\theta$ exactly when $\Upsilon(D,P)$ lies on the line $K(1,\theta)$. The prover can choose any line except the vertical one, $0\times K$. So whatever the answer, it removes at least $\nu^{\circ}=\dim\big(\Upsilon(W)\cap(0\times K)\big)$ dimensions from $W$. This number is at most $c$, and the next lemma says that for a thick $W$ it is rarely less.

**Lemma 8 (step).** Let $W$ be thick, and cut out of $`\mathcal{V}_T`$ by $K$-linear conditions on the $\Upsilon$ of earlier samples. If the rows are unpacked, then $`\mathbb{E}_{\alpha}Q^{-\nu^{\circ}}\le w'/|K|`$ for every generator $\xi$ of $K$ that is conjugate to no earlier one. If they are packed, the same holds for all but at most $j$ generators.

*Proof.* It is enough to show that $\dim\mathrm{ev}(W)\ge 2c$. The part of $\mathrm{ev}(W)$ with first coordinate 0 then has dimension at least $c$, and $Q^{-\nu^{\circ}}$ is the share of it that the powers $`(\alpha^a)_a`$ kill. That share has mean at most $Q^{-c}+\delta=w'/|K|$. Let $J$ be a slice that makes $W$ thick, chosen as a function of $W$.

*Unpacked rows.* The minimal polynomial $`M_{\xi}`$ is invertible at the earlier samples and on $T$, so the kernel of ev on $W$ is $`M_{\xi}W^c`$. Hence $\dim\mathrm{ev}(W)=\dim W/W^c\ge\dim J/J^c$. If $J^c$ has rank at least 2, this is at least $2c$ by $c$ uses of Lemma 3(i). Otherwise $`\dim J^c\le\max(0,\mathrm{ht}\,J-c)`$, and thickness gives the same.

*Packed rows.* The module of $J$ has a *reduced* basis, in which the norm of $\sum f_l\varphi_l$ is the largest norm of a term. (Take a basis of least total norm. If its leading terms were dependent, we could lower one norm.) So $`J=\bigoplus\varphi_lB[X]_{<\eta_l}`$, with $`\mathrm{ht}\,J=\eta_1\ge\eta_2\ge\cdots\ge 1`$, and the $\eta_l$ with $l\ge 2$ sum to more than $\kappa$.

Packing can make these vectors dependent, so choose greedily among the $`\hat{\varphi}_l=(D_l,\hat{P}_l)`$ a family that is independent over $K(X)$. The span of $\iota$ of them meets $B(X)\times K(X)^{w'}$ in rank at most $1+(\iota-1)c$, so the chosen indices are at most $1,2,c+2,2c+2,\ldots$ in turn. Hence the chosen $\eta_l$ with $l\ge 2$ sum to more than $\kappa/c=2c-2$. Whether or not $\eta_2\ge c$, it follows that $\sum\min(\eta_l,c)\ge 2c$ over the chosen indices.

If $\iota$ vectors are chosen, a nonzero maximal minor of theirs that uses the coordinate $D$ is $Z_T^{\iota-1}$ times a polynomial of degree below $j$. When $\xi$ is not a root of that polynomial, the $`\hat{\varphi}_l(\xi)`$ are independent over $K$, and each gives $\min(\eta_l,c)$ dimensions of $\mathrm{ev}(W)$. ∎

### The bound

**Theorem 4 (split sets for short samples).** Let $\bar{\nu}=\max(\nu,3\nu-j+\kappa+1)$. For short samples, one may take

```math
\mathrm{sp}(j,\nu)=(\ell+1)(\nu+2)\Big(\frac{Q}{Q-1}\Big)^{\ell+2}Q^{\bar{\nu}}\,\Xi',
```

where $\Xi'$ is

- $\Xi(j-2,w'/|K|)$ for unpacked classes,
- $\prod_t(j/|K_t^{\circ}|+w'/|K|)$ for packed classes, and
- $`\prod_{t<\ell}\big((j+ct)/|K^{\circ}|+w'/|K|\big)`$ for one set.

*Proof.* We shrink a slice $W$ one sample at a time, and keep a budget $\hat{\nu}$ for the exponent that the final guess will need. Consider the samples after the $t$-th. Let $`\mathrm{win}_t(W,\hat{\nu})`$ be the probability that, for some answers, their kernel $J$ on $W$ has rank at least 2 and a codimension $\nu'\le\nu$ with

```math
\max(\nu',\ 3\nu'-\dim W+\kappa+1)\le\hat{\nu}.
```

We want to bound $`\mathrm{win}_0(\mathcal{V}_T,\bar{\nu})`$. Fix such answers.

*Stop* if $`\dim J-\mathrm{ht}\,J\le\kappa`$. Apply Lemma 7 to the unused samples, with the largest $\nu'$ allowed and $\eta=\max(1,\dim W-\nu'-\kappa)$. Its exponent is at most $\hat{\nu}$. If all the samples are used, stop too, and bound the probability by $1\le Q^{\hat{\nu}}$.

*Step* otherwise, in which case $W$ is thick. Take the next sample, with answer $v_1$, and let $\nu_2=\dim\Upsilon(W)$. Call a line $K(1,\theta)$ *rich* if it meets $\Upsilon(W)$ in dimension above $\nu_2/2$. Distinct lines of $K^2$ meet in 0, so at most one is rich, and we can find it without knowing the answer. The preimage of $K(1,v_1)$ in $W$ holds $J$, and has some codimension $\nu_1\ge\nu^{\circ}$.

- If $K(1,v_1)$ is rich, replace $W$ by this preimage. Both $\nu'$ and $\dim W$ fall by $\nu_1$.
- If not, then $\nu_2\le 2\nu_1$, and we replace $W$ by the kernel of $\Upsilon$ on it. Now $\nu'$ falls by at least $\nu_1$ and $\dim W$ by $\nu_2$, so $3\nu'-\dim W$ still falls by at least $\nu_1$. The space $J$ loses at most $c\le\kappa$ dimensions, so its dimension still exceeds its height, and its rank is still at least 2.

In both cases lower $\hat{\nu}$ by $\nu^{\circ}$. In the second, lower it by one more if another line is rich, since then $\nu_1>\nu_2/2>\nu^{\circ}$.

Whether we stop depends on the answers. Thickness does not, and the new $(W,\hat{\nu})$ depends only on the samples used and on the case. So $`\mathrm{win}_t(W,\hat{\nu})`$ is at most the bound for stopping plus, if $W$ is thick, the mean of $`\mathrm{win}_{t+1}`$ summed over the cases. All these bounds are proportional to $Q^{\hat{\nu}}$. A step therefore contributes a factor $`(1+1/Q)\,\mathbb{E}Q^{-\nu^{\circ}}`$, which Lemma 8 bounds. On a $\xi$ that the lemma excludes we bound $Q^{-\nu^{\circ}}$ by 1. A packed step then adds $j/|K_t^{\circ}|$ to the mean, and an unpacked step $t$ with one set adds $ct/|K^{\circ}|$. With one set, the factors of a stop at time $t$ are at most those of $\Xi'$ with indices $t,\ldots,\ell-1$. With classes, bound a stop by the product $\prod(j_t/|K_t^{\circ}|+w'/|K|)$ from the proof of Lemma 6, in which an unpacked step counts as a factor with $j_t=0$. Finally, sum over the $\ell+1$ times of stopping. ∎

The exponent $\bar{\nu}$ is just $\nu$ if $\bar{A}$ leaves room for $j\ge 2\nu+\kappa+1$. The running example has less room. Its largest term has $\nu=174$ and $j=316$, where $\bar{\nu}=213$ takes the place of $2\nu=348$.

## 7. The staggered test

With two projections, one of them can go before the inner protocol and help the answer to name a fraction. On 54 parameter sets, this shortens $v$ by 33 to 41% against Theorem 1G with the same $n$, $k$ and $A$. The answer is a small part of a proof, so the gain is 2 to 4% on the block proofs in [the supplement](projected-quotient-staggered.md), which has the full statement and its proof.

Take one long sample with uniform $\psi$ (powers are not covered), a bound of $n\ge 2A$ columns, and no masks. After $v$, the verifier draws a uniform linear map $`\gamma_{-}:K\to B`$. It receives $`g_{-}\in B[X]_{<d}`$, which agrees at $x$ if $`g_{-}(x)=\gamma_{-}\mathrm{qu}(x)`$. Only then does $\Pi$ run. A uniform linear $`\gamma_{+}:K\oplus\mathcal{R}'\to B`$ and its response $`g_{+}`$ follow, and each query checks both responses on one column.

**Theorem 5 (staggered test, in summary).** Assume H1 to H3 of the supplement, fix a bound $e'$ on $\dim\mathcal{R}'$, and take $`\epsilon_1,\epsilon_{-},\epsilon_{+}`$ as displayed there. Except with probability $\epsilon_1$ over the sample, for each $v$, except with probability $`\epsilon_{-}`$ over $`\gamma_{-}`$, each $`g_{-}`$ names at most one candidate $`\varphi^{*}`$ with the following property. For every final claim of gap $c'$ with $\dim\mathcal{R}'\le e'$, except with probability $`\epsilon_{+}`$ over $`\gamma_{+}`$, if $`g_{-}`$ and some $`g_{+}`$ both agree on a set $S$ of $A$ points, then the conclusion of Theorem 1 holds.

Many fractions may now share the answer $v$. But two of them survive $`g_{-}`$ only if the whole plane that they span does. Apart from the zero projection, which we pay for once, that has probability at most $Q^{-e-\min(t,e)}$, where $t$ is the degree of the plane as the supplement defines it. A collision in Theorem 1 has probability about $Q^{-e}$. The price is one more round, a commitment that binds only from $`g_{-}`$ on, and an error of $Q^{-c'}$ in place of $Q^{-2c'}$ for a false final claim.

## 8. Tightness and limits

How much of our bounds is real? Here are four ways to cheat in our test of sections 2 and 5, taken without masks.

- **Points.** A response can interpolate any $k-1$ points, whatever the claim. So the threshold must be at least $k$.
- **False claims.** Keep honest rows, and add to $v'$ an element $v_0$ of order $c'$, if there is one. The error in the quotient word lies in $B[X]v_0$, which $\gamma$ kills with probability $Q^{-sc'}$. An answer $v$ that is off by an element of order $c$ likewise passes with probability $Q^{-sc}$.
- **Poles.** Take the rows $P/(X-\theta)$, with $\theta\in B$ and $\deg P\le k$, and claim their true values. The quotient words are $\Gamma(x)/(x-\theta)$, where $\Gamma$ is the polynomial in the proof of Lemma 4, here of degree at most $d$. A response agrees at every point other than $\theta$ if $\gamma\Gamma(\theta)=0$, which has probability at least $Q^{-s}$.
- **Length of the sample.** If more than $|\mathcal{R}|$ tuples of polynomials of degree below $k$ fit $A$ points each, then two of them share an answer, and both pass with it. By Elias's averaging argument, some word has at least $\binom{n}{A}Q^{k-A}(1-1/Q)^{n-A}$ such tuples. [Fenzi and Sanso](https://eprint.iacr.org/2025/2197) give this bound in their section 3, and Proposition 1 of [our page on the deep pin](deep-pin.md) applies it to a sample.

The first two need not be the cheapest cheats, but they already come close to the bounds of section 9. On its parameter sets, interpolation is only [3.4 to 13.9 bits](../../code/short-proofs/projected-quotient-testing/ranges.py) less likely to pass the queries than our bound allows. Counting grinding, a false claim costs [3 to 8 bits](../../code/short-proofs/projected-quotient-testing/short_samples.py) more than the target on the sets with short samples and $s=1$, and as little as [1.5 bits](../../code/short-proofs/projected-quotient-staggered/saving.py) more on the staggered ones.

For the length of the sample, the two sides are far apart. Take $n=2^{24}$, $k=256$, $A=360$, $Q=2^{32}$ and $s=2$. [We compute](../../code/short-proofs/projected-quotient-testing/ranges.py) that Elias's list forces 22 short samples of degree 4, whereas our bound needs 72 for an error of $2^{-132}$ (with packed classes and $w'=141$).

Several steps of the proof cannot be improved in general: [tests over small fields](../../code/short-proofs/projected-quotient-testing) attain the bounds of Lemma 2 (as applied to costs), Lemma 3(ii) and Lemma 4. Whether the first term of $`\epsilon_{\gamma}`$ is tight is open.

## 9. Parameter sets and uses

The proof systems in these notes use the test to open the commitment of one proof, which we call a *layer*. A layer has one oracle, often under several roots.

### The parameter sets

We evaluate the bounds on 191 parameter sets for layers, with ideal challenges. A set fixes the bits that it asks of the sample, the projection and the query points, and grinding supplies the rest of its target, which lies between 128 and 132 bits per round. For every set, [we confirm](../../code/short-proofs/projected-quotient-testing/integer_certificate.py) that the bounds above give those bits, with all rounding done against us, and [the supplement's code](../../code/short-proofs/projected-quotient-staggered) does the same for the staggered sets. Appendix A gives four sets in full. Layers of other shapes, such as those of [the commit-first block proof](commit-first-block-proof.md), have their figures on their own pages.

The theorems take these inequalities as their numerical hypotheses. For a layer with messages in the clear and one leaf per point, the oracle proof is an instance of the theorems provided two more conditions hold. The inner protocol has to be sound for fractions, and the later rounds and rebuilt responses have to satisfy the conditions of the two named lemmas of section 4 (for the staggered test, see also S5 of the supplement). For a layer with sorted trees and whole hashes, Hypothesis C is required too, where $n$ is the number of leaf positions available.

The table groups the sets by their samples, with [the ranges](../../code/short-proofs/projected-quotient-testing/ranges.py) of each group. Here $e$ is the number of symbols in the answer, which is $c\ell$ for short samples. The bits are those asked before grinding.

| Group | Sample | Sets | $k$ | $\log_2\frac{n}{k}$ | $\log_2Q$ | $s$ | $e/k$ | $A/k$ | Bits at the projection | Bits at the points | Theorems |
| --- | --- | --: | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | long | 62 | 160–1,500 | 11–18 | 20–28 | 2 | 1.09–1.48 | 1.45–1.60 | 111–117 | 102–113 | 1, 1G |
| 2 | long, masked | 13 | 185–774 | 7–9 | 16–20 | 2 | 0.81–1.16 | 1.30–1.50 | 116–120 | 112–118 | 1G |
| 3 | short, packed, classes | 13 | 384–1,167 | 9–16 | 32 | 1, 2 | 0.89–1.76 | 1.34–2.02 | 118–125 | 108–115 | 1G |
| 4 | short, packed, one set | 49 | 267–3,222 | 6–14 | 32 | 1 | 0.43–1.40 | 1.46–2.56 | 120–125 | 108–119 | 1G, 4 |
| 5 | long, staggered | 54 | 200–630 | 11–18 | 21–28 | 1+1 | 0.65–0.93 | 1.51–1.66 | 106–115 | 102–112 | 5 |

The sample is asked for 111 to 132 bits. So reaching 132 bits takes at most 21 bits of grinding at the sample, 26 at a projection and 30 at the points. The fold, described below, can also take 30. The sets with few query points grind the most. Across the table, a query is worth 1.78 to 1.94 times as many bits as at the Johnson bound. Group 4 shows what Theorem 4 is worth, since without it those sets [would need](../../code/short-proofs/projected-quotient-testing/short_samples.py) 24 to 47% more samples.

**Challenges.** The bounds take the challenges to have the following distributions, and apply to a verifier that draws them so.

- *Long samples.* The point $\xi$ is uniform in all of $K$, and we add $2Q^{-e/2}$ to the error for the subfields. Both $\psi$ and $\gamma$ are uniform, except that group 2 uses powers for $\psi$.
- *Short samples.* Here $c=c'=4$, and $\alpha_t$ and $\gamma$ are uniform. With one set, the verifier keeps $\xi_t$ out of the subfield of degree 2, for instance by rejecting. With classes, it forces some bits of the trace of $\xi_t$, from $K$ down to $B$, to a nonzero pattern that identifies $t$. Conjugates have the same trace and the subfield has trace 0, so this gives classes of generators.
- *The fold.* The verifier keeps $\zeta$ out of the subfields by rejecting, redrawing or forcing bits likewise. In groups 3 and 4 the fold meets a target of 132 bits with 10 to 13 bits of grinding, and $\gamma$ with 7 to 14. In the other groups its error depends on the polynomials that the inner protocol fixes. With bits packed as in [the deep pin](deep-pin.md), Theorem 3 [gives](../../code/short-proofs/projected-quotient-testing/fold_rounds.py) 102 to 120 bits before grinding in groups 1 and 5, taking in group 1 the $\mu$ that makes its two messages shortest.
- *Query points.* They are distinct in groups 1, 2 and 5. In groups 3 and 4 there is one in each of several blocks, or they are independent. For 19 sets the independent points come from the next power of two above $n$, and the verifier rejects the proof if one falls outside the domain. The bits in the table count those rejections, which [cost](../../code/short-proofs/projected-quotient-testing/ranges.py) an honest prover 1.5 to 8.1 bits of search beyond its grinding.
- *Masks.* Group 2 draws an invertible $\gamma_O$ independently, which the compiled theorems cover on paper, and in Lean only when it is fixed before $\gamma$. In groups 3 and 4, the check at a point has no mask term.
- *Expansion.* Long challenges are expanded from a whole label, as in section 4.

### Short seeds

When one layer proves the verifier of another, it is cheaper to expand the lower layer's challenges from seeds shorter than a label. Such a round can have a larger error than one with an ideal challenge, because a cheater may choose its rows knowing what every seed expands to. The next lemma pays for that with a union bound over everything that the cheater can choose.

**Lemma (seeds).** Let the challenge of round $l$ be $\mathrm{Ex}(\mathrm{sd})$, where sd is a uniform seed of $\varsigma$ bits. The public table Ex is drawn once for this round, and its entries are independent, each with the distribution of the challenge. Let every bad set of the round belong to a family of at most $2^{\mathsf{S}}$ sets of density at most $\epsilon_l$, fixed independently of Ex. Put $`\mathsf{u}_0=2^{\varsigma}\epsilon_l`$, and let $`\mathsf{u}\ge\mathsf{u}_0`$ satisfy

```math
\mathsf{u}\ln(\mathsf{u}/\mathsf{u}_0)-\mathsf{u}+\mathsf{u}_0\ge(\mathsf{S}+136)\ln 2.
```

- (i) Except with probability $2^{-136}$ over Ex, the IOP stays round-by-round knowledge sound, with $\mathsf{u}2^{-\varsigma}$ in place of $\epsilon_l$. These exceptions add up over the seeded rounds. If $a$ bits of earlier data select one of $2^a$ such tables, put $\mathsf{S}+a$ for $\mathsf{S}$.
- (ii) Take one long sample and one column for each point, with any mask coefficients fixed among the parameters or drawn with $\gamma$. Let $\mathcal{R}'=B[X]/M'$, with $M'$ monic of a fixed degree $e'$. Then $\mathsf{S}=(nw+(w+2)j)\log_2Q$ serves, with $j=0$ for the sample, $j=e$ for $`\gamma_{-}`$ and $j=e+e'$ for $\gamma$. For $`\gamma_{+}`$, take $j=e+e'$ and add $(e+d)\log_2Q$.

*Proof.* (i) The number of seeds that Ex sends into any one set is dominated by a binomial variable of mean $`\mathsf{u}_0`$. By Chernoff's bound, it reaches $\mathsf{u}$ with probability at most $`\exp(-\mathsf{u}\ln(\mathsf{u}/\mathsf{u}_0)+\mathsf{u}-\mathsf{u}_0)`$. Sum over the family, and call a seed bad if its challenge is. The family covers all values of earlier challenges, so these may be seeded too.

(ii) By the order of quantifiers in Theorems 1, 1G and 5, one bad set serves for each choice of the data before it. These are the rows ($nw$ symbols), then $\xi,\psi,v$ ($(w+2)e$ symbols), then $`\gamma_{-},g_{-}`$ ($e+d$), and then $M',\psi',v'$ ($(w+2)e'$). ∎

For a seeded round we ask that $`\mathsf{u}2^{-\varsigma-\mathsf{g}_l}`$ meet the target. A seed costs little once $`\mathsf{u}_0`$ is well above $\mathsf{S}$. At the projection of the running example, with one long sample, $\mathsf{S}$ is about $2^{30.5}$ and an ideal challenge has 125 bits. [We compute](../../code/short-proofs/projected-quotient-testing/seeds.py) that a seed of 160 bits loses 0.3 of them, one of 150 bits loses 4.1, and one of 140 bits loses 12.1. Applied to a real hash, the calculation rests on an idealization.

**Assumption (seeded layers).** The layer meets the hypotheses of (ii). The seed and the ground bits are fresh uniform bits, drawn after all the data that precede them in the transcript. The expansion is a table as in the lemma, outside the exceptional event, and at most $n$ bits of earlier data select it, which we add to $\mathsf{S}$.

The lemma bounds a round of the oracle proof, and does not cover a layer that hashes its messages. Neither Theorem 5 of [the page on terminals](recursive-backend-block-proof.md) nor Lemma Mix of [its options](terminal-proof-dials.md) covers challenges expanded from short seeds. Lemma 11 and Theorem 6 of [the tower of Keccak layers](../recursion/keccak-layer-tower.md) make a count of the same form for another protocol, together with a hash format.

### Where the test is used

| Proof | Samples | Where it is described |
| --- | --- | --- |
| One layer for R1CS over bits | long, as in group 1 | [The deep pin](deep-pin.md) |
| A wallet proof that stands alone | long, masked (group 2) | [A standalone wallet proof](standalone-leaf-proof.md) |
| A wallet proof with one tree | short, one set (group 4) | [A flat wallet proof](flat-wallet-proof.md) |
| A proof that a wallet proof is accepted | long, or short if a circuit is to verify it again | Appendix C of [short hash-based proofs](short-hash-proofs.md) |
| The last level of a multi-level block proof | short, one set | [The flat block proof](flat-block-proof.md) |
| A block proof in one layer | short | [The commit-first block proof](commit-first-block-proof.md) |
| A block proof in two or three layers | long; staggered, as in group 5, in the Keccak layers and in every layer for the recursive design | [The page on terminals](recursive-backend-block-proof.md) |

Bounding a complete proof takes several steps past the inequalities here. The pages in the table deal with those steps, some of them only by a sketch or a heuristic. These inequalities do not bear on the inner rounds, nor on the later rounds that merge the checks at the query points. Programs call a permutation or a compression function, not the random oracle, and a layer that proves the verifier of another proof treats the hash in that verifier as a fixed function.

## 10. Lean and related work

### What Lean checks

The [Lean development](../../lean/short-proofs/projected-quotient-testing) proves the main theorem (`main_theorem`) and Theorem 1 (`long_sample_names`) in full. It also has forms of Theorems 1G and 2 to 6 and of Lemmas 1 to 10, counting those of the supplement, and its README gives their names and hypotheses. It covers both readings, the commitment with its binding and its interactive completeness, rejected samples, and the four cheats of section 8 apart from Elias's bound. Other mask coefficients are covered too, though compiled only for a $\gamma_O$ that is fixed before $\gamma$. The non-interactive form, with expansion, is checked for one tree with one column for each point.

In Lean, probabilities are rational and running time is not modeled. The compilers take a sound inner protocol as a hypothesis, and the running example is shown to meet all the hypotheses of Theorem 2. With its grinding, 256-bit labels and unexpanded challenges, it is also an instance of the non-interactive form, with error $\mathcal{Q}/2^{128}+3\mathcal{Q}^2/2^{257}$ (`example_noninteractive`), and binds with the same error (`example_bound`). The format there is tailored to the proof, with each oracle output holding one value per kind of challenge and at most 37,000 bits in total (`format_short`, `format_long`). Broken forms provably fail: Theorem 1 without the gap, the fractions, the sample or the threshold, and the commitment without any one of four checks. The four named lemmas of sections 4, 5 and 9 are proved only on this page.

Lean also certifies the numerical inequalities for the running example, and for the sample, projection and query rounds of all 191 parameter sets. It takes their parameters and the bits asked before grinding as inputs.

### Related work

Using an out-of-domain value to single out one member of a list goes back to DEEP-FRI, in Theorem 4.1 of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). [Kattis, Panarin and Vlasov](https://eprint.iacr.org/2019/1400) use it in RedShift, and [Guo et al.](https://eprint.iacr.org/2024/1595) prove with it that DeepFold is binding (Theorem 4). In STIR, [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) bound the error by counting the pairs in the list (Lemma 4.5), and our pair term is a weighted form of that count. Their [WHIR](https://eprint.iacr.org/2024/1586) uses the same lemma, and checks the answer by sumcheck, without a quotient. LiftWHIR, by [Zhang et al.](https://eprint.iacr.org/2026/1561), and ReedWeave, by [Jia et al.](https://eprint.iacr.org/2026/2147), treat interleaved rows, and carry the sample and the claim through one combination. All of these work over the large field. So does ethSTARK, by [Ben-Sasson](https://eprint.iacr.org/2021/582), which adds a conjugate quotient. Several samples can take the place of one long sample. BEEP, by [Bloemen and Garreta](https://eprint.iacr.org/2026/2930), needs only a list-decodable code, and bounds the error of an affine fold after the samples by $2/Q$. [Frolov, Thaler, Yogev and Zheng](https://eprint.iacr.org/2026/3053) go beyond the Johnson bound for Reed–Solomon codes, with $O(\log L/\lambda)$ samples for a list of size $L\gg 2^{\lambda}$. Both bound the error of a later random combination of the rows, where we test the sample itself and accept fractions. [Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/outer-proof.md#fold-error-at-the-johnson-bound) uses five samples and an affine fold at the Johnson bound.

Our projection is the degree test of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573) (Theorem 1), which they also use in [SmallWood](https://eprint.iacr.org/2025/1085), applied to the coordinates of the quotients over $B$. By Lemma 5, it is a linear check of the kind that [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608) use in Ligero. Lemma 2, applied to costs, is Lemma 4.1 of [Jo](https://eprint.iacr.org/2026/1432) at cost 1, and Lemma 1 of [our page on polynomial multipliers](reed-solomon-polynomial-multipliers.md) at $j=l$. The block fold is that of [Eagen and Gabizon](https://eprint.iacr.org/2025/385)'s Mercury, and the packing is that of [Diamond and Posen](https://eprint.iacr.org/2024/504).

[Diamond and Gruen](https://eprint.iacr.org/2025/2010) and [Crites and Stewart](https://eprint.iacr.org/2025/2046) disprove conjectures about Reed–Solomon codes near capacity. Their counterexamples concern agreement with exact codewords, and do not conflict with our theorems, which extract fractions and allow an exponential list.

Within these notes, [the deep pin](deep-pin.md) has a narrower form of Theorem 1 with larger constants, [the standalone wallet proof](standalone-leaf-proof.md) has a form with masks, and [the random-modulus test](random-modulus-rows.md) avoids the extra round.

## Appendix A. Four parameter sets in full

Here is one set from each of groups 1 to 4, and the supplement has three from group 5. An error is given in bits, as $-\log_2$ of our bound, rounded down. Each is followed by the bits of grinding in that round, and the two together meet a target of 132. [We compute](../../code/short-proofs/projected-quotient-testing/integer_certificate.py) the errors of the sample, the projection and the query points in integer arithmetic. The table gives the bits that Lean also certifies (`table_rows_hold`), which at the sample are slightly fewer than the program finds.

| Group | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- |
| $n$ | $2^{20}$ | $3\cdot 2^{14}$ | $7\cdot 2^{20}$ | $23\cdot 2^{16}$ |
| $k,w,\log_2Q,s$ | 624, any, 20, 2 | 233, 114, 16, 2 | 448, 184, 32, 2 | 1165, 174, 32, 1 |
| Sample | $e=691$, uniform | $e=249$, powers | $\ell=110$, $w'=46$ | $\ell=201$, $w'=44$ |
| $A,r,r_0,c'$ | 904, 255, 2, 6 | 326, 90, 3, 8 | 609, 137, 1, 4 | 2582, 538, 3, 4 |
| Bits of $\epsilon',\epsilon''$ | 115.1, 122.7 | 120.0, 127.6 | 118.0, 125.6 | 128.5, 125.3 |
| Cap $\bar{\epsilon}$ | $\epsilon'$ | $\epsilon'$ | $\epsilon'$ | $`\mathrm{pr}_0`$ |
| Number of query points | 11 | 16 | 8 | 12 |
| Bits at the sample | 121 + 17 | 140 + 12 | 162 + 9 | 226 + 0 |
| Bits at the projection | 115 + 17 | 120 + 12 | 118 + 14 | 125 + 7 |
| Bits at the query points | 112 + 20 | 116.3 + 15.7 | 110 + 22 | 110 + 22 |

The query points are distinct in groups 1 and 2. Group 3 draws them independently from $2^{23}$ values, and the verifier rejects the proof if one falls outside the domain. Group 4 draws one in each of 12 blocks. The fold of section 4 has 122.2 + 10 bits in group 3 and 121.8 + 11 in group 4. The set from group 2 is the main set of the [standalone wallet proof](standalone-leaf-proof.md). The one from group 4 is that of the 28.1 kB [flat wallet proof](flat-wallet-proof.md), whose Appendix A gives 174 bits at the sample from a looser form of our bound.
