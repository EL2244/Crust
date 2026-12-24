# Ligero with polynomial challenges and rational openings

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, compresses its proofs with a discrete-logarithm argument, to [6.2 kB for a wallet's proof and 17.7 kB for the proof of a merged block](../../code/shared/tachyon-sizes). How short can a hash-based proof be, if its prover is willing to work hard?

We start from Ligero, in which the prover commits to a matrix whose rows should be the values of low-degree polynomials. A *proximity test* checks this: the prover sends a random combination of the rows, and the verifier spot-checks it against a few columns. A hard-working prover can evaluate its polynomials at millions of points, and then a handful of spot checks is enough. To get the full value of each, the test must stay sound even when the combination matches only a few hundred of those columns. A plain union bound shows that it does, if the prover sends many combinations. But on all but small statements, sending them undoes the gain.

Here the verifier combines the rows with random *polynomials* in place of random scalars. In our running example, two somewhat longer combinations then do the work of 185. The price is that the extractor recovers fractions where it would expect polynomials. We show that fractions serve as well.

The main result is Theorem 1, the soundness of the proximity test with polynomial challenges, which is proved in Lean. On it we build a non-interactive argument of knowledge for binary R1CS. The argument needs no setup, and we prove it secure against classical attackers in the random-oracle model. The table gives its expected size for a witness of $W$ bits and as many constraints. Beside it is [our estimate](#baselines-and-related-work) for the usual alternative, which folds the codeword over several rounds, as [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) do in WHIR. That estimate values each spot check by the standard Johnson-bound analysis, described below.

| Witness bits $W$ | $2^{17}$ | $2^{20}$ | $2^{22}$ | $2^{24}$ | $2^{25}$ | $2^{26}$ |
| --- | --- | --- | --- | --- | --- | --- |
| This argument, [computed](#parameters-and-costs) (kB) | 7.2 | 12.6 | 21.0 | 37.8 | 51.7 | 71.8 |
| Multi-round folding, estimated (kB) | 12.6 | 20.5 | 28.9 | 37.6 | 44.1 | 48.9 |

Both lines are in [profile P1](../../conventions.md#security-bounds), which means 256-bit digests and an error of at most $2^{-128}$ in each round. That error counts *grinding*, a proof of work that the prover must do to get a challenge. Both lines give the prover a *budget* of $2^{32}$ hash calls, within which ours streams a codeword of 8 to 40 GB. Up to $2^{25}$ bits, [our prover](#a-prototype) makes proofs of these sizes in 4 to 22 s on one core. Polynomial challenges are ahead on small statements, and multi-round folding catches up at about $2^{24}$ bits.

The argument is not zero-knowledge, and its verifier does work linear in $W$, so its natural place is a last layer. There it would be a *wrap*: a proof that the verifier of some longer proof accepts. But we [estimate](#what-a-wrap-can-gain) that a real hash-based verifier takes $2^{25}$ to $2^{26.5}$ witness bits, which is past the crossover. That makes a wrap of 52 to 85 kB, against 51.8 kB measured for the last wrap of [our BLAKE3 proof system](blake3-leaf-proof.md). To reach the small sizes, a wrap needs a relation that commits to fewer bits than it has gates, and [the tower of Keccak layers](../recursion/keccak-layer-tower.md) takes that route.

## The idea

### Ligero at a very low rate

In the Ligero argument of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), the prover packs its witness into $r$ polynomials of degree below $k$ over a field $F$. It evaluates each at $n$ points, which gives a matrix of $r$ *rows* and $n$ *columns*, and it commits to the columns with a Merkle tree. The ratio $k/n$ is the *rate*. To test that the rows really are polynomials, the verifier picks a random multiplier for each. The prover's *response* is that combination of the rows, sent in full as a polynomial. The verifier then reads a few random columns and checks the response against them.

Suppose that we can extract a witness from any prover whose answers are consistent with more than $a$ columns. Then a cheater survives each column with probability at most $a/n$, so a column is worth $\log_2(n/a)$ bits of soundness. The proximity gaps of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) give $a\approx\sqrt{nk}$, the *Johnson bound* ([Chapter 6](../../06-short-proofs.md) has the background). The best that we could hope for is $a=k$, since any $k$ columns can be interpolated. That would double the worth of a column.

Our running example is the proof for $W=2^{20}$. It has $r=179$ rows with $k=245$, evaluated at all $n=2^{24}$ points of a 24-bit field. At the Johnson bound, $a$ is about 64,000 and a column is worth 8.0 bits. We will reach $a=667$, where a column is worth 14.6 bits. Grinding before the columns are chosen supplies about 26 of the 128 bits. The rest then take 7 columns in place of 13, at about 1.2 kB for each column with its Merkle path.

### A union bound, and its price

For the proximity test alone, there is a simple way to get all the way down to $k$. Fix $k+1$ columns on which some row is not a polynomial of degree below $k$. A random combination of the rows looks like such a polynomial there with probability $1/|F|$. If the verifier asks for $\eta$ independent combinations, the probability is $1/Q$, where $Q=|F|^{\eta}$. So the probability that any such set of columns can pass is at most

```math
\binom{n}{k+1}\Big/Q.
```

This is the degree-enforcing commitment of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573), on which they build [SmallWood](https://eprint.iacr.org/2025/1085), with the bound that they state in Theorem 1 of [CAPSS](https://eprint.iacr.org/2025/061). [Baum et al.](https://eprint.iacr.org/2023/996) use the same count for VOLE-in-the-head.

It works very well when $k$ is small. But the binomial has about $k\log_2(n/k)$ bits, and the responses have $k\log_2Q$ bits in all, so their length grows as $k^2$. In our example the binomial is about $2^{4300}$. Paying for it takes $\eta=185$ responses, or 136 kB.

### Polynomial challenges

Let each multiplier be a random polynomial of degree below $e$. It has as much entropy as $e$ scalars, yet the response has only $k+e-1$ coefficients, where $e$ separate responses would have $ek$. In effect the prover takes those $e$ responses, multiplies them by $1,X,\ldots,X^{e-1}$, and adds them up, so that they overlap almost entirely. Ligero already forms such products when it tests linear constraints. Testing proximity with them is the idea of Polygero, by [Frigo and shelat](https://eprint.iacr.org/2026/2481).

The simplest cheater fills one row with garbage and hopes that its multipliers will be zero. That had probability $1/Q$, and now has probability $Q^{-e}$. So we might hope for the bound $\binom{n}{k+1}Q^{-e}$. Our example takes $e=93$ and $\eta=2$, which makes $Q^e=2^{4464}$. Its two responses come to 2.0 kB in place of 136 kB.

The whole proof is then 12.6 kB. With scalar challenges, retuned to the smaller $k$ that suits them, it is 27.1 kB. For Ligero at the Johnson bound, [an optimistic estimate](../../code/short-proofs/ligero-polynomial-challenges/baselines.py) is 18.4 kB. That is the best of our baselines at this size, and polynomial challenges gain a factor of about 1.5 on it.

The target bound is not quite true, because polynomial multipliers allow a new way to cheat.

**Remark 1 (denominators do occur).** Take $x_0\in F$ outside the evaluation domain, let the first row be $1/(x-x_0)$, and let the others be zero. No polynomial of degree below $k$ matches the first row at more than $k$ points. Yet with probability $1/Q$, all $\eta$ of its multipliers vanish at $x_0$. Their quotients by $X-x_0$ are then responses that agree with every column. The same goes for any rows $g_i(x)/(x-x_0)$ with $\deg g_i\le k$ and $g_1(x_0)\ne 0$. If the domain is all of $F$, the cheater gives up the one column at $x_0$. In our example $1/Q=2^{-48}$, which is far too large to ignore.

### Living with fractions

Clearing a denominator of degree $d$ puts up to $d$ conditions on each combination, so we can hope to rule out large denominators. We concede the small ones. Theorem 1 says that, unless the challenge was unlucky, if a response matches enough columns, then on those columns the rows are fractions $g_i/p$. They share one denominator, whose degree is at most a parameter $s$. In our example $s=179$.

A fraction has values, just as a polynomial does. So we keep the witness in the values of the rows at some fixed points, and the extractor evaluates the fractions there. That fails only if $p$ vanishes at one of those points, and one more random check catches such a pole.

Something very like this happens over the integers. In Sharp, [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153) test that many values are small by taking a combination with large integer multipliers, and conclude that the values are fractions with a small common denominator. [Beullens and Seiler](https://eprint.iacr.org/2022/1341), in LaBRADOR, and [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316), in Zinc, also let the extractor return fractions, over other rings.

## The proximity theorem

This section holds for any finite field $F$. Write $`F[X]_{<d}`$ for the polynomials of degree below $d$, with $\deg 0=-\infty$. Fix $k,e,r,\eta\ge 1$ and $s\ge 0$, and put $N=k+e-1$ and $Q=|F|^{\eta}$.

The committed *word* is any list of pairs $`(x_{\alpha},v_{\alpha})\in F\times F^r`$, one for each *position* $\alpha\in[n]$. Here $`x_{\alpha}`$ is an evaluation point and $`v_{\alpha}`$ is the column there. The theorem lets evaluation points repeat, so for a set $S$ of positions we write $`|S|_x`$ for the number of distinct $`x_{\alpha}`$ with $\alpha\in S$.

A challenge is $c=(c^{(1)},\ldots,c^{(\eta)})$, where each $`c^{(l)}\in F[X]_{<e}^r`$ has one multiplier for each row. A response is $`z\in F[X]_{<N}^{\eta}`$, and its *agreement set* is

```math
E(c,z)=\Big\{\alpha:\ z^{(l)}(x_{\alpha})=\sum_ic_i^{(l)}(x_{\alpha})\,v_{\alpha,i}\ \text{ for all }l\Big\}.
```

An *opening* of a set $E$ of positions writes the rows there as fractions. It is a tuple of polynomials $(p,g_1,\ldots,g_r)$ with $p\ne 0$, $\deg p\le s$ and $\deg g_i\le s+k-1$, such that $`p(x_{\alpha})v_{\alpha,i}=g_i(x_{\alpha})`$ for all $\alpha\in E$ and all $i$. A challenge is *bad* if some response has $`|E(c,z)|_x>N+s`$ although $E(c,z)$ has no opening.

**Theorem 1 (proximity).** For any word, a uniform challenge is bad with probability at most

```math
\varepsilon_1=\binom{n}{N+s+1}Q^{-(s+1)}+Q^{-re}+\sum_{j=1}^{r-1}\ \sum_{\omega=0}^{s-je}\binom{n}{k-1+(j+1)(\mu_{\omega}+1)+\omega}Q^{-(je+\omega)},
```

where $`\mu_{\omega}=\min(\omega,e-1)`$.

The first term is a union bound over sets of $N+s+1$ positions. A response can match $N$ of them by interpolation, and the other $s+1$ are conditions on the challenge. In our example there are about $2^{8488}$ such sets and $Q^{s+1}=2^{8640}$, so this term is about $2^{-152}$. The other terms cover sets whose conditions are dependent even though there is no opening, as happens in the example when a single row is garbage. The term with $j=1$ and $\omega=0$ is the target $\binom{n}{k+1}Q^{-e}$. In the example these other terms total less than $2^{-160}$.

The theorem needs every coefficient of the challenge to be uniform, and does not cover powers of a single challenge. [The seeded form of the test](seeded-polynomial-pin.md) derives its multipliers from a short seed, and [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) has related bounds for uniform and seeded ones.

### Relations among the rows

A challenge and its response give linear relations $\sum_ic_iv_i=z$ among the rows, with polynomial coefficients, that hold on the agreement set. The proof looks at all the relations that hold on that set. If there are $r$ independent ones of low enough degree, Cramer's rule solves them for the rows, and the solution is an opening. If there are not, the challenge has landed in a small subspace. That subspace is determined by only a few positions, so we can afford a union bound over all of them.

A candidate relation is a vector $b=(f,g)\in F[X]^r\times F[X]$. Since honest rows have degree up to $k-1$, we discount the degree of $g$ by that much, and define the *norm*

```math
\Vert b\Vert=\max(\deg f_1,\ldots,\deg f_r,\ \deg g-k+1).
```

A nonzero vector has norm at least $1-k$, and $\Vert hb\Vert=\deg h+\Vert b\Vert$ for a polynomial $h$. For $t\ge 0$, the space $\mathcal{V}(t)$ of vectors of norm below $t$ has dimension $(r+1)t+k-1$ over $F$.

The relation $b$ holds at position $\alpha$ if the functional $`\phi_{\alpha}(b)=\sum_if_i(x_{\alpha})v_{\alpha,i}-g(x_{\alpha})`$ vanishes. Let $`\mathcal{M}_S`$ be the set of relations that hold at every position of $S$. It is an $F[X]$-module, because $`\phi_{\alpha}(hb)=h(x_{\alpha})\phi_{\alpha}(b)`$. Let $U_S(t)$ be the set of its elements of norm below $t$. The codimension of $U_S(t)$ in $\mathcal{V}(t)$ is the rank of the functionals $`\{\phi_{\alpha}:\alpha\in S\}`$ restricted to $\mathcal{V}(t)$.

Such a module is the polynomial analogue of a lattice. It always has a perfectly reduced basis, in which leading terms never cancel. This is classical ([Popov](https://doi.org/10.1137/0310020), 1972), and the proof is short.

**Lemma 1 (reduced basis).** There are $`b_0,\ldots,b_r\in\mathcal{M}_S`$, with norms $m_0,\ldots,m_r$, that generate $`\mathcal{M}_S`$ and satisfy $\Vert\sum h_ib_i\Vert=\max_i(\deg h_i+m_i)$ for all $h_i\in F[X]$. Hence they are independent over $F[X]$, and $\dim U_S(t)=\sum_i\max(t-m_i,0)$.

*Proof.* For an integer $t$, let $`\mathrm{ld}_t(b)\in F^{r+1}`$ list the coefficients of $X^t$ in the $f_i$ and of $X^{t+k-1}$ in $g$, taking negative powers to have coefficient 0. If $\Vert b\Vert\le t$, then $`\mathrm{ld}_t(b)\ne 0`$ exactly when $\Vert b\Vert=t$.

Let $`\mathcal{L}_t=\mathrm{ld}_t(U_S(t+1))`$, a subspace of $F^{r+1}$. These subspaces increase with $t$, since $`\mathrm{ld}_{t+1}(Xb)=\mathrm{ld}_t(b)`$. They are zero for $`t<1-k`$. They are all of $F^{r+1}$ for large $t$, because $`\mathcal{M}_S`$ contains every vector whose entries are multiples of $`\prod_{\alpha\in S}(X-x_{\alpha})`$. Extending bases one level at a time gives a basis $\bar b_0,\ldots,\bar b_r$ of $F^{r+1}$ and integers $m_i$ such that $`\{\bar b_i:m_i\le t\}`$ is a basis of $`\mathcal{L}_t`$ for every $t$. Pick $b_i\in U_S(m_i+1)$ with $`\mathrm{ld}_{m_i}(b_i)=\bar b_i`$. Then $\Vert b_i\Vert=m_i$.

Let the $h_i$ be not all zero, and put $t=\max_i(\deg h_i+m_i)$. Then $`\mathrm{ld}_t(\sum h_ib_i)`$ is a combination of the $\bar b_i$ whose indices attain $t$, weighted by the leading coefficients of those $h_i$. This is nonzero, so the norm is $t$.

To see that the $b_i$ generate, take a nonzero $`b\in\mathcal{M}_S`$ of norm $t$, and write $`\mathrm{ld}_t(b)=\sum_{m_i\le t}\beta_i\bar b_i`$. Then $b-\sum\beta_iX^{t-m_i}b_i$ lies in $`\mathcal{M}_S`$ and has smaller norm. The norms of nonzero vectors are bounded below, so repeating this step ends at the zero vector. Finally $`U_S(t)=\{\sum h_ib_i:\deg h_i<t-m_i\}`$, which gives the dimension. ∎

### Proof of Theorem 1

Say that a challenge $c$ *hits* a subspace $U\subseteq\mathcal{V}(e)$ if each of its $\eta$ vectors $c^{(l)}$ is the $f$ part of some element of $U$. If $U$ is fixed and has dimension $re-\rho$, then those $f$ parts form a subspace of $`F[X]_{<e}^r`$ of codimension at least $\rho$. So a uniform challenge hits $U$ with probability at most $Q^{-\rho}$.

We list three families of subspaces, one for each part of $\varepsilon_1$. They depend only on the word.

1. The space $U_S(e)$, for each $S$ with $|S|=N+s+1$ and $\dim U_S(e)=re-s-1$.
2. The zero space.
3. For $`1\le j<r`$ and $\omega\ge 0$ with $je+\omega\le s$, and for each $S$ with $`|S|=k-1+(j+1)(\mu_{\omega}+1)+\omega`$, the space $U'$ of the vectors of norm below $e$ in the module generated by $`U_S(\mu_{\omega}+1)`$, provided that $\dim U'=re-je-\omega$.

By the union bound, $c$ hits a listed space with probability at most $\varepsilon_1$. It remains to show that if $E=E(c,z)$ has $`|E|_x>N+s`$, then either $c$ hits a listed space or $E$ has an opening.

Each pair $(c^{(l)},z^{(l)})$ lies in $U_E(e)$, so $c$ hits $U_E(e)$ and every space that contains it. Put $\rho=re-\dim U_E(e)$, the number of conditions that $E$ puts on each $c^{(l)}$. Since $\dim\mathcal{V}(e)=re+N$, the functionals of $E$ have rank $N+\rho$ on $\mathcal{V}(e)$.

*Many conditions: $\rho>s$.* Choose a set $S\subseteq E$ of $N+s+1$ positions whose functionals are independent on $\mathcal{V}(e)$. Then $U_S(e)$ is in family 1, and it contains $U_E(e)$.

*Few conditions: $\rho\le s$.* Take the basis of Lemma 1 for $E$. Every $m_i$ is at least 0. Indeed, a relation of negative norm has $f=0$ and $`\deg g<k-1`$, and this $g$ vanishes at more than $N\ge k$ points, so it is zero. Call $b_i$ *short* if $`m_i<e`$. Let $r-j$ be the number of short vectors, so that $-1\le j\le r$, and let $\omega\ge 0$ be the sum of their norms. Lemma 1 gives $\dim U_E(e)=(r-j)e-\omega$, and so

```math
\rho=je+\omega.
```

Each missing short vector costs $e$ conditions, and each unit of norm costs one. There are four cases.

- **If $j=0$, there is an opening.** Write the $r$ short vectors as the rows of a matrix $(\Gamma\mid\gamma)$, where $\Gamma$ is $r\times r$ and $\gamma$ is a column. Let $p=\det\Gamma$, and let $g_i$ be the determinant of $\Gamma$ with column $i$ replaced by $\gamma$. Each term of a determinant takes one entry from each short vector, so $\deg p\le\omega\le s$ and $\deg g_i\le\omega+k-1$. For $\alpha\in E$ we have $`\gamma(x_{\alpha})=\Gamma(x_{\alpha})v_{\alpha}`$, and linearity of the determinant in column $i$ gives $`g_i(x_{\alpha})=v_{\alpha,i}\,p(x_{\alpha})`$. It remains to see that $p\ne 0$. Otherwise each $g_i$ vanishes at more than $N+s\ge s+k$ points, and is zero. Then every $r\times r$ minor of $(\Gamma\mid\gamma)$ vanishes, although the short vectors are independent.
- **If $`1\le j<r`$, the challenge hits family 3.** Put $`\mu=\mu_{\omega}`$. The short norms are at most $\omega$ and at most $e-1$, hence at most $\mu$, while the other norms are at least $e\ge\mu+1$. So $\dim U_E(\mu+1)=(r-j)(\mu+1)-\omega$, and its codimension in $\mathcal{V}(\mu+1)$ is $k-1+(j+1)(\mu+1)+\omega$. Choose a set $S\subseteq E$ of that many positions whose functionals are independent on $\mathcal{V}(\mu+1)$. Then $U_S(\mu+1)=U_E(\mu+1)$. By Lemma 1 this space contains the short vectors and consists of combinations of them, so it generates the same module as they do. By Lemma 1 again, $U_E(e)$ is the part of that module of norm below $e$. So $U_E(e)$ is the space $U'$ of this $S$, and it has dimension $re-je-\omega$.
- **If $j=r$, the challenge hits family 2,** because $U_E(e)=0$.
- **The case $j=-1$ is impossible.** Take $`t\ge\max(e,|E|_x)`$. With all $r+1$ vectors short, the codimension of $U_E(t)$ in $\mathcal{V}(t)$ is $k-1+\omega$. It is also at least $`|E|_x`$, because the values of $`g\in F[X]_{<t+k-1}`$ at $`|E|_x`$ distinct points are independent. So $`\rho=\omega-e\ge|E|_x-N>s`$, a contradiction. ∎

### How long is the response?

Put $`\ell=\log_2(2.72\,n/k)`$, so that a union bound over sets of $t\ge k$ positions costs at most $\ell t$ bits. Put $\Lambda=\log_2Q$, the bits that each condition earns. With scalar challenges ($e=1$ and $s=0$), Theorem 1 gives $\binom{n}{k+1}/Q+Q^{-r}$. This needs $\Lambda\approx k\ell$, and a response of about $k^2\ell$ bits. With polynomial challenges, about $`3.73\,k\ell`$ bits are enough when $k$ is large and $n\ge k^{1.74}$. The response in our example has $`3.8\,k\ell`$ bits.

**Corollary 1 (length of the response).** If $`e\le s<2e`$, then

```math
\varepsilon_1\le 2^{\ell(N+s+1)-\Lambda(s+1)}+2^{-\Lambda re}+e\cdot\max\big(2^{\ell(k+1)-\Lambda e},\,2^{\ell(k+1+3(s-e))-\Lambda s}\big).
```

- (i) Let $\Lambda=y\ell$ with $`3/2<y\le 3`$. Fix any $\delta>1/(2y-3)$, and $\beta$ with $`\max\big(\delta,(1+\delta)/(y-1)\big)<\beta<2\delta`$. With $e=\delta k$ and $s=\beta k$, rounded, $\varepsilon_1=2^{-\Omega(k\ell)}$ as $k$ grows. The response has $`(1+\delta)y\,k\ell`$ bits, up to lower-order terms.
- (ii) This length approaches $(2+\sqrt{3})k\ell$ at $y=(3+\sqrt{3})/2$, as $\delta\to 1/\sqrt{3}\approx 0.577$ and $\beta\to 2\delta$.
- (iii) Distinct evaluation points force $\Lambda\ge\log_2n$. With them, the choice $\Lambda=y\ell$ is available only if $n\ge(k/2.72)^{y/(y-1)}$, and this exponent is $\sqrt{3}$ at the optimum. At a fixed rate $k/n$, the shortest response with $\varepsilon_1=2^{-\Omega(k)}$ has $\Theta(k\log n)$ bits.

*Proof.* For $t\ge k$ we have $`\binom{n}{t}\le(2.72\,n/t)^t\le 2^{\ell t}`$. The double sum has at most $e$ terms, all with $j=1$ and $\omega\le s-e\le e-1$, so that $`\mu_{\omega}=\omega`$. Their exponent $\ell(k+1+3\omega)-\Lambda(e+\omega)$ is linear in $\omega$, and so is largest at an endpoint. This gives the displayed bound.

(i) There is room for $\beta$, because $`1+\delta<2\delta(y-1)`$ is equivalent to $\delta>1/(2y-3)$. Divided by $k\ell$, the four exponents tend to

```math
1+\delta-\beta(y-1),\qquad -yr\delta,\qquad 1-\delta y,\qquad 1-3\delta+(3-y)\beta.
```

All are negative: the first by the choice of $\beta$, the third because $2y-3\le y$, and the fourth because it is at most $1-\delta(2y-3)$.

(ii) Put $u=2y-3$ and let $\delta\to 1/u$. Then $(1+\delta)y\to(u+4+3/u)/2$, which is least at $u=\sqrt{3}$.

(iii) With distinct points, $n\le|F|\le Q$. The inequality $y\ell\ge\log_2n$ says that $`(2.72\,n/k)^y\ge n`$, which is the stated condition. When it holds, $\ell$ grows with $k$, and taking $\eta=1$ and $|F|=2^{\lceil y\ell\rceil}$ loses only a lower-order term, because $\varepsilon_1$ decreases in $Q$. At a fixed rate the response has $N\Lambda\ge k\log_2n$ bits. Conversely, $\ell$ is then constant, so $\Lambda=\lceil\log_2n\rceil\ge 3\ell$ for large $n$, and the parameters for $y=3$ give $O(k\log n)$ bits. ∎

## The commitment

We now turn the test into a commitment that can answer linear questions about its contents. It uses two fields. The rows stay over a small field $`F=\mathbb{F}_{2^L}`$. The committed data live in an extension $`K=\mathbb{F}_{2^{\kappa}}`$, where $\kappa=DL$ and $D\ge 2$, and $K$ also supplies the challenges of the rounds that check the constraints. In our example $L=24$ and $D=5$, so $K$ has 120 bits, and 9 to 13 bits of grinding in each of those rounds bring its error below $2^{-128}$.

Assume that $D\mid k$, $e\le k-1$ and $k\le n=2^h\le|F|$, and fix distinct evaluation points $x_1,\ldots,x_n\in F$. Put $J=k/D$. Fix $\zeta_1,\ldots,\zeta_J\in K$, each of degree $D$ over $F$, with distinct minimal polynomials $M_1,\ldots,M_J$, and let $M=\prod_jM_j$, which has degree $k$. Evaluation at $\zeta_j$ identifies $F[X]/M_j$ with $K$. So by the Chinese remainder theorem, $`f\mapsto(f(\zeta_j))_j`$ is an $F$-linear bijection from $`F[X]_{<k}`$ to $K^J$: a row holds $J$ elements of $K$, as its values at the $\zeta_j$. For any array $\psi\in K^{r\times J}$, write $`\tilde{\psi}_i\in F[X]_{<k}`$ for the polynomial with $`\tilde{\psi}_i(\zeta_j)=\psi_{ij}`$ for all $j$.

**To commit** to an array $\xi\in K^{r\times J}$, the prover fixes the word $`v_{\alpha}=(\tilde{\xi}_i(x_{\alpha}))_i`$, receives a challenge $c$, and sends the response $`z^{(l)}=\sum_ic_i^{(l)}\tilde{\xi}_i`$. The response is part of the commitment. The word alone does not bind the prover, who could put different polynomials on different sets of positions.

**To prove a claim** $\langle\psi,\xi\rangle=y$, where $`\langle\psi,\xi\rangle=\sum_{i,j}\psi_{ij}\xi_{ij}`$, we use Ligero's *linear test*. The prover sends $`z'=\sum_i\tilde{\psi}_i\tilde{\xi}_i`$, which has degree below $2k-1$. The verifier checks that $\sum_jz'(\zeta_j)=y$, and it checks both $z$ and $z'$ against the columns that it reads. With $E=E(c,z)$, the positions that would pass are

```math
\mathrm{Pass}=\Big\{\alpha\in E:\ z'(x_{\alpha})=\sum_i\tilde{\psi}_i(x_{\alpha})v_{\alpha,i}\Big\}.
```

With a denominator cleared, the equation for $z'$ has degree at most $2k-2+s$. This sets our threshold,

```math
a=2k-2+s,
```

which is at least $N+s$ because $e\le k-1$. It is 667 in our example, and about $3.15k$ at the optimum of Corollary 1.

**The extractor** sorts each commitment $(v,c,z)$ into one of three *outcomes*. The outcome is *far* if $|E|\le a$ or $E$ has no opening. Otherwise the fractions can be found from just a few positions. Let $E'$ be the first $\min(|E|,2s+k)$ elements of $E$. Compute an opening of $E'$ by a fixed deterministic procedure, and divide it by the greatest common divisor of its entries, to get $`(p^{*},g^{*})`$. Then:

- If $`p^{*}(\zeta_j)\ne 0`$ for all $j$, the outcome is *regular*, and the extracted array is $`\xi_{ij}^{*}=g_i^{*}(\zeta_j)/p^{*}(\zeta_j)`$.
- Otherwise the outcome is a *pole*, at the first $j$ with $`p^{*}(\zeta_j)=0`$. We record the numerators there, $`\pi=(g_i^{*}(\zeta_j))_i\in K^r`$.

The next lemma says that a prover who passes at more than $a$ positions is held to the array $`\xi^{*}`$. The only escape is a pole, and then the weights $\psi$ must happen to cancel it.

**Lemma 2 (opening).** Suppose that $c$ is not bad, and take any $\psi\in K^{r\times J}$ and any $`z'\in F[X]_{<2k-1}`$. If $|\mathrm{Pass}|>a$, then either the outcome is regular and $`\sum_jz'(\zeta_j)=\langle\psi,\xi^{*}\rangle`$, or it is a pole at $j$ and $`\sum_i\psi_{ij}\pi_i=0`$. At any pole, $\pi\ne 0$.

*Proof.* We have $|E|>a\ge N+s$ and $c$ is not bad, so $E$ has an opening and the outcome is not far.

First we check that the fractions found on $E'$ are those of an opening $(p,g)$ of all of $E$. Let $(p',g')$ be the chosen opening of $E'$. If $E'=E$, take $(p,g)=(p',g')$. Otherwise take any opening of $E$. The polynomial $`pg'_i-p'g_i`$ has degree at most $2s+k-1$ and vanishes at the $2s+k$ points of $E'$, so it is zero. Either way, $`g_i/p=g_i^{*}/p^{*}`$ in $F(X)$.

The polynomial $`pz'-\sum_i\tilde{\psi}_ig_i`$ has degree at most $s+2k-2=a$ and vanishes on $\mathrm{Pass}$, so it is zero. Hence

```math
p^{*}z'=\sum_i\tilde{\psi}_ig_i^{*}.
```

Evaluate this at $\zeta_j$. In the regular case it gives $`z'(\zeta_j)=\sum_i\psi_{ij}\xi_{ij}^{*}`$ for every $j$. At a pole the left side is zero, and the right side is $`\sum_i\psi_{ij}\pi_i`$. Finally, if $\pi$ were zero, $M_j$ would divide $`p^{*}`$ and every $`g_i^{*}`$, but they have no common factor. ∎

The extractor is efficient. When $k=O(re)$, as in all our parameter sets, computing $E$ takes $O(\eta ren)$ operations in $F$. For each row, the existence of $g_i$ on $E'$ amounts to at most $s$ linear conditions on the coefficients of $p$, so the rest takes $O(r(k+s)^3)$. The extractor need not test whether all of $E$ has an opening. It outputs $`\xi^{*}`$ whenever the recipe yields one.

## The oracle proof

Next we reduce a constraint system to one linear claim about the committed array. In this section the verifier has oracle access to the word. The following section replaces the oracle by a Merkle tree.

The relation is binary R1CS. Its *index* is three matrices $`A,B,C\in\mathbb{F}_2^{2^{\nu}\times W}`$ with $\nu\ge 1$, fixed independently of the random oracle. A statement $\mathsf{st}$ determines offsets $`o_A,o_B,o_C\in\mathbb{F}_2^{2^{\nu}}`$. For $`w\in\mathbb{F}_2^W`$ put $u_A=Aw+o_A$, and define $u_B$ and $u_C$ likewise. The vector $w$ is a witness if $`u_{A,b}\,u_{B,b}=u_{C,b}`$ for every $`b\in\{0,1\}^{\nu}`$. We take $W=rkL$, the capacity of the commitment, and pad a shorter witness with variables that no constraint reads.

### From constraints to one linear claim

**Packing.** Fix a basis $`\epsilon_0,\ldots,\epsilon_{\kappa-1}`$ of $K$ over $`\mathbb{F}_2`$. Index the bits of the witness as $`w_{ij,b}`$, and commit to $`\xi_{ij}=\sum_bw_{ij,b}\epsilon_b`$. This is a bijection from $`\mathbb{F}_2^W`$ to $K^{r\times J}$, so whatever array the extractor finds is a string of bits, and no check for that is needed. To undo the packing, let $`\theta_0,\ldots,\theta_{\kappa-1}`$ be the trace-dual basis, and let $\mathrm{Fr}(y)=y^2$ be the Frobenius automorphism of $K$, which has order $\kappa$ and acts on arrays entry by entry. Each bit is a trace:

```math
w_{ij,b}=\sum_{m=0}^{\kappa-1}\mathrm{Fr}^m(\theta_b\xi_{ij}).
```

**Zerocheck.** Put $\mathrm{eq}(Y,b)=\prod_i\big(b_iY_i+(1-b_i)(1-Y_i)\big)$, and write $\hat{u}(Y)=\sum_b\mathrm{eq}(Y,b)u_b$ for the multilinear extension of a vector indexed by the cube $`\{0,1\}^{\nu}`$. The constraints say that $`P=\hat{u}_A\hat{u}_B-\hat{u}_C`$ vanishes on the cube. The verifier tests this by a sumcheck of $\sum_b\mathrm{eq}(\tau,b)P(b)=0$ at a random $\tau$, in the economical form of [Gruen](https://eprint.iacr.org/2024/108). What remains is a claim $`\sum\varphi_{ij,b}\,w_{ij,b}=y_0`$, with known weights $`\varphi_{ij,b}\in K`$.

**Descent.** That claim is linear in the bits, but the commitment answers only claims that are linear in $\xi$ over $K$. Substituting the traces gives a claim about all $\kappa$ conjugates $\mathrm{Fr}^m\xi$, and we must get down to one. Suppose that there were just two, so that the claim read

```math
\langle\psi^{(0)},\xi\rangle+\langle\psi^{(1)},\mathrm{Fr}\,\xi\rangle=y_0.
```

The second term is the square of $\langle\mathrm{Fr}^{-1}\psi^{(1)},\xi\rangle$, which is linear in $\xi$. The prover sends that value, and the verifier deduces the value of the first term. It now has two linear claims, and it merges them with random weights.

In general, each round divides the number of conjugates by one prime factor of $\kappa$. This iterates the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504) along a tower of fields. For $\kappa=120=2\cdot 2\cdot 2\cdot 3\cdot 5$ the prover sends $1+1+1+2+4=9$ elements of $K$, where a single round would take 119. Write $\kappa=\kappa_1\cdots\kappa_T$ as a product of primes, and put $d_0=1$ and $d_t=\kappa_1\cdots\kappa_t$. The conjugates left after $t$ rounds are those with exponents in $`I_t=\{0\le m<\kappa:d_t\mid m\}`$.

**Pole check.** By Lemma 2, a prover with a pole at $j$ needs the final weights to satisfy $`\sum_i\psi_{ij}\pi_i=0`$. Weights that come from the constraints might allow this, for instance on padding that no constraint reads. So the verifier mixes in one more claim, which gives each row $i$ a uniform weight $u_i$. Lemma 6.13 of Zinc+, by [Abdugafarov et al.](https://eprint.iacr.org/2026/855), is the same step over the integers.

### The protocol

The verifier will read $q\le k-1$ columns. Every challenge is uniform. Steps 3 and 5 repeat, so there are $R=\nu+T+4$ rounds in all, and we call rounds 2 to $R-1$ the *algebraic rounds*.

1. **Word.** The prover sends the oracle $v\in(F^r)^n$. The challenge is $c$.
2. **Response.** The prover sends $`z\in F[X]_{<N}^{\eta}`$. The challenge is $\tau\in K^{\nu}$, for the zerocheck, and $u\in K^r$, for the pole check. The zerocheck's running claim starts at $`\mathrm{cl}_0=0`$.
3. **Zerocheck, for $i=1,\ldots,\nu$.** Let $`P_i(Y)=\sum_b\mathrm{eq}(\tau_{>i},b)\,P(\rho_1,\ldots,\rho_{i-1},Y,b)`$, summed over $`b\in\{0,1\}^{\nu-i}`$. It has degree at most 2, and the prover sends its coefficients $f_1$ and $f_2$. The challenge is $\rho_i\in K$. The verifier sets $`f_0=\mathrm{cl}_{i-1}-\tau_i(f_1+f_2)`$ and $`\mathrm{cl}_i=f_0+f_1\rho_i+f_2\rho_i^2`$.
4. **Evaluations.** The prover sends $`y_A=\hat{u}_A(\rho)`$ and $`y_B=\hat{u}_B(\rho)`$, and the verifier sets $`y_C=y_Ay_B-\mathrm{cl}_{\nu}`$. The challenge is $\beta_A,\beta_B,\beta_C\in K$. Summing over $`G\in\{A,B,C\}`$, the merged claim on the bits has weights $`\varphi=\sum_G\beta_G\,G^{\top}\mathrm{eq}(\rho,\cdot)\in K^W`$ and value $`y_0=\sum_G\beta_G(y_G-\hat{o}_G(\rho))`$. For $m\in I_0$, the weights on the conjugate $\mathrm{Fr}^m\xi$ are $`(\psi_0^{(m)})_{ij}=\sum_b\varphi_{ij,b}\,\mathrm{Fr}^m(\theta_b)`$.
5. **Descent, for $t=1,\ldots,T$.** Put $`d=d_{t-1}`$. The claim splits into the pieces $`\Phi_{t,l}(\xi)=\sum_{m\in I_t}\langle\mathrm{Fr}^{-ld}\psi_{t-1}^{(m+ld)},\mathrm{Fr}^m\xi\rangle`$, for $`0\le l<\kappa_t`$.
   - The prover sends $`y_{t,l}=\Phi_{t,l}(\xi)`$ for $l\ge 1$, and the verifier sets $`y_{t,0}=y_{t-1}-\sum_{l\ge 1}\mathrm{Fr}^{ld}(y_{t,l})`$.
   - The challenge is $`\beta_{t,0},\ldots,\beta_{t,\kappa_t-1}\in K`$. The new weights are $`\psi_t^{(m)}=\sum_l\beta_{t,l}\mathrm{Fr}^{-ld}\psi_{t-1}^{(m+ld)}`$ for $m\in I_t$, and the new value is $`y_t=\sum_l\beta_{t,l}y_{t,l}`$.
   - The last of these rounds, $t=T$, also carries the pole check. The prover's message includes $`y_u=\sum_{i,j}u_i\xi_{ij}`$, and the challenge includes $\gamma\in K$. The final claim has weights $`\psi_{ij}=(\psi_T^{(0)})_{ij}+\gamma u_i`$ and value $y=y_T+\gamma y_u$.
6. **Linear test.** The prover sends $`z'\in F[X]_{<2k-1}`$. The challenge is $q$ independent positions in $[n]$, and the verifier reads $v$ only there. It accepts if the positions are distinct, $\sum_jz'(\zeta_j)=y$, and every position lies in $\mathrm{Pass}$.

### Completeness and soundness

The verifier's running values $`\mathrm{cl}_i`$ and $y_t$ are claims about two quantities,

```math
\Sigma_i=\sum_b\mathrm{eq}(\tau_{>i},b)\,P(\rho_1,\ldots,\rho_i,b)\qquad\text{and}\qquad\Phi_t(\xi)=\sum_{m\in I_t}\langle\psi_t^{(m)},\mathrm{Fr}^m\xi\rangle.
```

Parts (a) to (d) of the next lemma link each claim to the one after it. Part (e) is for speed. It lets the verifier compute the final weights straight from $\varphi$, without forming $\kappa$ arrays.

**Lemma 3 (identities).** For every $w$, with its array $\xi$:

- (a) $`\Sigma_{i-1}=(1-\tau_i)P_i(0)+\tau_iP_i(1)`$, $\Sigma_i=P_i(\rho_i)$ and $`\Sigma_{\nu}=P(\rho)`$.
- (b) $`\Phi_0(\xi)=\sum_G\beta_G(\hat{u}_G(\rho)-\hat{o}_G(\rho))`$.
- (c) $`\Phi_{t-1}=\sum_l\mathrm{Fr}^{ld}\circ\Phi_{t,l}`$, where $`d=d_{t-1}`$, and $`\Phi_t=\sum_l\beta_{t,l}\Phi_{t,l}`$.
- (d) $\Phi_T(\xi)=\langle\psi_T^{(0)},\xi\rangle$.
- (e) $`(\psi_T^{(0)})_{ij}=\sum_b\theta_b\,\Theta(\varphi_{ij,b})`$, for a single $`\mathbb{F}_2`$-linear map $\Theta:K\to K$ that depends only on the $`\beta_{t,l}`$.

*Proof.* (a) Split the first factor off $\mathrm{eq}$. (b) Both sides equal $`\sum\varphi_{ij,b}w_{ij,b}`$, the left by the trace formula and the right by the definition of $\varphi$. (c) Every element of $`I_{t-1}`$ is uniquely $m+ld$ with $m\in I_t$ and $`0\le l<\kappa_t`$, and $\mathrm{Fr}^{ld}\langle\mathrm{Fr}^{-ld}\psi,\mathrm{Fr}^m\xi\rangle=\langle\psi,\mathrm{Fr}^{m+ld}\xi\rangle$. This gives the first identity, and the second is linearity in $\psi$. (d) We have $`I_T=\{0\}`$.

(e) By induction, $`\psi_t^{(m)}=\sum_{0\le m'<d_t}\Delta_{t,m'}\mathrm{Fr}^{-m'}\psi_0^{(m+m')}`$, where $`\Delta_{0,0}=1`$ and $`\Delta_{t,m'+ld}=\beta_{t,l}\mathrm{Fr}^{-ld}(\Delta_{t-1,m'})`$. Also $`\mathrm{Fr}^{-m}(\psi_0^{(m)})_{ij}=\sum_b\theta_b\mathrm{Fr}^{-m}(\varphi_{ij,b})`$. So we can take $`\Theta=\sum_m\Delta_{T,m}\mathrm{Fr}^{-m}`$. ∎

Completeness follows. For a witness, $P$ vanishes on the cube, so $`\Sigma_0=\mathrm{cl}_0`$. A quadratic $f$ with coefficients $f_0,f_1,f_2$ has $(1-\tau_i)f(0)+\tau_if(1)=f_0+\tau_i(f_1+f_2)$, so the verifier recovers the true $f_0$ in each round, and $`\Sigma_i=\mathrm{cl}_i`$ throughout. Lemma 3 then gives $`y_C=\hat{u}_C(\rho)`$, $\Phi_t(\xi)=y_t$ and $\langle\psi,\xi\rangle=y$. The honest $z$ and $z'$ pass at every position, and $\sum_jz'(\zeta_j)=\langle\psi,\xi\rangle$. So the verifier rejects an honest prover only if two positions coincide.

For Fiat–Shamir we want soundness one round at a time: a prover without a witness can succeed only if some single challenge falls in a small set.

**Definition 1 (round-by-round knowledge, bad-challenge form).** A public-coin oracle proof has rounds $i=1,\ldots,R$, each consisting of a prover message $m_i$ and then a uniform challenge $\chi_i$. It has errors $\varepsilon_1,\ldots,\varepsilon_R$ with extractor $\mathcal{E}(\mathsf{st},m_1,\chi_1,m_2)$ if every prefix $(\mathsf{st},m_1,\chi_1,\ldots,m_i)$ defines a set $`\mathcal{B}_i`$ of challenges such that:

- (a) $`\Pr[\chi_i\in\mathcal{B}_i]\le\varepsilon_i`$.
- (b) On every accepted transcript with $`\chi_i\notin\mathcal{B}_i`$ for all $i$, the output of $\mathcal{E}$ is a witness for $\mathsf{st}$.

The extractor sees only the word, the first challenge and the response. These leave at most one candidate witness, so the algebraic rounds pay no union bound over a list of candidates.

**Theorem 2 (round errors).** With the parameters as above ($D\ge 2$, $D\mid k$, $e\le k-1$, $q\le k-1$, $k\le n=2^h\le|F|$ and $W=rkL$), the protocol satisfies Definition 1 with the extractor that outputs the bits $`w^{*}`$ of $`\xi^{*}`$. The errors are:

| Round | Error |
| --- | --- |
| Word | $\varepsilon_1$ of Theorem 1 |
| Response | $\nu/\vert K\vert$ |
| Each zerocheck round | $2/\vert K\vert$ |
| Evaluations, and each descent round | $1/\vert K\vert$ |
| Linear test | $`\varepsilon_R=\prod_{i=0}^{q-1}\frac{a-i}{n}\le\binom{a}{q}/\binom{n}{q}`$ |

*Proof.* Let $`\mathcal{B}_1`$ be the set of bad challenges, which Theorem 1 bounds. If $|\mathrm{Pass}|\le a$, let $`\mathcal{B}_R`$ be the set of tuples of distinct positions inside $\mathrm{Pass}$, and otherwise let it be empty. Its probability is at most $\varepsilon_R$.

The sets $`\mathcal{B}_2,\ldots,\mathcal{B}_{R-1}`$ depend on the outcome of $(v,c,z)$, which is fixed before $\chi_2$ is drawn. They are empty if the outcome is far, or if it is regular and $`w^{*}`$ is a witness. Two cases remain.

*A pole at $j$.* Let $`\mathcal{B}_2`$ be the challenges with $\sum_iu_i\pi_i=0$, which have probability $1/|K|$ because $\pi\ne 0$. If $`\chi_2\notin\mathcal{B}_2`$, let $`\mathcal{B}_{R-1}`$ be the challenges with $`\sum_i\psi_{ij}\pi_i=0`$. For each choice of the $`\beta_{T,l}`$, exactly one $\gamma$ satisfies this, so the probability is again $1/|K|$. The sets of the other algebraic rounds are empty.

*Regular, but $`w^{*}`$ is not a witness.* Evaluate every quantity at $`w^{*}`$. Each algebraic round leaves a claim. It is $`\Sigma_0=\mathrm{cl}_0`$ after round 2, and $`\Sigma_i=\mathrm{cl}_i`$ after zerocheck round $i$. It is $`\Phi_0(\xi^{*})=y_0`$ after the evaluations, $`\Phi_t(\xi^{*})=y_t`$ after descent round $`t<T`$, and $`\langle\psi,\xi^{*}\rangle=y`$ after descent round $T$. In round 2, and in any later algebraic round that starts from a false claim, let $`\mathcal{B}_i`$ be the challenges that make the new claim true. Otherwise let it be empty. These sets are small:

- In round 2, $\Sigma_0$ is a multilinear polynomial in $\tau$ whose value at a point $b$ of the cube is $P(b)$, so it is nonzero. By the Schwartz–Zippel lemma it vanishes with probability at most $\nu/|K|$.
- In a zerocheck round, if $`\Sigma_{i-1}\ne\mathrm{cl}_{i-1}`$, then the verifier's quadratic differs from $P_i$, by Lemma 3(a). The two agree on at most two points.
- In the evaluation round, if $`P(\rho)\ne\mathrm{cl}_{\nu}`$, then $`y_G\ne\hat{u}_G(\rho)`$ for some $G$. By Lemma 3(b), the new claim says that a nonzero linear form in the $\beta_G$ vanishes.
- In a descent round, if $`\Phi_{t-1}(\xi^{*})\ne y_{t-1}`$, then $`\Phi_{t,l}(\xi^{*})\ne y_{t,l}`$ for some $l\ge 0$, by Lemma 3(c) and the definition of $`y_{t,0}`$. The new claim says that a nonzero linear form in that round's challenge vanishes.

This proves (a). For (b), take an accepted transcript that avoids every $`\mathcal{B}_i`$. Its positions are distinct and lie in $\mathrm{Pass}$, so $|\mathrm{Pass}|>a$ and Lemma 2 applies. A pole would give $`\sum_i\psi_{ij}\pi_i=0`$, and hence $`\chi_2\in\mathcal{B}_2`$ or $`\chi_{R-1}\in\mathcal{B}_{R-1}`$. So the outcome is regular, and $`\langle\psi,\xi^{*}\rangle=\sum_jz'(\zeta_j)=y`$, which makes the last claim true. If $`w^{*}`$ were not a witness, the first round to leave a true claim would have $`\chi_i\in\mathcal{B}_i`$. ∎

**Remark 2 (slack in the last round).** In our example a column is worth $\log_2(n/a)=14.6$ bits, against the ideal $\log_2(n/k)=16.1$. Most of that loss belongs to the protocol, whose linear test has degree about $2k$. A prover who honestly encodes a non-witness can add to $z'$ a polynomial $Z\cdot f$, where $Z$ is the vanishing polynomial of $2k-1-D$ evaluation points and $`\deg f<D`$. When the map $f\mapsto\sum_jZ(\zeta_j)f(\zeta_j)$ is onto $K$, some $f$ makes $\sum_jz'(\zeta_j)=y$, and the prover still passes at those points. Then no analysis of this protocol can bring $a$ below $2k-1-D$. Reaching that value would gain 3.3 bits over all seven columns of our example, and [we compute](../../code/short-proofs/ligero-polynomial-challenges/sizes.out) 1.7 to 12 bits across our P1 parameter sets.

## The non-interactive argument

We now replace the oracle by a Merkle tree and derive the challenges from a chain of hashes, in the usual way. Two details matter when every byte counts. Any round may use grinding. And the proof leaves out whatever the verifier's checks would determine: the verifier solves for the missing values, and one comparison of digests tells it whether the prover hashed the same ones.

### Hashing and grinding

Let $`H:\{0,1\}^{*}\to\{0,1\}^{\sigma}`$ be a random oracle. Its inputs are injectively encoded tuples of five types. Some of their fields are meant to hold other answers of $H$, and we call these $\sigma$-bit fields *pointers*.

- The tree has leaves $`(\mathsf{leaf},v_{\alpha})`$ with $`v_{\alpha}\in F^r`$, and nodes $(\mathsf{node},d,\mathrm{left},\mathrm{right})$ with a height $1\le d\le h$ and two pointers. It is a complete binary tree, with root $\mathrm{rt}$.
- The chain starts with $(\mathsf{init},\mathsf{id},\mathsf{st})$, where $\mathsf{id}$ names the parameters and the index. The answer is the chaining value $`\mathrm{cv}_0`$.
- Round $i$ extends it with $`(\mathsf{chain},i,\mathrm{cv}_{i-1},m_i,\mathrm{nonce}_i)`$, whose answer is $`\mathrm{cv}_i`$. Here $`\mathrm{cv}_{i-1}`$ is a pointer, and so is the first message, $m_1=\mathrm{rt}$.
- The challenge $\chi_i$ is read from the answers to $`(\mathsf{exp},\mathrm{cv}_i,j)`$ for $j=0,1,\ldots$, where $`\mathrm{cv}_i`$ is a pointer. The size of every challenge space is a power of two, so uniform bits give a uniform challenge.

Round $i$ has $\lambda_i\ge 0$ bits of grinding, where $\lambda_i$ need not be an integer. The round *passes* if $`\mathrm{cv}_i`$, read as an integer, is below $\lfloor 2^{\sigma-\lambda_i}\rfloor$. A single query thus decides both whether the round passes and what its challenge is, and a cheater must be lucky in both at once.

The prover tries nonces until the round passes and, in round $R$, the positions are distinct. A nonce has $\lceil\lambda_i\rceil+6$ bits, or none if $\lambda_i=0$ and $`i<R`$. In our parameter sets, which all have $q^2\le n/25$, a round runs out of nonces with probability below $2^{-90}$: positions repeat with probability below $q^2/2n\le 1/50$, so the chance is at most $e^{-64\cdot 49/50}$.

### The proof and its verifier

The columns that the verifier reads already say what each $z^{(l)}$ must be at $q$ points. They fix its remainder modulo $`Z=\prod_{\alpha}(X-x_{\alpha})`$, taken over the $q$ positions, so the prover need only send the quotient. The same holds for $z'$, where the check $\sum_jz'(\zeta_j)=y$ also fixes one of the values $z'(\zeta_j)$. To use this, the verifier must know the positions before it can follow the chain that produces them. So the proof includes the end of the chain, much as a Schnorr signature can include its challenge.

The proof consists of:

- the last chaining value $`\mathrm{cv}_R`$, and the nonces;
- the $q$ columns, and the sibling digests that their paths together do not determine;
- the quotient of each $z^{(l)}$ by $Z$, as $N-q$ elements of $F$;
- the elements of $K$ sent in rounds 3 to $R-1$;
- the values $z'(\zeta_2),\ldots,z'(\zeta_J)$, and the quotient of $z'$ by $MZ$, as $k-1-q$ elements of $F$.

The verifier $V$ works as follows.

1. It expands $`\mathrm{cv}_R`$ to positions. It rejects if two coincide, or if a part of the proof does not have its stated length.
2. It hashes the columns up to $\mathrm{rt}$, and derives $c$.
3. It rebuilds each $z^{(l)}$ from its quotient and the $q$ values $`\sum_ic_i^{(l)}(x_{\alpha})v_{\alpha,i}`$.
4. It follows the chain through the algebraic rounds, to the final claim $(\psi,y)$.
5. It rebuilds $z'$ from its quotient, the $q$ values $`\sum_i\tilde{\psi}_i(x_{\alpha})v_{\alpha,i}`$, the values sent, and $`z'(\zeta_1)=y-\sum_{j\ge 2}z'(\zeta_j)`$. These values determine the remainder modulo $MZ$, because $D\ge 2$ makes $M_1,\ldots,M_J$ and the linear factors of $Z$ pairwise coprime.
6. It hashes $z'$ into the chain. It accepts if the answer is $`\mathrm{cv}_R`$ and every round passes.

The lengths of the quotients bound the degrees of the rebuilt polynomials, below $N$ and below $2k-1$, and by construction these satisfy every other check of the oracle proof's last round. For an honest proof, they are the prover's polynomials. The lengths matter: a prover allowed a longer $z'$ could add a multiple of the domain's vanishing polynomial to it, and so prove any statement.

### Knowledge soundness

The extractor will read the word off the prover's hash queries, with no rewinding. The prover may choose its statement after querying $H$.

**Definition 2 (adaptive straight-line knowledge).** Sample $H$ at random. The adversary $\mathcal{A}^H$ outputs a statement and a proof $(\mathsf{st},\Pi)$, and then $V^H(\mathsf{st},\Pi)$ runs. The extractor receives $(\mathsf{st},\Pi)$ and the list of the queries of both, with their answers. The *knowledge error* is the probability that $V$ accepts and the extractor's output is not a witness for $\mathsf{st}$.

**Theorem 3 (knowledge error).** Take parameters as in Theorem 2, with its round errors $\varepsilon_i$. If the adversary and the verifier together make at most $t$ classical queries, the knowledge error is at most

```math
t\cdot\max_i2^{-\lambda_i}\varepsilon_i+1.5\,t^2/2^{\sigma}.
```

When $k=O(re)$, the extractor runs in time $\tilde{O}(t)$ plus $O(\eta ren+r(k+s)^3)$ operations in $F$.

*Proof.* The plan is to show that, barring an accident, a chain query fixes the whole transcript before it. Each query is then just one try at a set $`\mathcal{B}_i`$.

Consider the distinct queries of $\mathcal{A}$ and then of $V$, in order. The accident is a *clash*: the answer to a fresh query, of a type other than $\mathsf{exp}$, equals the answer or a pointer of an earlier query. The $i$-th query has at most $3(i-1)$ such targets, so a clash occurs with probability at most $`1.5\,t^2/2^{\sigma}`$.

*Sampling.* Sample $H$ lazily. On a fresh chain query, draw its answer $\mathrm{cv}$ together with an independent uniform string $\chi$. If $\mathrm{cv}$ is not a clash, define the values $H(\mathsf{exp},\mathrm{cv},\cdot)$ to be the blocks of $\chi$. None of them was defined before, since that would take an earlier query with $\mathrm{cv}$ as its pointer or its answer. So $H$ is still a random oracle, and $(\mathrm{cv},\chi)$ is uniform given the past.

*Reading a word.* Suppose that no clash has occurred. Let $\mathcal{D}$ be the list of queries so far, other than those of type $\mathsf{exp}$. Their answers are distinct. Define the word $v(\mathrm{rt},\mathcal{D})$ by walking down from the digest $\mathrm{rt}$ at height $h$. Replace a digest at height $d\ge 1$ by the two pointers of the query $(\mathsf{node},d,\cdot,\cdot)$ that has it as its answer, and a digest at height 0 by the content of the leaf query that does. Where the walk fails, the column is zero.

*Lucky queries.* Take a fresh query $(\mathsf{chain},i,\mathrm{cv},m,\cdot)$ in which $m$ has the format of round $i$. For $i=1$, call it *rooted* if $\mathrm{cv}$ answers an $\mathsf{init}$ query in $\mathcal{D}$. For $i>1$, call it rooted if $\mathrm{cv}$ answers a chain query of round $i-1$ in $\mathcal{D}$ that was rooted when asked. Let $`\mathcal{D}_1`$ be the list as it stood when the round-1 query of this chain was asked. A rooted query defines a prefix of a transcript: the statement, the word $`v(\mathrm{rt},\mathcal{D}_1)`$, the later messages along its chain, and the strings $\chi$ of its ancestors. It is *lucky* if its answer passes and its own $\chi$ lies in the set $`\mathcal{B}_i`$ of that prefix. The prefix is fixed before the answer and $\chi$ are drawn, so this has probability at most $2^{-\lambda_i}\varepsilon_i$. A union bound gives the first term.

*Extraction.* Suppose that $V$ accepts, with no clash and no lucky query. If the answer to a query of a type other than $\mathsf{exp}$ is a pointer of a different query, then the former was asked first, or it would have clashed. We use this twice.

- Along the verifier's chain, it shows that each chain query was rooted when first asked, and that its ancestors are the verifier's earlier chain queries. The challenges that $V$ reads are their strings $\chi$.
- Along the verifier's Merkle paths, it shows that each leaf or node query precedes its parent, and that the top node precedes the round-1 query. So they all lie in $`\mathcal{D}_1`$, and the columns in the proof are those of $`v(\mathrm{rt},\mathcal{D}_1)`$.

The verifier of the oracle proof therefore accepts the transcript with this word. Every round passed and none was lucky, so $`\chi_i\notin\mathcal{B}_i`$ for all $i$. The extractor computes $`v(\mathrm{rt},\mathcal{D}_1)`$, $c$ and $z$ from the list and runs $\mathcal{E}$, which returns a witness by Theorem 2. ∎

Our P1 parameter sets have $\sigma=256$ and $2^{-\lambda_i}\varepsilon_i\le 2^{-128.5}$ in every round. The spare half bit absorbs the second term, so that the bound is at most $t/2^{128}$ for $t\le 2^{125.6}$. It reaches $1/2$ at about $2^{126.6}$ queries. The model treats the hash of a long input, such as a column, as one query, and an iterated hash would add its own indifferentiability term.

The theorem needs a relation that makes no oracle queries, and this matters for a wrap. If the relation is the verifier of an inner proof under a concrete hash, the extractor returns an accepting inner proof. It does not go on to the inner witness, even when the two hashes differ. If the circuit computes the very hash that instantiates $H$, we have left the random-oracle model, as [Chapter 7](../../07-recursion.md) explains.

## Quantum queries

For an attacker who can query the hash in superposition, we turn to [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). They prove that their compiler, also made of Merkle trees and Fiat–Shamir, is secure against such attackers if the oracle proof has *relaxed round-by-round knowledge*.

That notion gives a *state*, 0 or 1, to each partial transcript and candidate witness. On the empty transcript the state says whether the candidate is a witness, and on a full one whether the verifier accepts. An extractor carries the candidate backward one round at a time. A round's error bounds the probability that, for some candidate, the state is 1 after the challenge but 0 before it, once the candidate has been carried back. Our sets $`\mathcal{B}_i`$ give such a state directly.

**Lemma 4 (relaxed round-by-round knowledge).** In the oracle proof of Theorem 2, append $\sigma$ uniform bits to each challenge, and let the verifier reject unless they pass that round's grinding test. The resulting protocol has relaxed round-by-round knowledge errors $2^{-\lambda_i}\varepsilon_i$, in the sense of Definitions 3.5 and 3.6 of Chiesa, Di, Hu and Zheng.

*Proof.* Let $`\mathcal{B}'_i`$ be the extended challenges that lie in $`\mathcal{B}_i`$ and also pass. Definition 1 holds for these sets, with errors $2^{-\lambda_i}\varepsilon_i$, because every round of an accepted transcript passes. Define the state of a transcript and a candidate $w$ by the number $i$ of challenges so far.

- For $i\le 1$, it is 1 if $w$ is a witness or $`\chi_j\in\mathcal{B}'_j`$ for some $j\le i$.
- For $`2\le i<R`$, it is 1 if $\mathcal{E}$ outputs a witness or $`\chi_j\in\mathcal{B}'_j`$ for some $j\le i$.
- For $i=R$, it is 1 if the verifier accepts.

Otherwise it is 0. Prover messages do not change the state. The extractor returns the output of $\mathcal{E}$ in round 2, and leaves $w$ unchanged in the other rounds. In each round $i$, a change from 0 to 1 then forces $`\chi_i\in\mathcal{B}'_i`$. For $i=R$ this is clause (b) of Definition 1. ∎

In their compiler, the challenge query of each round includes a salt, which the honest prover uses as its nonce. Inserting their Theorems 6.10 and 8.3 into Theorem 11.3 bounds the knowledge error against $t$ quantum queries, up to lower-order terms, by

```math
320\,t^2\max_i2^{-\lambda_i}\varepsilon_i+6080\,t^3/2^{\sigma}.
```

We take that composition as a hypothesis, as does Theorem 4 of [the deep pin](deep-pin.md#quantum-attackers), which adds up the terms for its own argument. For our P1 parameter sets the bound [reaches 1](../../code/short-proofs/ligero-polynomial-challenges/estimates.py) at about $2^{60}$ queries, where Grover search on a round of error $2^{-128}$ takes about $2^{64}$. The stronger [profile P2](../../conventions.md#security-bounds) has 384-bit digests and an error of at most $2^{-256}$ in each round. For our P2 sets, the two terms are of the same size, and their sum reaches 1 at $2^{123.5}$ queries.

Their compiler derives each whole challenge from one query with a long output, whose input holds all the earlier commitments and salts. So this bound is for their format of proof, and does not cover the chained format of Theorem 3, in which we count sizes.

[The deep pin's format](deep-pin.md#the-format), which is theirs without Merkle salts and without the parts that the verifier can recompute, serves this argument too. The proof sends the $q$ positions in place of $`\mathrm{cv}_R`$. The verifier rebuilds each message and its root in order, and checks that the last challenge is those positions. Such a proof is [between 17 bytes shorter and 32 bytes longer](../../code/short-proofs/ligero-polynomial-challenges/estimates.out) than our tables show. The proof of that page's Theorem 4 carries over, with Lemma 4 in place of its Lemma 6, and its bound reaches 1 at the same $2^{60}$ and $2^{123.5}$ queries. Drawing the long challenge in blocks of $\sigma$ bits [costs one more bit](deep-pin.md#using-a-single-hash), which brings them to $2^{59}$ and $2^{122.5}$.

## Parameters and costs

### Size

With $\mathrm{sib}$ sibling digests, the proof has

```math
\eta L(N-q)+L(2k-1-q-D)+qrL+\sigma(\mathrm{sib}+1)+\kappa\Big(2\nu+3+\sum_{t=1}^T(\kappa_t-1)\Big)
```

bits, plus the nonces. The five terms are the response, the linear test, the columns, the digests and the messages of rounds 3 to $R-1$.

A node of the tree is sent when it is off every path and its sibling is on one. So for independent positions, the expected value of $\mathrm{sib}$ is $`\sum_{d=1}^h2^d\big((1-2^{-d})^q-(1-2^{1-d})^q\big)`$. If the paths have $n_d$ nodes at depth $d$, then $`\mathrm{sib}=\sum_d(2n_{d-1}-n_d)`$, which is largest when $n_d=\min(q,2^d)$. In our parameter sets the longest proof is within 3% of the expected size.

### Choosing parameters

A longer codeword makes each column worth more, and grinding leaves fewer bits for the columns to supply. Both are paid for from the prover's budget, which we count in compressions of the hash and split evenly.

- **Half pays for the tree.** Each position costs $\lceil(rL+72)/512\rceil$ compressions for its leaf and one for a node, or two in P2. Encoding its column takes $r(\lceil\log_2k\rceil/2+1)$ butterflies of an additive FFT, and we price a butterfly at $1/32$ of a compression.
- **Half pays for grinding.** An attempt costs one compression, since the nonce comes last and a sequential hash can reuse its state. We reserve 4.61 times the expected number of attempts, so that the last round's search ends within its share 99% of the time.

P1 uses BLAKE3 or SHA-256. One compression for a node assumes that its tag and height sit in the hash's initial state, as BLAKE3 allows. But BLAKE3 hashes an input of more than 1,024 bytes as a tree, so a nonce that follows $z'$ costs up to four compressions in our sets. To keep that at one, a long message must enter the chain by its digest, taken under a tag of its own. Its chain query then has two pointers, as in round 1, and neither the proof's size nor the bound of Theorem 3 changes.

P2 uses SHA-384 or BLAKE2b-384, because a hash with a 256-bit chaining value gains no collision resistance from a longer output. Their 128-byte block holds a whole node, so our counts overstate the cost of P2.

We take as many witness bits as constraints, so $r=\lceil 2^{\nu}/(kL)\rceil$ and $W\approx 2^{\nu}$. Then we [search a grid](../../code/shared/polynomial-test/cost_model.py) for the shortest proof whose round errors after grinding are at most $2^{-128.5}$ in P1, or $2^{-256.5}$ in P2. The first round has no grinding, and only the last may have a fractional number of bits. Here are the [results](../../code/short-proofs/ligero-polynomial-challenges/sizes.out) for P1 at budget $2^{32}$, with $\lambda_R$ rounded up and the running example in bold. The last three lines keep $\nu=20$ and change the budget or the profile.

| Profile, budget | $\nu$ | $h,L,\eta,D$ | $k,e,s,r$ | $q,\lambda_R$ | Polynomials, columns, paths, rest (bytes) | Expected size (bytes) | Codeword (GB) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| P1, $2^{32}$ | 17 | 27, 30, 3, 4 | 56, 16, 24, 79 | 5, 28.8 | 1125, 1481, 3830, 774 | 7,211 | 40 |
| P1, $2^{32}$ | **20** | **24, 24, 2, 5** | **245, 93, 179, 179** | **7, 26.2** | **3411, 3759, 4571, 870** | **12,612** | **9.0** |
| P1, $2^{32}$ | 21 | 24, 24, 2, 5 | 310, 114, 217, 282 | 7, 28.5 | 4317, 5922, 4571, 902 | 15,713 | 14 |
| P1, $2^{32}$ | 22 | 23, 23, 2, 5 | 555, 188, 340, 329 | 8, 28.5 | 7372, 7567, 4916, 1154 | 21,009 | 7.9 |
| P1, $2^{32}$ | 23 | 24, 24, 2, 5 | 790, 264, 476, 443 | 8, 24.6 | 10968, 10632, 5172, 966 | 27,738 | 22 |
| P1, $2^{32}$ | 24 | 23, 28, 1, 4 | 1120, 796, 1590, 535 | 9, 28.7 | 14462, 16852, 5478, 983 | 37,776 | 16 |
| P1, $2^{32}$ | 25 | 23, 23, 2, 5 | 1500, 456, 776, 973 | 9, 28.5 | 19771, 25176, 5478, 1248 | 51,675 | 23 |
| P1, $2^{32}$ | 26 | 23, 28, 1, 5 | 2690, 1491, 2980, 891 | 10, 28.8 | 33369, 31185, 6036, 1209 | 71,799 | 26 |
| P1, $2^{32}$ | 27 | 22, 22, 1, 5 | 3815, 2663, 5324, 1600 | 12, 28.5 | 38712, 52800, 6753, 1130 | 99,396 | 18 |
| P1, $2^{26}$ | 20 | 20, 20, 2, 6 | 366, 122, 212, 144 | 11, 17.1 | 4165, 3960, 5532, 869 | 14,527 | 0.4 |
| P1, $2^{38}$ | 20 | 28, 28, 2, 4 | 204, 87, 172, 184 | 5, 34.4 | 3388, 3220, 3990, 860 | 11,458 | 173 |
| P2, $2^{32}$ | 20 | 26, 27, 2, 9 | 306, 114, 218, 127 | 14, 28.1 | 4718, 6001, 14350, 1733 | 26,803 | 29 |

The first line is a little longer than Tachyon's wallet proof and well under its proof of a merged block, but its $2^{17}$ bits hold only about 12 BLAKE3 compressions. More than half of it is Merkle paths, which grow slowly. The polynomials grow with $k$ and the columns with $r$, so together they grow roughly as $\sqrt{W}$ and soon take over. More work buys little: at $\nu=20$, each factor of 64 in the budget saves 1 to 2 kB.

### A prototype

[One program](../../code/short-proofs/deep-pin/prover) implements this argument and [the deep pin](deep-pin.md), a shorter variant of it. It follows the oracle proof and the format of Theorem 3, and every message enters the chain by its digest. The oracle is BLAKE3 with one key for each type, round and height, and a challenge is read from its extendable output, at 64 bytes per call ([keyed modes](../../conventions.md#hashes)). The statement is knowledge of a BLAKE2s preimage that nearly fills the witness, at 15,392 bits for each block of 64 bytes.

The table has the P1 sets at budget $2^{32}$ up to $\nu=25$, [measured](../../code/short-proofs/deep-pin/prover/time.out) on one core of a Xeon Platinum 8488C. The program needs $\kappa\le 128$, which leaves out $\nu=26$ in the table of sizes and all of P2. Every proof has exactly the length of the formula, so the mean sizes are the computed ones. Proving times count the last grinding at its mean.

| $\nu$ | Preimage (kB) | Mean proof (kB) | Proving: tree, last grinding, rest (s) | Proving (s) | Verifying (ms) |
| --- | --- | --- | --- | --- | --- |
| 17 | 0.5 | 7.2 | 17.6, 4.1, 0.0 | 22 | 2 |
| 20 | 4.4 | 12.6 | 3.1, 0.7, 0.1 | 3.9 | 14 |
| 21 | 8.7 | 15.7 | 5.3, 3.2, 0.1 | 8.6 | 27 |
| 22 | 17.4 | 21.0 | 3.6, 3.3, 0.3 | 7.2 | 53 |
| 23 | 34.9 | 27.7 | 9.3, 0.2, 0.5 | 10 | 107 |
| 24 | 69.8 | 37.8 | 7.1, 3.7, 1.3 | 12 | 211 |
| 25 | 139.5 | 51.7 | 11.6, 3.5, 2.7 | 18 | 431 |

**The prover.** A call of vectorized BLAKE3 takes 9 ns, and a butterfly 0.11 to 0.24 ns. So the tree takes 54 to 91% of the time that the cost model charges for it. At these prices, the tree and the mean grinding take under half a second at budget $2^{26}$, and up to 25 minutes at $2^{38}$. The budget leaves out the last part of the prover's time, the work that is linear in $W$ and the products of polynomials.

The rounds are sequential, but building the tree and grinding both parallelize. The prover never stores the codeword. It streams it, keeps the upper levels of the tree, and recomputes $q$ subtrees at the end. It runs the first four rounds of the zerocheck on bits, so that its three tables over $K$ take $3W$ bytes, and it needs 169 MB in all at $\nu=25$.

**The verifier** takes 13 to 15 ns per witness bit. Most of that goes to computing the weights $\varphi$ and applying the linear map of Lemma 3(e), which it does by table lookup. It gets the weights by running the hash circuit backward, one block at a time. For a wrap of $2^{25}$ to $2^{26.5}$ bits with an index of that kind, this is 0.4 to 1.2 s.

An index with no such structure must be read entry by entry, into a table of 16 bytes per witness bit. The work is then linear in the number of nonzero entries. With one witness bit for each AND gate, every XOR is folded into the matrices, and their density depends on which bits we take. A constraint of one BLAKE3 call [has](../../code/short-proofs/ligero-polynomial-challenges/estimates.out) about 4,000 entries on average if they are the outputs of the gates, and about 90 if they are the upper 31 bits of each sum. Both counts grow along a chain of calls.

Up to $\nu=22$, the proof is longer than its preimage. [The section on wraps](#what-a-wrap-can-gain) asks how large a statement must be before a proof saves anything.

### The verifier in a circuit

The long challenge costs nothing to send, but the verifier has to derive it. It has $\eta reL$ bits, which is $0.55W$ to $0.9W$ in the table. In our example that is 799,056 bits, or 3,122 compressions at 256 bits each. [We count](../../code/short-proofs/ligero-polynomial-challenges/estimates.py) about 210 more for the columns and their paths, and about 235 for the transcript.

This is cheap on a processor and ruinous in a circuit. A BLAKE3 compression has $7\cdot 8\cdot 6\cdot 31=10{,}416$ AND gates, so the verifier's hashing alone comes to about $35W$ gates. Unless the index is structured, building $\varphi$ adds at least one product in $K$ for each constraint, at about 2,000 gates each. The verifier is far larger than the circuit that it checks, so this argument does not recurse.

## What a wrap can gain

The argument is not zero-knowledge, so a wrap has to compete with simply sending the inner proof. The difficulty is that the inner verifier hashes every byte of that proof. With one witness bit for each AND gate, BLAKE3 costs 163 bits for each byte of its input block. So the $2^{20}$ bits of our example can hash 6.4 kB of an inner proof, and we would spend 12.6 kB to say that it verifies.

**Proposition 1 (wrapping).** Let the relation check an inner proof of $\mathsf{B}$ bytes with calls to a compression function. Suppose that the bytes of the proof can be assigned to calls, at most $\mathsf{b}$ bytes to each, and that each call has $\mathsf{g}$ witness bits of its own. Then $W\ge\mathsf{gB}/\mathsf{b}$. Hence a wrap shortens the proof only if its own length is below $\mathsf{b}W/\mathsf{g}$ bytes.

*Proof.* With $\mathsf{c}$ calls, $\mathsf{B}\le\mathsf{bc}$ and $W\ge\mathsf{gc}$. ∎

The assignment exists for an oracle proof compiled with Merkle trees. Each of its bytes belongs to a leaf, a sibling digest, a nonce, or a message that the transcript absorbs in a form at least as long. If a wrap leaves some bytes outside the circuit, it must send them as they are, and the bound applies to the rest.

For BLAKE3 we take $\mathsf{g}=10{,}416$, the bare count of AND gates. [Setty](https://eprint.iacr.org/2026/1656)'s R1CS circuit for it has 14,000 constraints. A call absorbs a block of $\mathsf{b}=64$ bytes. A tree that also puts data in the 32-byte key still averages at most about 64 bytes of proof per call, since each output but the root fills 32 bytes of a later call. On a binary Merkle path only 32 bytes of each call come from the proof, so $\mathsf{b}=32$ is closer for a proof that is mostly paths.

| P1, budget $2^{32}$ (kB) | $\nu=17$ | 20 | 21 | 22 | 23 | 24 |
| --- | --- | --- | --- | --- | --- | --- |
| The wrap | 7.2 | 12.6 | 15.7 | 21.0 | 27.7 | 37.8 |
| Longest inner proof, $\mathsf{b}=64$ | 0.8 | 6.4 | 12.9 | 25.8 | 51.5 | 103 |
| Longest inner proof, $\mathsf{b}=32$ | 0.4 | 3.2 | 6.4 | 12.9 | 25.8 | 51.5 |

[Interpolating](../../code/short-proofs/ligero-polynomial-challenges/estimates.py), the wrap breaks even at $\nu=21.5$ and 18 kB for $\mathsf{b}=64$, and at $\nu=23.2$ and 29 kB for $\mathsf{b}=32$. That is before any of the inner verifier's field arithmetic. Multi-round folding catches up at about $\nu=24$. So with one witness bit for each gate, the window in which this argument makes the best wrap runs at most from 18 to 38 kB.

### The size of a real wrap

Once its arithmetic is counted, a real inner verifier lands beyond that window. [We estimate](../../code/short-proofs/ligero-polynomial-challenges/estimates.py) this from two inner proofs, starting with their hashing alone.

- [Our BLAKE3 proof system](blake3-leaf-proof.md) checks a 77.6 kB proof in 1,350 calls, deferring its matrix evaluations to a separate claim of about 1 kB. That is $2^{23.7}$ gates, for a wrap of 35 kB.
- [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) measure a complete hash-based proof, ProveKit's lookup benchmark, at 207 kB, and retune it to 183 kB (their Table 4). As files these compress to 161 and 145 kB, but a verifier hashes the uncompressed proof. Hashing 207 kB takes at least 3,200 calls, which is $2^{25}$ gates and a wrap of 52 kB. It takes about 4,900 calls if half of the bytes are paths.

For the field arithmetic we allow about $10^4$ products in a field of 128 to 192 bits. A Karatsuba product takes [2,186 to 4,158 gates](../../code/short-proofs/ligero-polynomial-challenges/estimates.out) at these sizes, and we allow 2,000 to 4,400. They then add $2^{24.3}$ to $2^{25.4}$ gates, about as many as the hashing. Our estimate of the total thus runs from $2^{25}$ bits, with 1,350 calls, to $2^{26.5}$ bits, with 4,900. That is a wrap of 52 to 85 kB. If a call takes 14,000 bits in place of the bare 10,416, the upper end becomes $2^{26.7}$ bits and about 92 kB.

The BLAKE3 system's last wrap is 51.8 kB, and takes about 2.4 s to prove and 15 ms to verify in a prototype. Its relation has gates for field products, while the oracle proof of Theorem 2 handles only binary R1CS.

In P2 the comparison is closer. With BLAKE2b we have $\mathsf{g}=12\cdot 8\cdot 6\cdot 63=36{,}288$, and $\mathsf{b}=128$ or, on paths, 48. A wrap then breaks even at $\nu=24.3$ and 72 kB, or at $\nu=26.8$ and 152 kB. The BLAKE3 system has a P2 variant, which its theorems do not cover. There a wallet's proof is 288 kB and is checked in 3,048 calls, or $2^{26.7}$ gates. Its field has 320 bits, where a product by Karatsuba's method takes about 9,300 gates, so $10^4$ products bring the estimate to $2^{27.6}$ bits. That is a wrap of about 202 kB, against 216 kB for that variant's last wrap. But $2^{27.6}$ bits is past [the crossover](#baselines-and-related-work) at $\nu=27.1$, and we estimate 180 kB for multi-round folding at that size.

### Committing to fewer bits

The way around Proposition 1 is to make $\mathsf{g}/\mathsf{b}$ small. A proof for layered circuits can do this, because it commits to only some of the wires and checks the others by sumcheck. The last layer of [the tower of Keccak layers](../recursion/keccak-layer-tower.md) commits to 3,200 bits for each Keccak permutation, in a circuit of AND depth 8. A permutation absorbs 168 bytes, as in SHAKE128, so $\mathsf{g}/\mathsf{b}=19$, against 163 for BLAKE3 above.

That is where the P1 sets below $\nu=22$ belong in a wrap: they are the commitment under an oracle proof that commits to fewer bits than it has gates. The page on the tower has that oracle proof and its sizes.

## Baselines and related work

The sizes usually reported for multi-round folding are much larger than ours. For example, Table 5 of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) gives WHIR openings at the Johnson bound of 104 to 252 KiB, for $2^{18}$ to $2^{20}$ field elements at rates $1/16$ to $1/2$. But their provers are far cheaper, and their verifiers are polylogarithmic. Most of the difference in size comes from our low rate, our grinding and our small statements. To see what polynomial challenges themselves add, we give three alternatives the same budget, cost model and zerocheck.

- **Scalar challenges.** This is our protocol with $e=1$ and $s=0$, [retuned](../../code/short-proofs/ligero-polynomial-challenges/baselines.py).
- **Ligero at the Johnson bound.** This takes $a=\sqrt{nk}$ and sends a single polynomial, of $k$ elements of 128 bits. It charges nothing for the list of candidate codewords or for the size of the field, so it is optimistic.
- **Multi-round folding.** In place of sending the combined row, the prover commits to it and repeats the test on it, as in WHIR and in the Ligerito of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). [Our model](../../code/shared/polynomial-test/fold_model.py) has one to four trees, with $`F=\mathbb{F}_{2^{32}}`$ and $\kappa=160$ in P1 or 288 in P2. It counts the roots, the nonces and two out-of-domain samples for each tree.

The last two are size models, with no protocol specified. For the folding we take agreement $(1+\frac{1}{2m})\sqrt{nk}$ with an integer $m\ge 3$, and an error of $\frac{8}{3}n^2(m+\frac{1}{2})^3/((k-1)|K|)$ for each fold. This is Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and [Jo](https://eprint.iacr.org/2026/891) shows that interleaving many rows loses nothing. Parts 2 and 3 of the theorem in [our exposition of that bound](johnson-correlated-agreement.md) prove the two facts.

The table gives sizes in kB.

| Profile, budget | Proof | $\nu=17$ | 20 | 22 | 24 | 25 | 26 | 27 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| P1, $2^{32}$ | This argument | 7.2 | 12.6 | 21.0 | 37.8 | 51.7 | 71.8 | 99.4 |
| | Scalar challenges | 9.7 | 27.1 | 63.5 | – | 261 | – | – |
| | Ligero at the Johnson bound | 11.2 | 18.4 | 30.1 | – | 77.0 | – | – |
| | Multi-round folding | 12.6 | 20.5 | 28.9 | 37.6 | 44.1 | 48.9 | 55.2 |
| P1, $2^{26}$ | This argument | 7.9 | 14.5 | 24.1 | 45.3 | 64.9 | 101 | – |
| | Multi-round folding | – | 24.3 | 36.7 | 50.6 | 61.9 | 72.7 | – |
| P1, $2^{38}$ | This argument | 6.6 | 11.5 | 18.7 | 33.7 | 46.3 | 63.1 | – |
| | Multi-round folding | – | 18.6 | 25.4 | 31.9 | 35.2 | 40.4 | – |
| P2, $2^{32}$ | This argument | – | 26.8 | 39.7 | 66.1 | 88.2 | 119 | 163 |
| | Multi-round folding | – | 50.4 | 77.5 | 106 | 122 | 145 | 167 |

In P1 at budget $2^{32}$, polynomial challenges gain a factor of 1.3 to 1.5 on the best baseline at $\nu=17$, 20 and 22. But folding grows much more slowly than $\sqrt{W}$, and the two cross at $\nu=24.0$. The crossover barely depends on the budget: it is at 24.7 for $2^{26}$ and at 23.7 for $2^{38}$. In P2 it moves out to 27.1. Folding also needs no long challenge. At $\nu=25$, in P1 at budget $2^{32}$, [we estimate](../../code/short-proofs/ligero-polynomial-challenges/estimates.py) that its verifier makes about 1,200 compressions, where ours needs 80,000 to derive $c$.

[Frigo and shelat](https://eprint.iacr.org/2026/2481) give the same test in Polygero, with a proof by counting that concludes agreement with codewords, and [our page on the general test](reed-solomon-polynomial-multipliers.md#prior-work) compares the two. Our bound $\binom{a}{q}/\binom{n}{q}$ on the last round also appears in equation (16) of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573). A response that grows only additively under a structured challenge recalls the amortized zero-knowledge protocols of [Cramer and Damgård](https://doi.org/10.1007/978-3-642-03356-8_11) (2009). [Cascudo et al.](https://eprint.iacr.org/2016/137) analyze a proximity test with scalar challenges by a rank argument. Also with scalar challenges, two works go beyond the Johnson bound: [Chojecki](https://eprint.iacr.org/2026/1463), with error bounds whose numerators are exponential, and [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), in large characteristic. Proofs in Ligero's style for Boolean statements are developed by [Gvili, Scheffler and Varia](https://eprint.iacr.org/2021/121), [Cascudo and Giunta](https://eprint.iacr.org/2021/694), [Diamond and Posen](https://eprint.iacr.org/2023/1784), and [Frigo and shelat](https://eprint.iacr.org/2024/2010).

## Lean and code

[The Lean files](../../lean/short-proofs/ligero-polynomial-challenges) check three things.

- **Theorem 1, exactly as stated.** This is `LigeroProximity.bad_challenge_le` and `LigeroProximity.bad_challenge_poly`. Their proof works directly with the spaces $`\mathcal{L}_t`$, and avoids Lemma 1.
- **A close variant of the oracle proof.** The variant takes the opening of Lemma 2 on all of $E$, writes the descent with traces, at equal message size and error, gives the pole check rounds of its own, and draws the positions as a set of $q$. Lean proves it complete and round-by-round knowledge sound. With whole numbers of grinding bits, `StateRestoration.rot_r1cs_sr` gives the bound $t\max_i2^{-\lambda_i}\varepsilon_i$ against a prover who chooses its statement and, in each of $t$ moves, may resume any transcript that it has reached with a fresh challenge. `StateRestoration.rot_gkr_sr` does the same with a layered circuit in place of R1CS, for a variant of the layer in [the tower of Keccak layers](../recursion/keccak-layer-tower.md). If the verifier for R1CS drops the check on the sum $\sum_jz'(\zeta_j)$, or the check of $z'$ at the columns, a statement with no witness is accepted by a prover that only does the grinding (`BrokenVariants.rotM_broken`); at our example, $2^{38}$ moves succeed with probability at least $1/2$ (`BrokenVariants.rot_running_broken`).
- **The parameter sets.** Theorems such as `LigeroProximity.r_128_32_20`, for our example, check the side conditions and every round error after grinding, with exact binomials. They cover our tabled sets for this argument except $\nu=27$ in P2, whose first and last rounds [a script](../../code/short-proofs/ligero-polynomial-challenges/large_rows.py) checks. `StateRestoration.row_sr` carries any of them to the bound $t\cdot 2^{-128.5}$ in P1, or $t\cdot 2^{-256.5}$ in P2, with the last round's grinding rounded up to a whole number of bits. For the running example, `RunningExamples.rot_running` also builds the fields and the points $\zeta_j$, and proves soundness and completeness. It does so for any descent that is complete and sound round by round, with error at most $1/|K|$ in each round before grinding, which `StateRestoration.Desc.step` builds, and for any extractor that evaluates the rational opening, in lowest terms, at the $\zeta_j$ when there is one. It and the two theorems on dropped checks are in [the deep pin's folder](../../lean/short-proofs/deep-pin).

Lean's model stops at the oracle proof. The Merkle tree, the chain and the proof format of Theorem 3, the extractor's running time and quantum queries lie outside it.

[The code](../../code/short-proofs/ligero-polynomial-challenges) computes the sizes and includes two small tests.

- The first test implements the protocol and proof format in Python, without the byte encoding. It runs on a toy instance with $|F|=2^8$ and $|K|=2^{24}$. In these runs the verifier accepts honest proofs. It rejects proofs that contain a violated constraint, a modified entry or an overlong $z'$.
- The second test computes the exact probability of a bad challenge over $`\mathbb{F}_7`$. It does this for roughly 2,500 words, selected so that this probability comes out large. The maximum ratio to $\varepsilon_1$ is 0.99. This shows that on small parameters Theorem 1 can be all but tight.

The full prover and verifier are [tested](../../code/short-proofs/deep-pin/prover/test.out) on short codewords with light grinding. Honest proofs pass. All 5,092 altered proofs and all 65 proofs for false witnesses or statements are rejected, and so are proofs that skip the grinding of a round.
