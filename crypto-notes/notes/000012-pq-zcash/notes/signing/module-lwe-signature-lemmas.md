# Binding keys and a quantum search bound for the Module-LWE signature

This page continues [our Module-LWE signature with shifted keys](../keys/rerandomized-lattice-signature.md), and proves three general facts on which its unforgeability rests. They can be read without knowing the scheme, and all three hold against quantum attackers.

The signature does the job of [a rerandomizable curve signature in Tachyon](../../03-keys.md), Zcash's proposed next protocol. A device that holds only a seed signs, and the host, the untrusted computer that drives it, shifts the key afresh for each spend. [Our key shift for ML-DSA](../keys/stock-verifier-key-shift.md) does this under the three lattice assumptions behind ML-DSA: Module-LWE, Module-SIS and SelfTargetMSIS. The Module-LWE signature takes larger parameters so that the last two reduce to the first. It is the trade that [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) make in Dilithium-QROM.

The interesting step concerns SelfTargetMSIS, the *self-target problem*. It arises once Module-LWE has let us replace the real key by a uniform one, $(\mathbf{A},\mathbf{a})$, with no secret behind it. The problem is to forge under that key without having seen a signature. The forger picks a Fiat–Shamir commitment $\mathbf{w}$ and hashes it, with a message, to a challenge $c$. It must then answer with a short vector $\mathbf{r}$ such that

```math
[\mathbf{I}\mid\mathbf{A}]\,\mathbf{r}+\mathbf{a}\,c=\mathbf{w}.
```

Suppose that for each commitment, at most one challenge had an answer at all. We call such a key *binding*. Skill with lattices would then be of little use. Even with unlimited computation, the forger would have to keep hashing until some commitment happened to draw its one answerable challenge.

The reduction hands the forger such a key by planting a Module-LWE instance in $\mathbf{A}$. A forger that succeeds more often on a uniform key than blind search allows has therefore told the instance from random. The first two facts make this precise, and the third lets the same Module-LWE problem cover Module-SIS as well.

- **Binding (Theorem 3).** If some nontrivial combination of the rows of $[\mathbf{I}\mid\mathbf{A}]$ is short enough compared with the modulus, nearly every $\mathbf{a}$ makes the key binding. The proof is a volume argument, so it works even for the fully split moduli that make multiplication fast.
- **Search (Theorem 8).** If at each input at most a fraction $\nu$ of the possible hash values win, then $Q$ quantum queries to a random function find a winning input with probability at most $`(1+\sqrt{2}\,Q)^2\,\nu`$.
- **Monotonicity (Lemma 1).** Module-LWE gets no easier with fewer samples or a higher rank.

## 1. Notation and monotonicity

Let $n$ be a power of two, $q\ge 3$ an integer, $R=\mathbb{Z}[X]/(X^n+1)$ and $R_q=R/qR$. To speak of volumes we also allow real coefficients, in $`R_{\mathbb{R}}=\mathbb{R}[X]/(X^n+1)`$. We identify elements of $R$ and $`R_{\mathbb{R}}`$ with their coefficient vectors in $\mathbb{Z}^n$ and $\mathbb{R}^n$, and write $\mathrm{vol}$ for Lebesgue measure. The norms $\Vert\cdot\Vert_1$, $\Vert\cdot\Vert_2$ and $`\Vert\cdot\Vert_{\infty}`$ are those of the coefficient vector, and for a vector over $R$, of all its coefficients together. Vectors are columns.

We use two properties of this ring. Multiplication by $X$ is a signed permutation of the coefficients, so $\Vert ab\Vert_2\le\Vert a\Vert_1\Vert b\Vert_2$. And since $n$ is a power of two, $X^n+1$ is irreducible over $\mathbb{Q}$. Hence $R$ has no zero divisors, and every nonzero element of $R$ is invertible in $`R_{\mathbb{R}}`$, whatever happens to it modulo $q$.

Challenges come from $`B_{\tau}\subset R`$, the set of elements with exactly $\tau$ coefficients $\pm 1$ and all others zero, where $1\le\tau\le n$. Secrets and errors come from $`S_{\eta}\subset R`$, the set of elements with coefficients in $[-\eta,\eta]$, for an integer $\eta\ge 1$.

Module-LWE is due to [Brakerski, Gentry and Vaikuntanathan](https://eprint.iacr.org/2011/277) and to [Langlois and Stehlé](https://eprint.iacr.org/2012/090). We use it with uniform secrets and errors, as in Definition 1 of [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968). The problem $\mathrm{MLWE}(a,b,\eta)$, with $a$ samples and rank $b$, is to tell $(\mathbf{C},\mathbf{Cs}+\mathbf{e})$ from a uniform $(\mathbf{C},\mathbf{z})\in R_q^{a\times b}\times R_q^a$. Here $\mathbf{C}$ is uniform, and $(\mathbf{s},\mathbf{e})$ is uniform on $`S_{\eta}^b\times S_{\eta}^a`$ and independent of $\mathbf{C}$. A distinguisher's advantage is the absolute difference between its probabilities of output $1$ in the two cases. It may be quantum, and may query random oracles that are independent of its input.

Whoever holds an instance can throw samples away, and can lengthen the secret with entries of their own. That gives the first fact, which is well known.

**Lemma 1 (monotonicity).** Let $1\le a'\le a$ and $b'\ge b\ge 1$. A distinguisher for $\mathrm{MLWE}(a',b',\eta)$ yields one for $\mathrm{MLWE}(a,b,\eta)$ with the same advantage. The new distinguisher runs the given one once, after drawing $a'(b'-b)$ elements of $R_q$ and $b'-b$ elements of $`S_{\eta}`$ and computing one matrix-vector product and one sum.

*Proof.* Given $(\mathbf{C},\mathbf{z})$, let $`(\mathbf{C}_1,\mathbf{z}_1)`$ consist of its first $a'$ rows. Draw uniform $`\mathbf{C}_2\in R_q^{a'\times(b'-b)}`$ and $`\mathbf{s}_2\in S_{\eta}^{b'-b}`$, and run the distinguisher on $`([\mathbf{C}_1\mid\mathbf{C}_2],\ \mathbf{z}_1+\mathbf{C}_2\mathbf{s}_2)`$. The matrix is uniform.

If $\mathbf{z}=\mathbf{Cs}+\mathbf{e}$, the vector is $`[\mathbf{C}_1\mid\mathbf{C}_2](\mathbf{s},\mathbf{s}_2)+\mathbf{e}_1`$, where $`\mathbf{e}_1`$ holds the first $a'$ entries of $\mathbf{e}$. The pair $`((\mathbf{s},\mathbf{s}_2),\mathbf{e}_1)`$ is uniform on $`S_{\eta}^{b'}\times S_{\eta}^{a'}`$ and independent of the matrix, as it should be. If $\mathbf{z}$ is uniform, then $`\mathbf{z}_1`$ is uniform and independent of $`(\mathbf{C}_1,\mathbf{C}_2,\mathbf{s}_2)`$, so the vector is uniform and independent of the matrix. ∎

## 2. Binding keys

Below, $\mathrm{Ch}(\mathbf{w})$ is the set of challenges that have an answer at the commitment $\mathbf{w}$.

**Definition 2 (binding key).** Let $k,l\ge 1$ and $`\gamma_1,\ldots,\gamma_{k+l}\ge 1`$ be integers. A *key* consists of $\mathbf{A}\in R_q^{k\times l}$ and $\mathbf{a}\in R_q^k$. For $\mathbf{w}\in R_q^k$ let $\mathrm{Ch}(\mathbf{w})$ be the set of all $`c\in B_{\tau}`$ for which some $\mathbf{r}\in R^{k+l}$ satisfies

```math
[\mathbf{I}_k\mid\mathbf{A}]\,\mathbf{r}+\mathbf{a}\,c=\mathbf{w}\ \text{ in }R_q^k,\qquad\Vert r_j\Vert_{\infty}\le\gamma_j\ \text{ for all }j.
```

The key is *binding* if $|\mathrm{Ch}(\mathbf{w})|\le 1$ for all $\mathbf{w}$.

To see why a key might be binding, take $n=1$, so that $R=\mathbb{Z}$, and let $q$ be a large prime. If two challenges have answers at the same commitment, we can subtract their equations. This leaves $`\mathbf{a}\,\bar{c}=[\mathbf{I}_k\mid\mathbf{A}]\,\mathbf{x}`$, where $\bar{c}\ne 0$ is the difference of the challenges and $\mathbf{x}$ is short.

Now suppose that some combination $`\mathbf{v}^{\top}[\mathbf{I}_k\mid\mathbf{A}]`$ of the rows is, modulo $q$, a short nonzero vector $\mathbf{u}^{\top}$. The same combination of our $k$ equations is

```math
(\mathbf{v}^{\top}\mathbf{a})\,\bar{c}\equiv\mathbf{u}^{\top}\mathbf{x}\pmod q.
```

The right side is a small integer, whichever short $\mathbf{x}$ the forger picks. The left side is uniform modulo $q$ when $\mathbf{a}$ is, so it is rarely small. One test has ruled out every $\mathbf{x}$ at once, and only the differences $\bar{c}$ need a union bound.

In general, "small" is measured by a number $\ell$. It is essentially the length of $\mathbf{u}$, with each entry weighted by the bound on the matching entry of the answer.

**Theorem 3 (binding).** Let $\mathbf{A}\in R_q^{k\times l}$ be arbitrary and $\mathbf{a}\in R_q^k$ uniform. Let $\mathbf{v}\in R^k$, $\mathbf{u}\in R^{k+l}$ and $i\le k$ be fixed such that $`\mathbf{u}^{\top}\equiv\mathbf{v}^{\top}[\mathbf{I}_k\mid\mathbf{A}]`$ modulo $q$ and $u_i\ne 0$ in $R$. Put

```math
\ell^2=\sum_{j=1}^{k+l}\gamma_j^2\,\Vert u_j\Vert_2^2+\frac{\tau}{4}\,\Vert u_i\Vert_1^2.
```

Then, with Euler's number $e$,

```math
\Pr[(\mathbf{A},\mathbf{a})\text{ is not binding}]\ \le\ |B_{\tau}|^2\left(\frac{4\sqrt{e\,(k+l+1)}\;\ell}{q}\right)^n.
```

The factor $`|B_{\tau}|^2`$ counts pairs of challenges, and the fraction enters once for each of the $n$ coefficients. Nothing is assumed about the factors of $q$, or of $X^n+1$ modulo $q$. So the theorem covers the signature's prime $q\equiv 1\bmod 2n$, modulo which $X^n+1$ splits completely.

Two things need care on the way from the small case to the theorem. The product $`(\mathbf{v}^{\top}\mathbf{a})\,\bar{c}`$ need no longer be uniform, because a short nonzero element need not be invertible modulo $q$. And the values of $\mathbf{u}^{\top}\mathbf{x}$, the *target* that this product must miss, now lie in a body in $n$ dimensions, whose volume we have to bound. Each takes one lemma.

### Multiplying by an element that has no inverse

Take $n=1$ and $q=100$, and multiply a uniform $a$ by $5$. The product is far from uniform, since it hits only the $20$ multiples of $5$. But those are evenly spread. An interval of length $L$ holds at most $L/5+1$ of them, so $5a$ falls in it with probability at most $(L+5)/100$. The missing inverse costs no more than widening the target by the multiplier, and the same is true in every dimension. For $`Y\subseteq R_{\mathbb{R}}`$, write $Y\bmod q$ for the image of $Y\cap R$ in $R_q$.

**Lemma 4 (multiples of a uniform element).** Let $0\ne\lambda\in R$ and let $a\in R_q$ be uniform. Let $`Y\subseteq R_{\mathbb{R}}`$, and let $`Y'\subseteq R_{\mathbb{R}}`$ be measurable with $`Y'\supseteq Y+\lambda\,[-\frac{1}{2},\frac{1}{2})^n`$. Then $\Pr[\lambda a\in Y\bmod q]\le\mathrm{vol}(Y')/q^n$.

*Proof.* We smear $a$ into a continuous variable, for which multiplication by $\lambda$ does preserve uniformity. Let $\rho$ be uniform in the cube $[-\frac{1}{2},\frac{1}{2})^n$ and independent of $a$. The cube is a fundamental domain of the lattice $R$, so $a+\rho$ is uniform on the torus $`\mathbb{T}=R_{\mathbb{R}}/qR`$. That is, its distribution is the Haar measure, the only probability measure on $\mathbb{T}$ that is invariant under all translations.

Multiplication by $\lambda$ maps $qR$ into itself, so it is a continuous endomorphism of the compact group $\mathbb{T}$. It is onto, because $\lambda$ is invertible in $`R_{\mathbb{R}}`$. The image of the Haar measure under an endomorphism is invariant under translation by every point of its range, which here is all of $\mathbb{T}$. So $\lambda a+\lambda\rho$ is uniform on the torus too.

If $\lambda a$ is the image of some $y\in Y\cap R$, then $\lambda a+\lambda\rho$ is the image of $y+\lambda\rho\in Y'$. The image of $Y'$ in $\mathbb{T}$ has measure at most $\mathrm{vol}(Y')/q^n$, since $qR$ has covolume $q^n$. ∎

### The volume of the target

As $\mathbf{x}$ ranges over a box, $\mathbf{u}^{\top}\mathbf{x}$ ranges over a linear image of a cube. Such a body is a sum of segments, one for each column of the map, and is called a *zonotope*. In the plane, three segments in different directions sum to a hexagon, which is tiled by three parallelograms, one for each pair. The volume is likewise a sum of absolute determinants in any dimension, and the lengths of the columns are enough to bound it.

**Lemma 5 (volume of a zonotope).** Let $1\le d\le h$ and $M\in\mathbb{R}^{d\times h}$, and let $\Vert M\Vert_F^2$ be the sum of the squares of the entries of $M$. Then

```math
\mathrm{vol}\left(M\,[-\tfrac{1}{2},\tfrac{1}{2}]^h\right)\le\binom{h}{d}^{1/2}\left(\Vert M\Vert_F^2/d\right)^{d/2}.
```

*Proof.* By a classical formula ([Shephard](https://doi.org/10.4153/cjm-1974-032-5), *Combinatorial properties of associated zonotopes*, 1974), the volume equals $\sum_S|\det M_S|$. Here $S$ runs through the sets of $d$ column indices, and $M_S$ is the square matrix of these columns. By the Cauchy–Schwarz inequality and the Cauchy–Binet formula, the square of this sum is at most

```math
\binom{h}{d}\sum_S(\det M_S)^2=\binom{h}{d}\det(MM^{\top}).
```

The eigenvalues of $MM^{\top}$ are nonnegative with sum $\Vert M\Vert_F^2$, so $\det(MM^{\top})\le(\Vert M\Vert_F^2/d)^d$ by the inequality of arithmetic and geometric means. ∎

### Proof of the binding theorem

*Proof of Theorem 3.* Suppose that $c\ne c'$ lie in one set $\mathrm{Ch}(\mathbf{w})$, with answers $\mathbf{r},\mathbf{r}'$. Then $\bar{c}=c-c'\ne 0$ and $\mathbf{x}=\mathbf{r}'-\mathbf{r}\in R^{k+l}$ satisfy

```math
\mathbf{a}\,\bar{c}=[\mathbf{I}_k\mid\mathbf{A}]\,\mathbf{x}\ \text{ in }R_q^k,\qquad\Vert x_j\Vert_{\infty}\le 2\gamma_j\ \text{ for all }j.
```

There are at most $`|B_{\tau}|^2`$ differences $\bar{c}$, and each has $\Vert\bar{c}\Vert_2\le 2\sqrt{\tau}$. Fix a nonzero $`\bar{c}\in B_{\tau}-B_{\tau}`$. It suffices to show that such an $\mathbf{x}$ exists with probability at most $`(4\sqrt{e(k+l+1)}\,\ell/q)^n`$.

We first isolate one uniform entry of $\mathbf{a}$. Because of the identity block, $u_j\equiv v_j$ modulo $q$ for $j\le k$. Let $`\lambda=\bar{c}\,u_i\in R`$. It is nonzero, since $R$ has no zero divisors, and $`\Vert\lambda\Vert_2\le\Vert u_i\Vert_1\Vert\bar{c}\Vert_2\le 2\sqrt{\tau}\,\Vert u_i\Vert_1`$. Multiplying the equation by $\mathbf{v}^{\top}$ gives

```math
\lambda\,a_i=\sum_{j=1}^{k+l}u_jx_j-\bar{c}\sum_{j\le k,\ j\ne i}u_ja_j\quad\text{ in }R_q.
```

Condition on the $a_j$ with $j\ne i$. Then $a_i$ is still uniform, and the subtracted term is a constant, represented by some $b_0\in R$. So the event implies $\lambda a_i\in Y\bmod q$ for the target

```math
Y=\Big\{\sum_ju_jx_j-b_0:\ \mathbf{x}\in R_{\mathbb{R}}^{k+l},\ \Vert x_j\Vert_{\infty}\le 2\gamma_j\Big\}.
```

Next we write the widened target as a zonotope. For $`y\in R_{\mathbb{R}}`$ let $\mathrm{rot}(y)\in\mathbb{R}^{n\times n}$ be the matrix of multiplication by $y$. Its columns are signed permutations of the coefficient vector of $y$, so $\Vert\mathrm{rot}(y)\Vert_F^2=n\Vert y\Vert_2^2$. Put $m=k+l+1$ and

```math
M=[\,4\gamma_1\mathrm{rot}(u_1)\mid\cdots\mid 4\gamma_{k+l}\,\mathrm{rot}(u_{k+l})\mid\mathrm{rot}(\lambda)\,]\in\mathbb{R}^{n\times mn}.
```

The last block does the widening, and is the source of the last term of $\ell^2$. The compact set $`Y'=M\,[-\frac{1}{2},\frac{1}{2}]^{mn}-b_0`$ contains $`Y+\lambda\,[-\frac{1}{2},\frac{1}{2})^n`$, because $x_j/(4\gamma_j)$ has coefficients in $[-\frac{1}{2},\frac{1}{2}]$. Also

```math
\Vert M\Vert_F^2=n\,\Big(16\sum_j\gamma_j^2\Vert u_j\Vert_2^2+\Vert\lambda\Vert_2^2\Big)\le 16\,n\,\ell^2.
```

By Lemmas 4 and 5 and the inequality $\binom{mn}{n}\le(mn)^n/n!\le(em)^n$, the conditional probability is at most

```math
\binom{mn}{n}^{1/2}\frac{(16\,\ell^2)^{n/2}}{q^n}\le\left(\frac{4\sqrt{em}\;\ell}{q}\right)^n.
```

Average over the other $a_j$ and take the union over $\bar{c}$. ∎

## 3. Search with quantum queries

Under a binding key, the forger is left with a search problem that has no lattice in it. Let $\mathcal{X}$ be a finite set of inputs and $G$ a finite abelian group of hash values, written additively. Let $F:\mathcal{X}\to G$ be a random function with independent uniform values. Each input $x$ has its own set $\mathrm{Acc}(x)\subseteq G$ of winning values, and the task is to find an $x$ with $F(x)\in\mathrm{Acc}(x)$. We write $\nu(S)=|S|/|G|$ for the density of $S\subseteq G$.

Suppose that every winning set has the same small density $\nu$. A classical algorithm with $Q$ queries and one last guess wins with probability at most $`(Q+1)\,\nu`$. Grover's algorithm spends two queries on each iteration, one to compute $F(x)$ and one to erase it. On a large domain it wins with probability about $`(Q+1)^2\,\nu`$, as long as that is small. The bound that we prove, $`(1+\sqrt{2}\,Q)^2\,\nu`$, is within a factor of two of this.

### The algorithms covered

The signature's reduction programs its oracle, answering some inputs from a table of its own. We want the bound to cover such oracles directly. The proof needs only that a query at $x$ depends on $F(x)$ additively, so we make that the definition. Below, $\mathsf{X}$ is the register that holds the queried input, and $\mathsf{Y}$ is the rest of the algorithm's memory.

**Definition 6 (additive query algorithm).** An *additive $Q$-query algorithm* consists of:

- a finite-dimensional Hilbert space $\mathsf{X}\otimes\mathsf{Y}$, where $\mathsf{X}$ has an orthonormal basis $`(|x\rangle)_{x\in\mathcal{X}}`$;
- a unit vector $\phi_0$ and unitaries $U_1,\ldots,U_Q$ of $\mathsf{X}\otimes\mathsf{Y}$;
- for each $x\in\mathcal{X}$, a unitary $V_x$ of $\mathsf{Y}$ and a unitary representation $T_x$ of $G$ on $\mathsf{Y}$, so that $`T_x(g+g')=T_x(g)\,T_x(g')`$.

None of these depends on $F$. The query $O_F$ and the successive states are

```math
O_F=\sum_x|x\rangle\langle x|\otimes V_x\,T_x(F(x)),\qquad\phi_0^F=\phi_0,\qquad\phi_t^F=U_t\,O_F\,\phi_{t-1}^F\quad(1\le t\le Q).
```

The *output* $`x^{*}`$ is the outcome of measuring $\mathsf{X}$ in its basis in the state $\phi_Q^F$.

**Example 7.** The definition covers the three situations that arise for the signature.

(a) *The standard oracle.* Let $V_x=1$, and let $T_x(g)$ be the translation $|y\rangle\mapsto|y+g\rangle$ of an answer register of $\mathsf{Y}$ whose basis is indexed by $G$. For $`G=\{0,1\}^{\kappa}`$ this is the XOR oracle.

(b) *A reprogrammed oracle.* Let a further register of $\mathsf{Y}$ hold a table, so that its basis states are partial functions from $\mathcal{X}$ to $G$. A query at $x$ should add the table's entry at $x$ to the answer register if there is one, and $F(x)$ otherwise. We split this in two, both halves controlled on the table. If there is an entry, $V_x$ adds it and $T_x(g)$ does nothing. If there is none, $V_x$ does nothing and $T_x(g)$ adds $g$. Then $T_x$ is a direct sum of translation and trivial representations, so one query to the reprogrammed oracle counts as one query.

The unitaries $U_t$ may change the table between queries, swapping an overwritten entry into a fresh register. A control qubit that switches off the table, or the whole query, is covered in the same way. The bound will speak of $`F(x^{*})`$, which is the value of the reprogrammed oracle when the table has no entry at $`x^{*}`$.

(c) *Challenges computed from hash values.* Let $\mathrm{ch}:G\to\mathcal{C}$ be a fixed map from hash values to challenges, and let $C(x)\subseteq\mathcal{C}$ be fixed sets. The event $`\mathrm{ch}(F(x^{*}))\in C(x^{*})`$ is a win for $\mathrm{Acc}(x)=\mathrm{ch}^{-1}(C(x))$. If $|C(x)|\le 1$ for all $x$, then $\nu(\mathrm{Acc}(x))\le\max_c\nu(\mathrm{ch}^{-1}(c))$, the probability of the likeliest challenge. Evaluations of $\mathrm{ch}$ are part of $\phi_0$ and the $U_t$, and are not counted.

The usual conventions bring a whole security game into this form, without changing the joint distribution of $F$ and $`x^{*}`$. A measurement is deferred by copying the register, in the measured basis, to a fresh register of $\mathsf{Y}$ that is afterward used only as a control. Classical messages are treated likewise. Every other party acts unitarily on further registers of $\mathsf{Y}$, and its queries to $F$ count toward $Q$. An algorithm with at most $Q$ queries is padded with switched-off ones, and $\mathcal{X}$ is any finite set that holds all points the algorithm can query or output.

**Theorem 8 (search bound).** Let $\mathrm{Acc}(x)\subseteq G$ be fixed sets, for $x\in\mathcal{X}$. Every additive $Q$-query algorithm satisfies

```math
\Pr[F(x^{*})\in\mathrm{Acc}(x^{*})]\ \le\ (1+\sqrt{2}\,Q)^2\,\max_{x\in\mathcal{X}}\nu(\mathrm{Acc}(x)).
```

The algorithm and the winning sets may also depend on a random variable that is independent of $F$, such as a key, other oracles or the algorithm's own randomness. We then apply the theorem for each of its values, and average.

### The oracle as a quantum register

Following [Zhandry](https://eprint.iacr.org/2018/276), we *purify* the oracle. Instead of drawing $F$ at the start, we give each input $x$ a register that holds the uniform superposition of all values, and measure these registers only at the end. The algorithm cannot tell the difference.

While the register of $x$ is still in its uniform state, the algorithm knows nothing about $F(x)$, and the output $x$ wins with probability exactly $\nu(\mathrm{Acc}(x))$. To do better it must disturb that register, and only the part of its state that queries $x$ can do so. We bound what one query gains at one input, and then add up.

Formally, let $`\mathsf{D}=\bigotimes_x\mathsf{D}_x`$ with $`\mathsf{D}_x=\mathbb{C}^G`$, and write $|\mathsf{u}\rangle=|G|^{-1/2}\sum_g|g\rangle$ for the uniform state. On $\mathsf{X}\otimes\mathsf{Y}\otimes\mathsf{D}$, a query reads its value from $`\mathsf{D}_x`$:

```math
O=\sum_x|x\rangle\langle x|_{\mathsf{X}}\otimes\sum_{g\in G}V_xT_x(g)\otimes|g\rangle\langle g|_{\mathsf{D}_x}.
```

The steps of the algorithm and the joint states are

```math
W_t=U_tO,\qquad\Phi_0=\phi_0\otimes|\mathsf{u}\rangle^{\otimes\mathcal{X}},\qquad\Phi_t=W_t\Phi_{t-1},
```

and $`W_{>t}=W_Q\cdots W_{t+1}`$ is everything after step $t$, so $`W_{>Q}=1`$. For $x\in\mathcal{X}$ and $S\subseteq G$ we need three projectors:

```math
X_x=|x\rangle\langle x|_{\mathsf{X}},\qquad\Pi_x=|\mathsf{u}\rangle\langle\mathsf{u}|_{\mathsf{D}_x},\qquad E_{x,S}=\sum_{g\in S}|g\rangle\langle g|_{\mathsf{D}_x}.
```

The first says that the algorithm points at $x$, the second that the register of $x$ is in its uniform state, and the third that its value lies in $S$.

For $f:\mathcal{X}\to G$ put $|f\rangle=\bigotimes_x|f(x)\rangle$. Then $O(\phi\otimes|f\rangle)=(O_f\phi)\otimes|f\rangle$. So $O$ is unitary, and $\Phi_t=|G|^{-|\mathcal{X}|/2}\sum_f\phi_t^f\otimes|f\rangle$ is the superposition of the runs with every possible function. We will use four facts.

- **(P0)** $`\Vert E_{x,S}X_x\Phi_Q\Vert^2=\Pr[x^{*}=x,\ F(x)\in S]`$, by the formula for $\Phi_Q$.
- **(P1)** $`E_{x,S}`$ commutes with $X_x$, $O$ and all $U_t$. Also $\Pi_x$ commutes with $X_x$ and all $U_t$, and $O$ commutes with $X_x$. Indeed, $U_t$ and $X_x$ act only on $\mathsf{X}\otimes\mathsf{Y}$, while $\Pi_x$ and $`E_{x,S}`$ act only on $`\mathsf{D}_x`$, and $O$ is controlled on the bases of $\mathsf{X}$ and $\mathsf{D}$.
- **(P2)** The commutator $[O,\Pi_x]=O\Pi_x-\Pi_xO$, which measures how much a query disturbs the register of $x$, satisfies $`[O,\Pi_x]=[O,\Pi_x]\,X_x`$. This is because $O(1-X_x)$ does not act on $`\mathsf{D}_x`$, and so commutes with $\Pi_x$.
- **(P3)** Call $`|\xi\rangle\in\mathsf{D}_x`$ *flat* if all its coordinates have absolute value $|G|^{-1/2}$. If $|\xi\rangle$ is flat and $`P=|\xi\rangle\langle\xi|_{\mathsf{D}_x}`$, then $`\Vert E_{x,S}P\phi\Vert=\nu(S)^{1/2}\Vert P\phi\Vert`$ for all vectors $\phi$. Indeed, $P\phi$ is a product with factor $|\xi\rangle$, and $`\Vert E_{x,S}|\xi\rangle\Vert^2=\nu(S)`$.

Here is where additivity helps. In a suitable basis of $\mathsf{Y}$, all that a query does to the register of $x$ is multiply its coordinates by a character of $G$. Only phases change. So a query can move the register out of the uniform state or into it, but the state at the other end is flat too, and has just as little weight on $S$.

**Lemma 9 (one query).** For all $x$, $S$ and vectors $\phi$ we have $`\Vert E_{x,S}\,[O,\Pi_x]\,\phi\Vert\le\sqrt{2}\,\nu(S)^{1/2}\,\Vert X_x\phi\Vert`$.

*Proof.* Write $`E=E_{x,S}`$ and $\Pi=\Pi_x$. By (P2) we may assume $\phi=X_x\phi$, and we work on the range of $X_x$, which $O$, $\Pi$ and $E$ preserve.

As $G$ is abelian, $`T_x(g)=\sum_{\psi}\psi(g)P_{\psi}`$, where $\psi$ runs through the characters of $G$ and the $`P_{\psi}`$ are mutually orthogonal projectors on $\mathsf{Y}$ with sum $1$. So $`O=V_x\sum_{\psi}P_{\psi}\otimes\Lambda_{\psi}`$, where $`\Lambda_{\psi}=\sum_g\psi(g)\,|g\rangle\langle g|`$ acts on $`\mathsf{D}_x`$. Since $V_x$ and the $`P_{\psi}`$ commute with $\Pi$,

```math
O^{\dagger}\,\Pi\,O=\sum_{\psi}P_{\psi}\otimes\Pi^{\psi},\qquad\Pi^{\psi}=\Lambda_{\psi}^{\dagger}\,\Pi\,\Lambda_{\psi},
```

and $\Pi^{\psi}$ projects onto the flat vector $`|G|^{-1/2}\sum_g\overline{\psi(g)}\,|g\rangle`$. For the trivial character $\Pi^1=\Pi$, and for $\psi\ne 1$ orthogonality of characters gives $`\Pi\,\Pi^{\psi}=0`$. Hence

```math
[O,\Pi]=O\,(\Pi-O^{\dagger}\Pi O)=O\,(J_1-J_2),\qquad J_1=\sum_{\psi\ne 1}P_{\psi}\otimes\Pi,\qquad J_2=\sum_{\psi\ne 1}P_{\psi}\otimes\Pi^{\psi}.
```

Here $J_1$ selects the part that is about to leave the uniform state, and $J_2$ the part that is about to enter it. They are projectors with $J_1J_2=0$, so $\Vert J_1\phi\Vert^2+\Vert J_2\phi\Vert^2\le\Vert\phi\Vert^2$. The operator $E$ commutes with the $`P_{\psi}`$, so the summands of $EJ_b\phi$ are mutually orthogonal, like those of $J_b\phi$. Applying (P3) to each and adding the squares gives $\Vert EJ_b\phi\Vert=\nu(S)^{1/2}\Vert J_b\phi\Vert$ for $b=1,2$. As $E$ commutes with the unitary $O$,

```math
\Vert E\,[O,\Pi]\,\phi\Vert\le\nu(S)^{1/2}\,(\Vert J_1\phi\Vert+\Vert J_2\phi\Vert)\le\sqrt{2}\,\nu(S)^{1/2}\,\Vert\phi\Vert.
```

The orthogonality of the two parts is what gives $\sqrt{2}$ in place of $2$. ∎

*Proof of Theorem 8.* Fix $x$, and put $S=\mathrm{Acc}(x)$, $`E=E_{x,S}`$ and $\Pi=\Pi_x$. Let $\alpha_t(x)=\Vert X_x\Phi_t\Vert$ be the amplitude with which the algorithm points at $x$ after $t$ steps.

The disturbed part of the final state, $\Phi_Q-\Pi\Phi_Q$, is a sum with one term for each query. Since $`W_{>t+1}W_{t+1}=W_{>t}`$ and $`W_{t+1}\Phi_t=\Phi_{t+1}`$, the following sum telescopes:

```math
\sum_{t=0}^{Q-1}W_{>t+1}\,[W_{t+1},\Pi]\,\Phi_t=\sum_{t=0}^{Q-1}(W_{>t}\,\Pi\,\Phi_t-W_{>t+1}\,\Pi\,\Phi_{t+1})=W_{>0}\,\Pi\,\Phi_0-\Pi\,\Phi_Q=\Phi_Q-\Pi\,\Phi_Q.
```

The last step uses $\Pi\Phi_0=\Phi_0$. By (P1), $`[W_{t+1},\Pi]=U_{t+1}[O,\Pi]`$.

Now apply $EX_x$ to both sides. In the sum, move $E$ past $X_x$, $`W_{>t+1}`$ and $`U_{t+1}`$, which have norm at most $1$, and use Lemma 9. For the undisturbed part $\Pi\Phi_Q$, use $`EX_x\Pi=E\,\Pi X_x`$ and (P3). This gives

```math
\Vert EX_x\Phi_Q\Vert\le\Vert E\,\Pi X_x\Phi_Q\Vert+\sum_{t=0}^{Q-1}\Vert E\,[O,\Pi]\,\Phi_t\Vert\le\nu(S)^{1/2}\Big(\alpha_Q(x)+\sqrt{2}\sum_{t=0}^{Q-1}\alpha_t(x)\Big).
```

The first term is a blind guess, and each of the others is the gain from one query. We square, using (P0) on the left. On the right we use the Cauchy–Schwarz inequality with the weights $1,\sqrt{2},\ldots,\sqrt{2}$, whose sum is $`1+\sqrt{2}\,Q`$:

```math
\Pr[x^{*}=x,\ F(x)\in\mathrm{Acc}(x)]\le\nu(\mathrm{Acc}(x))\,(1+\sqrt{2}\,Q)\Big(\alpha_Q(x)^2+\sqrt{2}\sum_{t=0}^{Q-1}\alpha_t(x)^2\Big).
```

Finally, bound $\nu(\mathrm{Acc}(x))$ by its maximum and sum over $x$. At each step the algorithm has only one unit of weight to share among the inputs, $\sum_x\alpha_t(x)^2=\Vert\Phi_t\Vert^2=1$. So the last bracket sums to $`1+\sqrt{2}\,Q`$ as well. ∎

## 4. Application to the signature

Binding and search together give Lemma 1 of [the Module-LWE signature](../keys/rerandomized-lattice-signature.md), its bound on the self-target problem. In its letters, a solver gets a uniform $\mathbf{A}\in R_q^{k\times l}$, with $k\ge 2$, and a uniform $t^{\circ}\in R_q^k$. It must find a message digest $\mu$, a commitment $w$ and vectors $x_1,x_2$ such that

```math
\mathbf{A}x_1+x_2-\mathrm{ch}(H(\mu,w))\,t^{\circ}=\mathrm{rep}(w),\qquad\Vert x_1\Vert_{\infty}\le z_1,\qquad\Vert x_2\Vert_{\infty}\le z_2.
```

As in ML-DSA, $w$ holds only high bits, and $\mathrm{rep}(w)\in R_q^k$ is the vector that they stand for. The hash has two layers: the random oracle $H$ gives $\lambda_c$ bits, which $\mathrm{ch}$ expands to a challenge in $`B_{\tau}`$. This is the equation of Definition 2 with $\mathbf{a}=-t^{\circ}$ and $\mathbf{r}=(x_2,x_1)$, where $\gamma_j=z_2$ for $j\le k$ and $\gamma_j=z_1$ for $j>k$.

**Planting the short vector.** Given an instance $(\mathbf{C},\mathbf{b})$ of $\mathrm{MLWE}(l,k-1,\eta')$, the reduction puts $\mathbf{A}=[\mathbf{C}\mid\mathbf{b}]^{\top}$ and draws $t^{\circ}$ itself. If $\mathbf{b}$ is uniform, this is the real problem. If $\mathbf{b}=\mathbf{Cs}+\mathbf{e}$, the last row of $\mathbf{A}$ is nearly a combination of the others: for $\mathbf{v}=(\mathbf{s},-1)$ we have $\mathbf{v}^{\top}\mathbf{A}=(\mathbf{Cs}-\mathbf{b})^{\top}=-\mathbf{e}^{\top}$. So we take $\mathbf{u}=(\mathbf{s},-1,-\mathbf{e})$ and $i=k$, the position of the entry $-1$. Since $t^{\circ}$ is drawn independently, Theorem 3 applies for each fixed $(\mathbf{C},\mathbf{s},\mathbf{e})$, with

```math
\ell^2=z_2^2\,(\Vert\mathbf{s}\Vert_2^2+1)+z_1^2\,\Vert\mathbf{e}\Vert_2^2+\tau/4.
```

Because the reduction chooses $\mathbf{A}$, it has to program the oracle from which the scheme expands its matrix. The argument covers a random matrix, and says nothing about any one fixed matrix.

The reduction also has to answer the solver's quantum queries to $H$, $\mathrm{ch}$ and any other oracle. With random oracles of its own, as Section 1 allows, this takes time about $Q$ for $Q$ queries in all. Without them, a [perfect simulation](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) takes about $4Q^2$ multiplications. Model the Module-LWE advantage as running time divided by the quantum core-SVP cost. With the simulation, it reaches 1 before the search bound below does, in all three of the signature's parameter sets, and in the smallest it does so even in time $Q$. [Appendix A.4 of the signature's page](../keys/rerandomized-lattice-signature.md#a4-unforgeability) gives the numbers of queries at which the lattice terms of its forgery bounds reach 1.

**Bounding the search.** Fix a binding key, $\mathrm{ch}$ and the other oracles. A solution has $\mathrm{ch}(H(\mu,w))\in\mathrm{Ch}(\mathrm{rep}(w))$. So we use Example 7(c) with $F=H$ and $`G=\{0,1\}^{\lambda_c}`$, taking $C(x)=\mathrm{Ch}(\mathrm{rep}(w))$ at $x=(\mu,w)$ and $C(x)=\emptyset$ at inputs of any other form. If $\mathrm{ch}$ sends at most a fraction $`2/|B_{\tau}|`$ of the hash values to each challenge, Theorem 8 bounds the success of a solver with $Q$ queries to $H$ by

```math
2\,(1+\sqrt{2}\,Q)^2/|B_{\tau}|.
```

The solvers that we care about are built from forgers, in the proofs of Theorems 1 and 2 of [the key shift for ML-DSA](../keys/stock-verifier-key-shift.md). They answer programmed points from a table and win at an unprogrammed point, so Example 7(b) covers them. Simulated signing makes no query to $H$, and every other use of $H$ costs one. A solver's last step recomputes the challenge, in order to write down its solution. Theorem 8 speaks only of the point $(\mu,w)$, so we stop the solver before that step, and it has then made at most the $Q$ queries counted there.

**Covering Module-SIS.** The signature's Lemma 2 turns a solver for Module-SIS into a distinguisher for $\mathrm{MLWE}(l,k,\eta')$. Monotonicity turns that into one for $\mathrm{MLWE}(l,k-1,\eta')$, the problem planted above. So one assumption covers both.

**What binding costs.** Theorem 3 says something only when the fraction $`4\sqrt{e(k+l+1)}\,\ell/q`$ is below $`|B_{\tau}|^{-2/n}`$, and this calls for a large modulus. At ML-DSA-87's parameters, where $q\approx 2^{23}$, the threshold is about $1/4$. A typical $(\mathbf{s},\mathbf{e})$ with $\eta'=2$ gives a fraction of about 200, so the bound is vacuous.

The Module-LWE signature has $n=512$ and $q\approx 2^{43.5}$. Its $`|B_{\tau}|^2`$ is about $2^{513}$, or one bit per coefficient, so the threshold is about $1/2$. In its middle parameter set, set II, a typical $(\mathbf{s},\mathbf{e})$ gives 0.27. The shape of the target matters here: had we enclosed it in a cube instead, the fraction would have been 2.5. We compute these figures in [a short script](../../code/signing/module-lwe-signature-lemmas/).

## 5. Related work

**Binding.** The plan of joining a search bound to a key under which each commitment has at most one answerable challenge is the *lossy key* argument of [Abdalla, Fouque, Lyubashevsky and Tibouchi](https://eprint.iacr.org/2013/856), who generalize a scheme of [Katz and Wang](https://doi.org/10.1145/948109.948132). We follow it as [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) give it against quantum attackers (Theorem 3.4, Lemmas 4.5 and 4.6). They keep the matrix uniform, and choose $q\equiv 5\bmod 8$ so that short nonzero elements are invertible. [Nguyen](https://eprint.iacr.org/2019/973) extends their count of short vectors to every prime modulus (Theorem 3.8), and gives lossy signatures over a fully split ring with $n=512$ and $q\approx 2^{45}$ (Tables 1 and 2). That route plants nothing, so it needs no second Module-LWE instance, but it needs short answers. The count says something only when $(4z_1+1)^l(4z_2+1)^k$ is below $q^k$, and in set II that product is [about $2^{92}$ times larger](../../code/signing/module-lwe-signature-lemmas/binding.out).

[Pan and Wagner](https://eprint.iacr.org/2022/015) plant an LWE instance in the matrix to make a commitment scheme binding (Section 4.1), as we do for the key. [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968) base SelfTargetMSIS on Module-LWE for $q\equiv 1\bmod 2n$ by another route, through quantum reprogramming and rewinding. The signature takes its ring and modulus from them.

**Search.** The proof of Theorem 8 follows [Zhandry's](https://eprint.iacr.org/2018/276) preimage bound (Theorem 1, Lemma 5, Corollary 1), one register at a time. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) also argue by a commutator bound, and obtain the factor $152(Q+1)^2$ (Proposition 3.5). [Rosmanis](https://arxiv.org/abs/2103.08975) treats the case of one winning value. For the standard oracle, the measure-and-reprogram theorem of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282) (Theorem 2) gives the factor $(2Q+1)^2$: at that loss it yields an algorithm that names $x$ before a uniform value is drawn, and so wins with probability at most $\nu$. Theorem 8 improves on this by less than a factor of two.

[Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) prove the factor $8(Q+1)^2$ for a function whose values are independent biased bits (Theorem 1), and Kiltz, Lyubashevsky and Schaffner let the bias vary with the input (Lemma 2.1). In that model a single query tests whether an input wins. Such a test takes two queries to $F$, and with $2Q$ in place of $Q$, Theorem 8 has the same leading constant as theirs.
