# Batch arguments from LWE, with one matrix product as the hash

Can one short proof cover all the payments in a block, with no random oracle anywhere? The usual way to merge proofs is recursion. There a circuit computes the very hash that the analysis treats as an oracle, so extraction has to be assumed ([Chapter 7](../../07-recursion.md)). A *batch argument* proves $k$ statements at once and promises less: a witness can be extracted for one of them, at an index hidden in the public parameters. That much is known to follow from LWE, by way of probabilistically checkable proofs (PCPs).

Here we ask how little machinery it needs. We build batch arguments from LWE out of linear algebra, with a Fiat–Shamir hash that is just the top bits of one matrix product. For a circuit of $N$ gates and a security parameter $\lambda$, the main scheme's proofs have $`(N+\log_2k)\,\mathrm{poly}(\lambda)`$ bits. In a separate scheme with a superpolynomial modulus, the same hash lets anyone merge proofs, up to a depth fixed in advance.

These are feasibility results. For $2^{12}$ statements of $2^{17}$ gates each, the witnesses total $2^{29}$ bits. We estimate the main scheme's proof at $2^{199}$ bits, or $2^{102}$ in a variant, even before the parameters are raised to pay for the losses in the reductions (Section J).

## The idea

The prover sends vectors modulo $q$. In the security proof they are LWE ciphertexts under a secret $s$, and the verifier's task comes down to checking, without $s$, that many of them decrypt to something small. Call $s^{\top}x$ the *phase* of the vector $x$, and picture it on a circle where $q$ is one full turn. A phase that should be small and is not is a *defect*.

The natural way to check many vectors is to check random sums of them. Take the smallest case. The prover has fixed $t$ vectors $y_1,\ldots,y_t$, the *accumulators*, and one more vector $x$, whose phase is half a turn. The verifier draws bits $c_1,\ldots,c_t$ and goes on to check the sums $y_j+c_jx$. To pass, the prover must have guessed every bit: $y_j$ needs a phase near 0 if $c_j=0$, and near half a turn if $c_j=1$. Against a live verifier, the guesses are all right with probability $2^{-t}$.

Now remove the verifier. Write the accumulators as a string of bits $\omega$, and let $c_j$ be the top bit of entry $j$ of $K\omega+\kappa_0$, for a public random matrix $K$ and vector $\kappa_0$. By the top bit we mean 1 if the entry is nearer to half a turn than to 0, and 0 otherwise. The prover's $j$-th guess is the phase of $y_j$, which is a linear function of $\omega$. Under LWE, the reduction can hide this function in row $j$ of $K$ without the prover noticing. Then, apart from a little noise,

```math
c_j=\text{top bit of }(z_j+\text{phase of }y_j),
```

where $z_j$ is a random offset. Half of the time the offset is nearer to half a turn than to 0. In such a row, guessing 0 yields the challenge 1, and guessing 1 yields the challenge 0. The hash reads the prover's guess and contradicts it.

The prover can try for better offsets by changing $\omega$. But an LWE matrix is close to one of low rank, so the offsets depend on $\omega$ only through a vector with few entries. With enough rows, it is overwhelmingly likely that every value of this vector leaves some row contrary, and then no input at all lets the defect cancel. Lemma 1 proves this for any defect at least a third of a turn from 0, and with many vectors in place of $x$.

A smaller defect can be doubled until it is that large, provided that it is much larger than the phases that the check tolerates. So each round of sums proves a bound looser by some factor, and over many rounds these factors would multiply. A second idea prevents that. The prover also certifies, with a Gram matrix, that the squares of the phases in a block of vectors have a small sum modulo $q$. Such a sum is either truly small or at least about $q$. So the block has only small phases or it has a huge one, with nothing in between, and the hash catches the huge ones. The slack now adds instead of multiplying, and the modulus stays polynomial.

## What it gives

- **Theorem 1** is the main scheme, which repeatedly halves the number of statements. Its public parameters are uniform bits, and neither their length nor the modulus depends on $N$. With $\log_2q$ times as many rows in the hash, and for almost all parameters made for the extractor, extraction succeeds even against unbounded provers.
- **Theorem 2** is the simplest scheme, and a good one to read first. Its verifier makes four matrix checks, and its proofs grow as $k^{3/4}$.
- **Theorem 3** does without Gram matrices. It gives the smaller figure above, but needs LWE with a quasi-polynomial ratio of modulus to noise, where Theorems 1 and 2 have a polynomial one.
- **Theorem 4** gives proofs that merge, in a tree of preset depth, which those of Theorems 1 to 3 do not. No challenge is stored: the verifier needs only the last proof, the statements and the shape of the tree. The extractor follows one path to a leaf.
- **Theorem 5** lets any keyed hash take the place of ours in Theorem 4, if it is secure in one explicit game. A general-purpose hash from LWE is secure in it, and a direct one is left open.
- **Theorem 6** asks whether challenges are needed at all. It treats a narrow class of schemes without them, in which a fixed matrix checks a certificate for a digest, and soundness comes from decrypting that check to a simple function of the hidden bit. In this class, the width of that matrix and the length of the digest cannot both be sublinear in $k$.

Lemma 1, the row-by-row replacement in Lemma 2, completeness and extraction in Theorem 2(a), and three cases of Theorem 6 are proved in [Lean](../../lean/short-proofs/coinless-lwe-batching/README.md), and we say so at each. The remaining results are argued on paper, with proofs given in full here.

None of the schemes is zero knowledge, and their provers are deterministic. A private ledger would have to batch witnesses that are themselves zero-knowledge proofs, and merge them in trees of uniform shape. The proofs are also malleable, since the challenges do not bind the statements, so the network's name and the signed transaction digest would have to enter the circuit's gates.

## Related work

[Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) build batch arguments of size polylogarithmic in $k$ from polynomially hard LWE, with uniform parameters, using PCPs and a general-purpose hash for Fiat–Shamir. [Paneth and Pass](https://eprint.iacr.org/2023/1394) and [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) give shorter proofs than Theorem 1, with extraction against efficient provers. Their proofs have about the length of one witness plus $`\mathrm{poly}(\lambda,\log_2k)`$ bits, where ours spend $`\mathrm{poly}(\lambda)`$ bits on every gate.

The recursion of Theorem 1, which proves openings as a new batch and takes the instances in pairs, follows Choudhuri, Jain and Jin (their Section 2.3.1). [Kalai, Lombardi, Vaikuntanathan and Wichs](https://eprint.iacr.org/2022/1320) adapt it to make any argument for index languages polylogarithmic in $k$, if its size and verifier grow as $k^{1-\Omega(1)}$, as in Theorem 2. Their transformation proves that verifiers accept, and uses a hash that LWE provides (their Theorem 8.1). What Theorem 1 offers is directness: it uses no PCP, and evaluates no circuit for a verifier or for decryption. In this it resembles the pairing-based arguments of [Waters and Wu](https://eprint.iacr.org/2022/336).

For merging, Devadas, Goyal, Kalai and Vaikuntanathan, [Döttling, Malavolta and Paneth](https://eprint.iacr.org/2026/003), and [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) give guarantees that imply or exceed that of Theorem 4, as do [Paneth and Pass](https://eprint.iacr.org/2026/662) for deterministic computations. In the random-oracle model, [Chen](https://eprint.iacr.org/2025/1905) keeps the hash out of the circuit by folding many statements at once.

Our tools have close relatives. [Brakerski, Koppula and Mour](https://eprint.iacr.org/2020/258) make Fiat–Shamir hashes from trapdoor hash functions. Our digest binds one hidden position, like the hash of [Hubáček and Wichs](https://eprint.iacr.org/2014/669), and is an algebraic tree, like that of [Döttling et al.](https://eprint.iacr.org/2023/404) Exact Euclidean norms are proved in Lova, by [Fenzi, Knabenhans, Nguyen and Pham](https://eprint.iacr.org/2024/1964), and [Paneth and Rothblum](https://eprint.iacr.org/2017/903) build arguments from a weak public test, which recognizes ciphertexts that encrypt zero by construction.

## A. Conventions and games

Throughout, $k$ is the number of statements, and $\lambda$ governs the statistical errors and the asymptotic bounds. The circle is $\mathbb{T}=\mathbb{R}/\mathbb{Z}$, and $\Vert\xi\Vert$ is the distance from $\xi$ to the nearest integer. For $`x\in\mathbb{Z}_q`$, $|x|$ is the absolute value of the centered representative. For vectors and matrices, $|\cdot|$ is the largest such value of an entry, while $`|\cdot|_1`$ and $`|\cdot|_2`$ are the usual norms. Unit vectors are written $`\mathbf{e}_i`$. The gadget matrix is $G=I_n\otimes(1,2,4,\ldots)$, and $G^{-1}(Y)$ is the matrix of bits with $`G\,G^{-1}(Y)=Y`$.

The symbols $t,r,\ell,P,n',\varepsilon_H,\delta_H$ belong to the hash of Section B and keep their meaning throughout. Those of Section E carry into F to H, and the rest are local to their section.

### The assumption

The problem $\mathrm{LWE}(n,q,m)$ is to tell $(\bar{A},s^{\prime\top}\bar{A}+e^{\top})$ from uniform, where $`\bar{A}\in\mathbb{Z}_q^{n\times m}`$ and $s'$ are uniform. We assume that it is hard in the standard form, in which the entries of the noise $e$ are independent rounded Gaussians of parameter $\varsigma_0\ge 2\sqrt{n}$. [Peikert, Regev and Stephens-Davidowitz](https://eprint.iacr.org/2017/258) base this form on worst-case lattice problems for any modulus (their Theorem 5.1). So we may take all the moduli of the public parameters to be powers of 2, which makes the parameters a string of uniform bits.

Our proofs need bounded noise, so they condition each entry on lying in $[-\beta,\beta]$. This moves $m$ samples by a statistical distance of at most $2m\exp(-\pi\beta^2/\varsigma_0^2)$, and each LWE advantage $\varepsilon$ below means the Gaussian advantage plus this term. Taking $\beta=O(\varsigma_0\sqrt{\lambda+\log_2(\text{loss}\cdot m)})$ brings the term down to $2^{-\lambda}$, even after it is multiplied by the reduction's loss. One $\beta$ serves all the LWE instances of a scheme.

Advantages are taken at the adversary's running time, plus one run of the setup, the verifier, the extractor and any procedure used to decide whether a statement is false. Every reduction runs the adversary once, without rewinding. So every bound holds for quantum adversaries if LWE is hard for them, and for Theorem 5 if its game is too.

### Batch arguments

The algorithm $\mathsf{Gen}$ outputs the public parameters, a uniform *reference string*, or just *string*. The prover $\mathsf{P}$ takes a circuit, statements $`\mathsf{x}_1,\ldots,\mathsf{x}_k`$ and their witnesses, and the verifier $\mathsf{V}$ checks its proof. For the analysis, $`\mathsf{TGen}(i^{*})`$ outputs a string that hides the index $`i^{*}`$, with a trapdoor for the extractor $\mathsf{Ext}$. We ask for three properties.

- *Completeness.* Honest proofs are accepted, for every string.
- *Index hiding.* For every $`i^{*}`$ fixed beforehand, an adversary tells the string of $`\mathsf{TGen}(i^{*})`$ from uniform with advantage at most $`\varepsilon_{\mathrm{hid}}`$.
- *Somewhere extraction.* The adversary receives the string of $`\mathsf{TGen}(i^{*})`$, and then outputs a circuit, statements and a proof. It wins if $\mathsf{V}$ accepts and $\mathsf{Ext}$ returns no witness for $`\mathsf{x}_{i^{*}}`$. This happens with probability at most $`\varepsilon_{\mathrm{ext}}`$.

Extraction is *statistical* if, except with probability $`\varepsilon_{\mathrm{ext}}`$ over the string, no winning output exists. This is the notion used by [Nassar, Waters and Wu](https://eprint.iacr.org/2026/1932) (their Definition A.7). It implies the *somewhere statistical soundness* used by [Devadas, Jain, Waters and Wu](https://eprint.iacr.org/2025/944) (their Definition 2.8), which asks only that a fixed false statement at the hidden index have no accepted proof. Both are properties of the string of $\mathsf{TGen}$ alone. Passing to a uniform string costs $`\varepsilon_{\mathrm{hid}}`$, and leaves a computational guarantee.

That guarantee is soundness. Fix a circuit, an index $`i^{*}`$ and a false statement beforehand. On a uniform string, a proof for that circuit, with that statement at $`i^{*}`$, is accepted with probability at most $`\varepsilon_{\mathrm{hid}}+\varepsilon_{\mathrm{ext}}`$, because this event can be tested efficiently. If the circuit or the statement is chosen after the string, the test needs a *decider*: an efficient procedure that tells whether a statement is false for a circuit, using a trapdoor of the language. If the adversary also chooses where the false statement goes, the reduction guesses $`i^{*}`$, and the bound becomes $`k(\varepsilon_{\mathrm{hid}}+\varepsilon_{\mathrm{ext}})`$.

In an *index language* the statement $`\mathsf{x}_i`$ is the number $i$ itself, so the verifier has no list of statements to read.

### Mergeable batch arguments

Sections G and H build proofs in a tree. One relation $R$, a cap $d$ on depth and a cap $k$ on weight are fixed before the string. $\mathsf{Leaf}(\mathsf{x},w)$ makes a proof of level 0, and $\mathsf{Merge}$ turns two proofs of level $l-1$ into one of level $l\le d$. $\mathsf{Check}$ tests a proof against its *shape*, which is the graph of merges with the statements at its leaves.

A *self-merge* is a node whose two children are the same subtree, statements included. It serves to raise a proof by one level. *Weight* counts leaves: a leaf has weight 1, a self-merge has the weight of its child, and any other node has the sum of its two children's weights. Again there are three properties.

- *Robust completeness.* Within the caps, any two proofs of one level that pass $\mathsf{Check}$, however they were made, merge into one that passes.
- *Path extraction.* A path $`\chi\in\{0,1\}^d`$ is fixed before the string, and hidden in it. From the top node, of level $l$, go to child $\chi_l$, and so on down to a leaf $`\mathsf{x}_{\chi}`$. The adversary wins if $\mathsf{Check}$ accepts a proof of level at least 1 and $\mathsf{Ext}$ returns no witness for $`\mathsf{x}_{\chi}`$.
- *Adaptive soundness.* On a uniform string, the adversary wins if $\mathsf{Check}$ accepts and the statement at some leaf is false.

## B. The hash: one matrix, one top bit

For a point $\xi$ of the circle, let $\mathrm{top}(\xi)=0$ if $\xi\in[-1/4,1/4)$, and 1 otherwise. This is its top bit, after a quarter turn. A *key* is a triple $(K,\kappa_0,\Gamma)$, uniform in $`\mathbb{Z}_P^{t\times\ell}\times\mathbb{Z}_P^t\times\{0,1\}^{t\times r}`$. On an input $`\omega\in\{0,1\}^{\ell}`$, the *hash bits* are

```math
c_j=\mathrm{top}\big((K\omega+\kappa_0)_j/P\big),\qquad j=1,\ldots,t,
```

and the *challenges* are the products $`c_j\Gamma_{ji}`$. The matrix $\Gamma$ lets us absorb $r$ vectors at once. Its row $\Gamma_j$ names a fixed subset of them, and $c_j$ says whether that subset is added to accumulator $j$.

The reduction replaces $K$ by a matrix that hides a linear map. Let $F\in\mathbb{R}^{t\times\ell}$ be fixed independently of $(\kappa_0,\Gamma)$. The key is *planted* at $F$ if

```math
K=SA'+E+\lfloor PF\rceil,
```

where $`A'\in\mathbb{Z}_P^{n'\times\ell}`$ and $`S\in\mathbb{Z}_P^{t\times n'}`$ are uniform, and $E$ is LWE noise with $|E|\le\beta$. We write $\varepsilon_H$ for the advantage against $\mathrm{LWE}(n',P,\ell)$.

Next we say what a successful cheat looks like. Think of $F_j\omega$ as the phase of accumulator $j$, and of $\delta_i$ as the phase of the $i$-th vector absorbed, both measured in turns. Given a parameter $\eta$, a pair $`(\omega,\delta)\in\{0,1\}^{\ell}\times\mathbb{T}^r`$ *fits* $F$ if

```math
\max_i\Vert\delta_i\Vert\ge 1/3\quad\text{and}\quad\Vert F_j\omega+c_j\langle\Gamma_j,\delta\rangle\Vert\le\eta/2\ \text{ for all }j\le t.
```

In words, some vector has a large defect, and yet every sum looks small. Under a planted key with enough rows, there is almost never such a pair.

**Lemma 1 (no defect cancels under a planted key).** Let $\eta>0$ and $P\eta\ge 3\ell(\beta+1)$, and fix any $S,A',F$ and any $E$ with $|E|\le\beta$.

(a) If $\ell\ge 4$ and $M\ge r/\eta$ is an integer, then a fitting pair exists with probability at most $P^{n'}M^r(5/6+3\eta)^t$ over $(\kappa_0,\Gamma)$.

(b) If $r=1$ and $\Gamma$ is the all-ones column, then a fitting pair exists with probability at most $2P^{n'}(2/3+2\eta)^t$ over $\kappa_0$.

*Proof.* Put $`h=A'\omega\in\mathbb{Z}_P^{n'}`$, and let $z=(Sh+\kappa_0)/P$ be the vector of offsets. For a fixed $h$, the $z_j$ are independent and uniform multiples of $1/P$. The bit $c_j$ is the top bit of $`z_j+F_j\omega+\mathrm{err}_j`$, where $`|\mathrm{err}_j|\le\ell(\beta+1/2)/P\le\eta/3`$.

Suppose that $(\omega,\delta)$ fits, and put $y_j=\langle\Gamma_j,\delta\rangle$. If $c_j=0$, the hashed value is within $1/4$ of 0 and $\Vert F_j\omega\Vert\le\eta/2$, so $z_j$ is within $1/4+5\eta/6$ of 0. If $c_j=1$, the hashed value is within $1/4$ of $1/2$ and $F_j\omega$ is within $\eta/2$ of $-y_j$, so $z_j$ is within $1/4+5\eta/6$ of $1/2+y_j$. Thus $z_j$ lies in one of two slightly widened half circles. They cover the circle when $y_j=0$, but a defect rotates one of them and opens a gap. The pair fits only if all $t$ offsets miss their gaps.

(a) Round $\delta$ to multiples of $1/M$. The result $\delta'$ takes $M^r$ values, some entry has $`\Vert\delta'_i\Vert\ge 1/3-1/(2M)`$, and $`y'_j=\langle\Gamma_j,\delta'\rangle`$ is within $r/(2M)$ of $y_j$. Fix $(h,\delta')$, and put $g=5\eta/6+r/(2M)$ for the total widening.

The half circles $[-1/4,1/4]$ and $[1/4+y',3/4+y']$ both lie in $[1/4+y',5/4]$ if $0\le y'\le 1/2$, and in $[-1/4,3/4+y']$ if $`-1/2\le y'<0`$. Either way they lie in one arc of length $1-\Vert y'\Vert$. So $z_j$ must lie in an arc of length $`1-\Vert y'_j\Vert+2g`$, which has probability at most that length plus $1/P$.

The gap is wide on average. If we fix all of $\Gamma_j$ except entry $i$, then $`y'_j`$ is equally likely to be some $y$ or $`y+\delta'_i`$, and $`\Vert y\Vert+\Vert y+\delta'_i\Vert\ge\Vert\delta'_i\Vert`$. So the mean of $`\Vert y'_j\Vert`$ is at least $1/6-1/(4M)$, and an offset misses its gap with probability at most

```math
\frac{5}{6}+\frac{1}{4M}+\frac{5\eta}{3}+\frac{r}{M}+\frac{1}{P}\le\frac{5}{6}+3\eta.
```

Here we used $1/(4M)\le\eta/4$, $r/M\le\eta$ and $1/P\le\eta/12$. The rows are independent, and a union bound over $(h,\delta')$ gives the claim.

(b) Now $y_j=\delta\in[1/3,2/3]$, and no rounding is needed. If $\delta\le 1/2$, both half circles lie in $[-5/12,1/4]$, and otherwise they lie in $[-1/4,5/12]$. Each of these arcs has length $2/3$, and $2/3+5\eta/3+1/P\le 2/3+2\eta$. Take the union over $h$ and the two cases. ∎

Both parts have Lean proofs that match the statements above, phrased as counts of keys: `planted_key_hash` in [ArcSpread.lean](../../lean/short-proofs/coinless-lwe-batching/ArcSpread.lean) is part (a), and `fewKeys` in [TorusHashLemma.lean](../../lean/short-proofs/coinless-lwe-batching/TorusHashLemma.lean) is part (b).

### Standard parameters

Outside Section D we take $\eta=1/48$, $M=48r$ and $P\ge 144\ell(\beta+1)$. A sum then looks small if it is within $1/96$ of a turn of 0, and the bound of Lemma 1(a) is

```math
\delta_H=P^{n'}(48r)^r(43/48)^t.
```

Since $\log_2(48/43)>0.158$, either of two choices gives $\delta_H\le 2^{-\lambda'}$ for a target $\lambda'$. The *first standard set* starts from $r$ and takes $t\ge 7(n'\log_2P+r\log_2(48r)+\lambda')$. The *second* takes $t=13(n'\log_2P+\lambda')$ and then $r=\lfloor t/(13\log_2(48t))\rfloor$.

### From a planted key to a uniform one

A scheme will have several maps $F$ to worry about, all computed from its trapdoor $\sigma$. We can plant each in a separate thought experiment, or give each its own rows and plant them all at once. The second way is what makes extraction statistical.

**Lemma 2 (several maps).** Let $\sigma$ be sampled efficiently and independently of the key, and let $F^{(1)},\ldots,F^{(\Pi)}$ be computed efficiently from $\sigma$.

(a) An efficient algorithm that is given $\sigma$ and a uniform key outputs a pair that fits some $F^{(\pi)}$ with probability at most $\Pi(t\varepsilon_H+\delta_H)$.

(b) Let $t=\Pi t_0$, divide the rows into $\Pi$ groups of $t_0$, and plant the matrix that agrees with $F^{(\pi)}$ on group $\pi$. Even given $\sigma$, this key is told from uniform with advantage at most $t\varepsilon_H$. Except with probability $\Pi\delta_H(t_0)$, no pair fits any $F^{(\pi)}$, where $\delta_H(t_0)$ is the bound of Lemma 1 for $t_0$ rows.

*Proof.* Replace the rows of $SA'+E$ by uniform rows, one at a time. For row $j$, the reduction takes $A'$ and that row from its LWE instance, samples $\sigma$ and the other rows itself, and adds $\lfloor PF\rceil$. So even given $\sigma$, a planted key is told from uniform with advantage at most $t\varepsilon_H$.

(a) Whether the output fits $F^{(\pi)}$ can be decided from $\sigma$ and the key. Under the key planted at $F^{(\pi)}$ this has probability at most $\delta_H$. Sum over $\pi$.

(b) A pair that fits $F^{(\pi)}$ on all rows fits it on group $\pi$. Apply Lemma 1 to those rows. ∎

The row-by-row replacement, together with its loss of $t\varepsilon_H$, is proved in Lean as `hop_of_lwe` in [FlatBatch.lean](../../lean/short-proofs/coinless-lwe-batching/FlatBatch.lean). There, part (a) is used only in the form required by Theorem 2(a).

### Steps

The schemes use the hash in *steps*. A step takes accumulators $y_1,\ldots,y_t$ and *items* $x_1,\ldots,x_r$, all in $`\mathbb{Z}_q^D`$. It hashes the $\ell=tD\lceil\log_2q\rceil$ bits $\omega$ of the accumulators, and outputs the new accumulators

```math
y_j+c_j\sum_i\Gamma_{ji}x_i.
```

Nothing else is hashed: not the statements, not the step's position, and not even the items. That is safe because Lemma 1 covers every $\delta$ at once, so the items may as well be chosen after the challenges.

Let $`\psi:\mathbb{Z}_q^D\to\mathbb{T}`$ be an additive map, such as a multiple of the phase. Then $\psi(y_j)$ is linear in the bits of $y_j$, so there is a matrix $F^{\psi}$ with $F_j^{\psi}\omega=\psi(y_j)$. Its row $j$ holds a real representative of $`\psi(2^{\tau}\mathbf{e}_a)`$ at the bit of weight $2^{\tau}$ in coordinate $a$ of $y_j$, and 0 at the bits of the other accumulators.

A step is *bad* for $\psi$ if some item has $\Vert\psi(x_i)\Vert\ge 1/3$ while every output has $\Vert\psi\Vert\le 1/96$. In a bad step, the pair $`(\omega,(\psi(x_i))_i)`$ fits $F^{\psi}$. Since $F^{\psi}$ is the same for every step, one key serves all the steps of a scheme, and the reduction never has to guess which step is bad.

A step cannot safely absorb more than $t$ items. If $r>t$, the $t\times r$ matrix of challenges for $\omega=0$ has a nonzero kernel vector $\gamma$ modulo 2, and then $(0,\gamma/2)$ fits. So a long list takes several steps.

### Doubling

Lemma 1 wants a defect of a third of a turn, and we get one by magnifying. Let $`0<|x|\le Q/2`$, and let $\alpha$ be the least of $1,2,4,\ldots$ with $\alpha|x|/Q\ge 1/3$. Then $`\alpha|x|/Q<2/3`$ and $`\alpha<Q`$. So $\Vert\alpha x/Q\Vert\ge 1/3$, while every $y$ with $|y|\le|x|/64$ has $\Vert\alpha y/Q\Vert\le 1/96$.

Thus if an item has a nonzero phase at least 64 times that of every output, the step is bad for one of $\lceil\log_2Q\rceil$ multiples of the phase. We call this argument *doubling* modulo $Q$.

## C. Theorem 1: halving the batch, with a polynomial modulus

For each wire of the circuit, the prover compresses that wire's values in all $k$ instances into one matrix, its *digest*. Under the trapdoor, an honest digest is a ciphertext in the style of [Gentry, Sahai and Waters](https://eprint.iacr.org/2013/340), and it encrypts the wire's value in the hidden instance $`i^{*}`$. Computing on these ciphertexts turns everything that must be checked into a list of *claim columns*, vectors whose phases should be small.

The prover could show that a column has a small phase by giving a short preimage of it, under a matrix that depends on $`i^{*}`$. But it does not know $`i^{*}`$, so it needs a preimage for each of the $k$ indices, and these are too many to send. Knowing them, however, is itself a batch of $k$ statements, or of $k/2$ if we take them in pairs. So the prover recurses. Before each halving, the hash shortens the list of columns, which keeps the statements from growing. When two instances remain, their preimages are sent in the clear.

### The string

Let $k=2^l$ with $l\ge 1$, and $q=2^L$ with $L$ even. For a dimension $n$, put $m=nL$, $m_A=m+\lambda$ and $m'=m_A+lm$. We require $m\ge 16$. The string holds matrices $`A\in\mathbb{Z}_q^{n\times m_A}`$ and $`B_1,\ldots,B_l\in\mathbb{Z}_q^{n\times m}`$, and one hash key with $D=n$ and $\ell=tm$. Each bit string $p$ of length $h\le l$ has its own matrix, with at most $m'$ columns:

```math
A_p=[A\mid B_1-p_1G\mid\ldots\mid B_h-p_hG].
```

$`\mathsf{TGen}(i^{*})`$ makes $`A_{i^{*}}`$ an LWE matrix $`[\bar{A};\,s^{\prime\top}\bar{A}+e^{\top}]`$, and keeps the trapdoor $s=(-s',1)$. For every prefix $p$ of $`i^{*}`$, the row $s^{\top}A_p$ is then a prefix of the noise $e^{\top}$. The phase of a column $c$ is $s^{\top}c$. A short $v$ with $c=A_pv$ is an *opening* of $c$ at $p$, and a column that opens at a prefix of $`i^{*}`$ has a small phase.

### Digests

The digest of bits $`(w_p)_{p\in\{0,1\}^h}`$ is computed up a binary tree. At the leaves put $C_p=w_pG$. For $p$ of length $`j-1<h`$, put

```math
C_p=C_{p0}+B_jG^{-1}(C_{p1}-C_{p0}).
```

For either bit $a$, this equals $`C_{pa}+(B_j-aG)G^{-1}(C_{p1}-C_{p0})`$. Following the path to any leaf $p$, we find that the root, which is the digest, satisfies

```math
C=w_pG+A_pV_p,
```

where $V_p$ is binary, and zero on the block of $A$. When $p$ is a prefix of $`i^{*}`$, this says that $s^{\top}C$ is $w_ps^{\top}G$ plus noise. The constant 1 has the digest $G$, and bit $j$ of the index has the digest $B_j$.

### Claim columns

The proof has levels $j=0,\ldots,l-1$, and level $j$ has one instance for each $`p\in\{0,1\}^{l-j}`$. At each level the prover sends one digest per wire. From these, both parties compute $M_j$ claim columns, each of which an honest prover can open at every $p$.

A malicious prover may send any matrix as a digest, so the first claims show that it behaves like one. Let $S_G\in\mathbb{Z}^{m\times m}$ be block diagonal, with $L\times L$ blocks that have 2 on the diagonal and $-1$ just below it, so that $GS_G=0$ modulo $q$. Let $`u_{\tau}`$ be the unit vector with $`Gu_{\tau}=2^{\tau}\mathbf{e}_n`$. Each digest $C$ that is sent gives two kinds of claim.

- **(W)** The columns of $CS_G$ and of $CG^{-1}(A)$. They say that $C$ is a well-formed encryption of a small integer.
- **(Bit)** The columns $`CG^{-1}(Cu_{\tau})-Cu_{\tau}`$, for $`\tau<L`$. They say that this integer equals its square.

Level 0 has the wires of a NAND circuit with $N$ wires and gates in all. The verifier computes the digests of the statement wires itself, and sets the output wire's digest to $G$. Three bits satisfy $\mathsf{c}=\neg(\mathsf{ab})$ exactly when $\mathsf{a}+\mathsf{b}+2\mathsf{c}-2$ is again a bit. So each gate adds the claims (Bit) for $`C_{\mathsf{a}}+C_{\mathsf{b}}+2C_{\mathsf{c}}-2G`$.

### Shortening the list

The claim columns of a level are divided into *chunks* of $t+Tr$ columns, of which only the last may be shorter. The first $t$ columns of a chunk are its accumulators. The rest form *blocks* $`Y\in\mathbb{Z}_q^{n\times r}`$, which at most $T$ steps absorb in sequence. Missing accumulators, and the last block, are padded with zeros. The order of the claims and their division are fixed with the string.

A chunk ends as a matrix $`C^{*}\in\mathbb{Z}_q^{n\times t}`$, in which each column is a sum of at most $1+Tr$ claim columns. Taking the same sums of openings gives a matrix $\Pi_p$. And if a block opens as $Y=A_pV$, the prover forms the *Gram matrix* $g_p=VV^{\top}$. Then, for every $p$,

```math
A_p\Pi_p=C^{*}\qquad\text{and}\qquad A_pg_pA_p^{\top}=YY^{\top}.
```

These equations are all that remains to be proved. A Gram matrix has at most $m^{\prime 2}$ entries however wide its block is, so wide blocks make it cheap.

### The next level

An instance $p$ of level $j+1$, of length $h$, proves these equations for the two instances $p0$ and $p1$ below it. Its wires are the bits of all the $`\Pi_{pa}`$ and $`g_{pa}`$, for $`a\in\{0,1\}`$. Each entry takes $b$ bits, and is written as $`\sum_{\tau<b}2^{\tau}(\text{bit})-2^{b-1}`$.

The equations are linear in these wires, so they need no gates. Let $\pi$ be an integer vector whose bits have the digests $`C_{x,\tau}`$, and let $U$ be a public matrix with columns $U_x$. The following column differs from $U\pi$ by one that opens, so at the hidden instance the two have nearly the same phase:

```math
\mathrm{Lin}(U)=\sum_{x,\tau}C_{x,\tau}G^{-1}(2^{\tau}U_x)-2^{b-1}\sum_xU_x.
```

The matrix that we need varies with the instance, but only linearly: $`A_{pa}=U-\sum_{i\le h}p_iG_i`$, where $`U=[A\mid B_1\mid\ldots\mid B_h\mid B_{h+1}-aG]`$, and $G_i$ is $G$ in the block of $B_i$ and zero elsewhere. Since $B_i$ is the digest of the bit $p_i$, the map $y\mapsto B_iG^{-1}(y)$ multiplies by $p_i$, again up to a column that opens.

We check the Gram equation one column at a time. For $y\le n$, let $U\boxtimes U'$ be the matrix whose column $(x,x')$ is $`U_xU'_{y,x'}`$, so that $`(U\boxtimes U')\,\mathrm{vec}(g)=UgU^{\prime\top}\mathbf{e}_y`$.

Extraction needs only the phases of an equation's two sides to agree, but it needs them to agree exactly. So each equation is claimed twice, multiplied by $\gamma=1$ and by $\gamma=\gamma_0=2^{L/2-1}$. A difference of phases that is small at both scales is zero. For both values of $a$ and of $\gamma$, level $j+1$ has these further claims.

- **(Lin)** For each column $`c^{*}`$ of a $`C^{*}`$, with $\pi$ the matching column of $`\Pi_{pa}`$, the column $`\mathrm{Lin}(\gamma U)-\sum_iB_iG^{-1}(\mathrm{Lin}(\gamma G_i))-\gamma c^{*}`$.
- **(Gram)** For each block $Y$ and each $y\le n$, with $`\pi=\mathrm{vec}(g_{pa})`$, the column

```math
\begin{aligned}&\mathrm{Lin}(\gamma U\boxtimes U)-\sum_iB_iG^{-1}\big(\mathrm{Lin}(\gamma G_i\boxtimes U+\gamma U\boxtimes G_i)\big)\\&\qquad+\sum_{i,i'}B_iG^{-1}\big(B_{i'}G^{-1}(\mathrm{Lin}(\gamma G_i\boxtimes G_{i'}))\big)-\gamma YY^{\top}\mathbf{e}_y.\end{aligned}
```

### The top level

Level $l-1$ has just the two instances $`a\in\{0,1\}`$. The prover sends their $\Pi_a$ and $g_a$ as $b$-bit integers, and the verifier checks that $`A_a\Pi_a=C^{*}`$ and $A_ag_aA_a^{\top}=YY^{\top}$. This is the verifier's only check.

The extractor decrypts the digests of level 0, reading each wire as $`\mathrm{top}(s^{\top}Cu_{L-1}/q)`$.

### Parameters and theorem

Blocks and chunks are made just long enough that the number of claim columns halves at each level, up to an additive term.

| Parameter | Role |
|-|-|
| $m''=m+m_A+L$ | Claim columns per digest sent |
| $\varpi=2bm''$ | Columns that one entry of $\Pi$ or $g$ costs at the next level |
| $r=4\varpi m^{\prime 2}$ | Columns per block |
| $t\ge 7(n'\log_2P+r\log_2(48r)+\lambda)$ | Accumulators, by the first standard set |
| $\mu=(\varpi m'+4)t$ | Columns that one $`C^{*}`$ costs at the next level |
| $T=\lceil 8\mu/r\rceil$ | Steps per chunk |
| $\bar{V}=4m^{\prime 2}bm$ | Bound on an honest opening of a claim column |
| $b\ge 2+\log_2\max((1+Tr)\bar{V},r\bar{V}^2)$ | Bits per entry of $\Pi$ and $g$ |
| $\beta_1=\beta m'2^b$ | Bound on the phases of a $`C^{*}`$ |
| $B_0=\beta m'2^{b/2}$ | Bound on the Euclidean norm of a block's phases |
| $\theta=\beta_1+T\sqrt{r}B_0$ | Bound on the phase of a claim column |
| $q>100(m^{\prime 2}bm\theta)^2$ and $q>12\beta(m+1)\theta^2$ | The modulus. The first bound implies the second if $\beta\le m'$ |

The extractor will need two coprime entries in the noise on $A$. Let $\delta_c$ be the probability that $m_A$ noise samples hold no coprime pair. One entry of $\pm 1$ is enough, so $\delta_c\le(1-\Pr[e=\pm 1])^{m_A}$, which is $2^{-\Omega(L\sqrt{n})}$ at $\varsigma_0=2\sqrt{n}$. Let $\varepsilon_U$ be the advantage against $\mathrm{LWE}(n-1,q,m')$.

**Theorem 1 (the direct argument).**

(a) The scheme is perfectly complete. The proof has at most $(2N+2l\mu/m'')nmL$ bits, and the string has $nm'L+t(tm+1)\lceil\log_2P\rceil+tr$ bits. All the parameters, including $q$, can be taken below fixed polynomials in $(\lambda,n,n',l,\beta)$ that do not depend on $N$. For $\lambda,n'\le n$ and $\beta\le m'$, the modulus is $q=\tilde{O}(\beta^2n^{26}l^{18})$. The prover runs in time $`k(N+1)\,\mathrm{poly}`$. The verifier runs in time $`(N+l)\,\mathrm{poly}`$, plus $`k|\mathsf{x}|\,\mathrm{poly}`$ to read statements of length $|\mathsf{x}|$ if the language is not an index language.

(b) Index hiding holds with $`\varepsilon_{\mathrm{hid}}=\varepsilon_U`$. Even against an adversary that holds $s$,

```math
\varepsilon_{\mathrm{ext}}\le L(t\varepsilon_H+2^{-\lambda})+2^{-\lambda}+\delta_c.
```

(c) Take $t=Lt_0$, where $t_0$ meets the table's bound on $t$, and let $\mathsf{TGen}$ also plant the hash key. Then extraction is statistical, with $`\varepsilon_{\mathrm{ext}}\le(L+1)2^{-\lambda}+\delta_c`$, and $`\varepsilon_{\mathrm{hid}}\le\varepsilon_U+t\varepsilon_H`$.

### Completeness and size

*Proof of (a).* We first open every claim. If $C=wG+A_pV$, then $CS_G=A_pVS_G$ and $CG^{-1}(A)=wA+A_pVG^{-1}(A)$, which opens (W). For (Bit),

```math
CG^{-1}(Cu)-Cu=w(w-1)Gu+A_p\big[(w-1)Vu+VG^{-1}(Cu)\big],
```

and the first term vanishes because $w$ is a bit. This covers gates too, where $w=\mathsf{a}+\mathsf{b}+2\mathsf{c}-2$ and $|V|\le 4$. All these openings have entries of size at most $4m+4$.

Next, $\mathrm{Lin}(U)=U\pi+A_pv$, where $|v|$ is at most $bm$ times the number of nonzero columns of $U$. Also $B_iG^{-1}(y)=p_iy+(B_i-p_iG)G^{-1}(y)$. So a (Lin) column is $`\gamma(A_{pa}\pi-c^{*})+A_pv=A_pv`$, with $|v|\le 2m'bm+1$. Expanding $`A_{pa}gA_{pa}^{\top}`$ bilinearly, a (Gram) column is $`\gamma(A_{pa}gA_{pa}^{\top}-YY^{\top})\mathbf{e}_y+A_pv=A_pv`$, with

```math
|v|\le(m^{\prime 2}+2lmm'+l^2m^2)bm+2l+1\le\bar{V},
```

since $m^{\prime 2}-l^2m^2\ge 2l+1$. Hence $|\Pi|\le(1+Tr)\bar{V}$ and $|g|\le r\bar{V}^2$, and both fit in $b$ bits.

Now we count. Level $j$ has at most $1+M_j/(8\mu)$ chunks, and since $t\ge r$ it has at most $M_j/r$ blocks. An entry of $\Pi$ or $g$ costs $2b$ wires over both values of $a$, and so $\varpi$ columns. With the claims (Lin) and (Gram), a chunk's $`C^{*}`$ costs $\mu$ columns and a block costs $\varpi m^{\prime 2}+4n$. Using $r\ge 32n$,

```math
M_{j+1}\le\mu+\frac{M_j}8+\frac{M_j}4+\frac{M_j}8=\mu+\frac{M_j}2.
```

So $M_j\le 2^{-j}M_0+2\mu(1-2^{-j})$, where $M_0\le Nm''$. Level $j$ sends at most $M_j/m''$ digests of $nmL$ bits each. The final openings take at most $M_l/m''$ bits, with $M_l$ defined by the same count. The sum of the $M_j$ over $j\le l$ is at most $2M_0+2l\mu$, which gives the size of the proof. Level $j$ takes the prover time $`2^{l-j}M_j\,\mathrm{poly}`$.

The conditions on the parameters are circular, but they depend on one another only through logarithms. Put $y=\lambda nn'l\beta$, and try $b,L,\log_2P\le c\log_2y$ for a constant $c$. Once $c\log_2y\le y$, we have $m',r,t,\mu,T,\bar{V}\le y^{c_0}$, with $c_0$ independent of $c$. The conditions on $b$, $P$ and $L$ then ask for $O(c_0\log_2y)$ bits, so they can be met when $c$ is large enough. For $\lambda,n'\le n$ we have, up to logarithmic factors, $m\sim n$ and $m'\sim ln$, then $t\sim r\sim\bar{V}\sim mm^{\prime 2}$, $2^b\sim m^3m^{\prime 6}$ and $\theta\sim\beta m^3m^{\prime 7}$. So if $\beta\le m'$, then $q\sim\beta^2m^8m^{\prime 18}$. ∎

### Hiding and extraction

*Proof of (b) and (c).* Index hiding in (b) is one use of LWE, since each $B_j$ is a block of the LWE matrix plus $`i_j^{*}G`$. In (c), the key is planted for the maps $`\psi_{\tau}(c)=2^{\tau}s^{\top}c/q`$, where $`\tau<L`$. There we first replace the key by a uniform one, knowing $s$, by Lemma 2(b).

For extraction we exclude three events, after which the argument is deterministic.

- **(E1)** Some step is bad for some $`\psi_{\tau}`$. In (b), Lemma 2(a) with $\sigma=(s,A,B_j)$ bounds its probability. In (c), Lemma 2(b) excludes it for all proofs at once.
- **(E2)** The noise $e_A$ on $A$ has no coprime pair. This has probability $\delta_c$.
- **(E3)** Some $`z\in\mathbb{Z}_q^n`$ that is not a multiple of $s$ has $`|z^{\top}A|<q/4`$.

To bound (E3), write $z=(z',\nu)$ and $y=z'+\nu s'\ne 0$. Then $`z^{\top}A=y^{\top}\bar{A}_0+\nu e_A^{\top}`$, where $`\bar{A}_0`$ is $A$ without its last row. For fixed $(y,\nu)$, the entries of $`y^{\top}\bar{A}_0`$ are independent and uniform on a nonzero subgroup of $`\mathbb{Z}_{2^L}`$. That subgroup contains $q/2$, and at most one of $x$ and $x+q/2$ is smaller than $q/4$. So (E3) has probability at most $q^n2^{-m_A}=2^{-\lambda}$.

We now descend from the top. Let $H_j$ be the statement that, at level $j$, every $`C^{*}`$ has phases of size at most $\beta_1$, and every block has $s^{\top}YY^{\top}s\equiv\gamma_Y$ for some $|\gamma_Y|\le B_0^2$. The verifier's check for $`a=i_1^{*}`$ gives $`s^{\top}C^{*}=e^{\top}\Pi`$ and $s^{\top}YY^{\top}s=e^{\top}ge$, so $`H_{l-1}`$ holds. Assume $H_j$.

*All claim columns have small phases.* Let $\varphi\in\mathbb{Z}^r$ be the centered phases of a block, so that $`|\varphi|_2^2\equiv\gamma_Y\pmod q`$. If $`|\varphi|_2^2<q-B_0^2`$, the two sides differ by less than $q$, so they are equal and $`|\varphi|_2\le B_0`$. Otherwise we call the block *long*. It then has an entry

```math
|\varphi_i|\ge\sqrt{(q-B_0^2)/r}\ge 64\theta,
```

where the last step uses $r\le 16bm^{\prime 3}$, $B_0\le\theta$ and $m'bm^2\ge 2^{10}$. This is the gap that the Gram matrices buy.

A block that is not long changes an accumulator's phase by at most $`|\varphi|_1\le\sqrt{r}B_0`$. Suppose that a chunk has a long block, and consider the step that absorbs the last one. Working back from $`C^{*}`$, the outputs of that step have phases at most $\beta_1+T\sqrt{r}B_0=\theta$. By doubling, the step is bad. So no block is long, and every claim column of level $j$ has phase at most $\theta$.

*By (W), each digest encrypts a small integer.* Let $\rho^{\top}$ be an integer representative of $s^{\top}C$. The columns of $CS_G$ give $\rho^{\top}S_G=\epsilon^{\top}+qy^{\top}$, with $y$ integral and $|\epsilon|\le\theta$. Within a block, $S_G^{-1}$ has the entries $2^{-(i-i'+1)}$ for $i\ge i'$. So its columns sum to less than 1, and $qS_G^{-1}$ is integral. The integer row $y^{\top}qS_G^{-1}$ is killed by $S_G$ modulo $q$, so each of its entries is twice the one before it in its block, and it equals $z^{\top}G$ for some $z$. Thus $s^{\top}C=z^{\top}G+\epsilon^{\prime\top}$ with $|\epsilon'|\le\theta$.

The columns of $CG^{-1}(A)$ now give $|z^{\top}A|\le\theta'$, where $`\theta'=(m+1)\theta<q/4`$. Since (E3) is excluded, $z=\nu s$ for some $\nu$, and $|\nu e_A|\le\theta'$. Take coprime entries $`e_x,e_{x'}`$ of $e_A$, and integers $|u|,|u'|\le\beta$ with $`ue_x+u'e_{x'}=1`$. Multiplying by $\nu$ shows that $|\nu|\le 2\beta\theta'$.

*By (Bit), that integer is a bit.* Suppose that $s^{\top}C=\nu s^{\top}G+\epsilon^{\prime\top}$ with $|\epsilon'|\le\theta_0$. For a wire we have $\theta_0=\theta$ and $|\nu|\le 2\beta(m+1)\theta$. Once the wires are known to be bits, a gate has $\theta_0=4\theta$ and $|\nu|\le 2$. The claim for $\tau$ has the phase $`2^{\tau}(\nu^2-\nu)+(\nu-1)\epsilon^{\prime\top}u_{\tau}+\epsilon^{\prime\top}G^{-1}(Cu_{\tau})`$. So in both cases, by the bounds on $q$, every $\tau$ has

```math
|2^{\tau}(\nu^2-\nu)|\le\theta+(|\nu|+1+m)\theta_0<q/4.
```

If $\nu^2-\nu$ had 2-adic valuation $`v<L`$, the left side would be $q/2$ at $\tau=L-1-v$. So $2^L$ divides $\nu(\nu-1)$, and $`\nu\in\{0,1\}`$.

The digests that the verifier computes encrypt their bits at $`i^{*}`$, with noise at most $\beta m'\le\theta$. So if $j=0$, the decrypted bits agree with $`\mathsf{x}_{i^{*}}`$, satisfy every gate and give the output 1. They are what $\mathsf{Ext}$ returns, and they form a witness.

*By (Lin) and (Gram), $`H_{j-1}`$ holds if $j\ge 1$.* Let $p$ and $pa$ be prefixes of $`i^{*}`$, and assemble $\pi$ from the decrypted bits, so that $|\pi|\le 2^{b-1}$. Then $s^{\top}\mathrm{Lin}(U)$ equals $s^{\top}U\pi$ up to an error of $bm\theta$ per nonzero column of $U$, and $s^{\top}B_iG^{-1}(y)$ equals $p_is^{\top}y$ up to $\beta m$. Let $\Delta$ be the error in an equation, either $`s^{\top}(A_{pa}\pi-c^{*})`$ or $`s^{\top}(A_{pa}gA_{pa}^{\top}-YY^{\top})\mathbf{e}_y`$. For both values of $\gamma$,

```math
|\gamma\Delta|\le 4m^{\prime 2}bm\theta+(l+2l^2)\beta m+\theta\le E,\qquad\text{where }E=5m^{\prime 2}bm\theta.
```

Since $q>4E^2$, we have $`E<\gamma_0=\sqrt{q}/2`$. The case $\gamma=1$ gives $|\Delta|\le E$, so $`\gamma_0|\Delta|<q/4`$ does not wrap around. The other case then gives $`\gamma_0|\Delta|\le E<\gamma_0`$, which forces $\Delta=0$.

Hence $`s^{\top}c^{*}=e^{\top}\pi`$ exactly. The Gram equation also holds exactly after multiplication by $s^{\top}$ on the left, so we may multiply it by $s$ on the right, and $s^{\top}YY^{\top}s=e^{\top}ge$. This is $`H_{j-1}`$, with the same bounds as $H_j$. No slack is carried from one level to the next. ∎

### Remarks

**One string for every size.** All the bounds are monotone in $l$. So a string made for $l=\lambda$ serves every $N$ and every $k=2^{l'}\le 2^{\lambda}$, through $`B_1,\ldots,B_{l'}`$. The factor $l^{18}$ in the modulus then becomes $\lambda^{18}$. Other values of $k$ are padded to a power of 2, and an index language accepts every $i\ge k$.

The adversary may choose $l'$ after the string. Extraction is then at the prefix of $`i^{*}`$ of length $l'$, with the same bounds, since (E1) to (E3) do not depend on $l'$. If the adversary also chooses where the false statement goes, a uniform $`i^{*}`$ has that index as its prefix with probability $2^{-l'}$, so the factor $k$ of Section A is the largest $2^{l'}$ that the verifier allows. For an index language, the verifier can check $2^{\lambda}$ statements in polynomial time, and at that size the bound says nothing, since $`\varepsilon_{\mathrm{ext}}`$ contains $(L+1)2^{-\lambda}$. So the bound for adaptive placement needs a cap on $k$, with every error term small against the inverse of the cap.

**Hash bits that are all zero.** A list of accumulators whose hash bits are all 0 is left unchanged by every step. If the first $t$ columns of a chunk were such a list, its blocks would never enter the sums and would meet only their Gram checks, whatever the statement. In an accepted proof, skipping a long block in this way gives a bad step, so $`\varepsilon_{\mathrm{ext}}`$ already counts it.

**Lanes.** The blocks are very wide, and $t\ge r$, so the key dominates the string and $t$ dominates the loss. A small key can do the same work if we use it on many narrow *lanes* side by side.

Take a key with the second standard set $(t',r')$, where $\lambda'=\lambda$, $\ell=t'm$ and $r'\le 4\varpi m^{\prime 2}$. Let $\Lambda=\lceil 4\varpi m^{\prime 2}/r'\rceil$, $r=\Lambda r'\le 8\varpi m^{\prime 2}$ and $t=\Lambda t'$. Divide each block into $\Lambda$ lanes of $r'$ columns, and the accumulators into $\Lambda$ lists of $t'$. Lane $i$ enters list $i$ by a step under the one key. There is still one Gram matrix per block, and $r'$ replaces $r$ in $1+Tr$ and in $\theta$. Then (a) and (b) hold, with $(t',r')$ in place of $(t,r)$ in the size of the key and in the loss.

For (c), use $L$ independent keys, with key $\tau$ planted at $`F^{\psi_{\tau}}`$. Each key has its own $\Lambda$ lists, so that $t=L\Lambda t'$, and each absorbs every block. Then $`\varepsilon_{\mathrm{hid}}\le\varepsilon_U+Lt'\varepsilon_H`$.

*Proof.* The counts use only $t\ge r\ge\max(4\varpi m^{\prime 2},32n)$. A long block still has an entry of size at least $64\theta$, now because $r\le 32bm^{\prime 3}$ and $m'bm^2\ge 2^{11}$. A block that is not long changes an accumulator's phase by at most $\sqrt{r'}B_0$. So take the last long block, the lane that holds its large entry, and the $2^{\tau}$ given by doubling. That lane's step, under key $\tau$ in (c), is bad for $`\psi_{\tau}`$. The matrix $`F^{\psi_{\tau}}`$ is the same for every lane. ∎

**A limit of statistical extraction.** Computational arguments can have verifiers much faster than the computation that they check, and one might hope for that in (c). But suppose that a scheme is complete for every string, and has a statistical error below 1. Then there is one string under which $\mathsf{x}$ is true exactly when some proof for $(\mathsf{x},\ldots,\mathsf{x})$ is accepted. So the language has nondeterministic circuits of the verifier's size. If the verifier were polynomial in $\lambda$, the witness length and the size of a machine that runs for time $2^{\lambda}$, this would put EXP in NP/poly.

## D. Theorem 2: the flat argument, with four matrix checks

If sublinear proofs are enough, there is no need to recurse. Put the $k$ witnesses in the rows of a matrix, and multiply it by an $n\times k$ matrix $A$. Under the trapdoor, the product encrypts row $i$. The prover sums its columns into a few accumulators, and sends short preimages of those, with Gram matrices as before. The Gram matrices now do a second job: they give $\sum w^2$ for the hidden witness, and an integer vector with $\sum w^2=\sum w$ consists of bits.

### The relation

A witness is a vector $`w\in\{0,1\}^N`$ with $\Lambda w=\mathsf{x}$ over $\mathbb{Z}$. The rows of $\Lambda$ have 1-norm at most $\bar{l}$, and $|\mathsf{x}|\le\bar{l}$. A NAND gate is the constraint $\mathsf{a}+\mathsf{b}+2\mathsf{c}-\mathsf{d}=2$, with one further bit $\mathsf{d}$, so $\bar{l}=5$ covers circuits. Let $X$ be the matrix whose row $i$ is $`\mathsf{x}_i`$.

Write $N=(t+T)\nu$, and divide the $k\times N$ matrix of witnesses into $k\times\nu$ blocks. The *top* blocks $w^{(1)},\ldots,w^{(t)}$ will start the accumulators, and the *bottom* blocks $w^{(t+1)},\ldots,w^{(t+T)}$ will be absorbed one per step.

### The scheme

The string is a matrix $`A\in\mathbb{Z}_q^{n\times k}`$ and a hash key as in Lemma 1(b), with $\ell=t\nu n\lceil\log_2q\rceil$. The prover computes $W_j=Aw^{(j)}$ for every block. The accumulators start as $U_h^0=W_h$ for $h\le t$. For $j=1,\ldots,T$, it hashes the bits of $U^{j-1}$ to get $`c_{j1},\ldots,c_{jt}`$, and sets $`U_h^j=U_h^{j-1}+c_{jh}W_{t+j}`$. The proof consists of $`W=[W_1\ldots W_{t+T}]`$, the openings $Z_h$, and the Gram matrices $g_0,\ldots,g_T$:

```math
Z_h=w^{(h)}+\sum_jc_{jh}w^{(t+j)},\qquad g_j=w^{(t+j)}w^{(t+j)\top},\qquad g_0=\sum_{h\le t}w^{(h)}w^{(h)\top}.
```

The verifier checks the norms of $\Lambda$ and of all the rows of $X$, and recomputes the accumulators. It then makes four checks, with the equations taken modulo $q$.

- **(V1)** The final accumulators open: $U_h^T=AZ_h$ and $|Z_h|\le T+1$.
- **(V2)** The Gram matrices are right: $`W_{t+j}W_{t+j}^{\top}=Ag_jA^{\top}`$, where $g_j$ has entries in $[0,\nu]$, and $`\sum_{h\le t}W_hW_h^{\top}=Ag_0A^{\top}`$, where $g_0$ has entries in $[0,t\nu]$.
- **(V3)** Each witness's sum equals its sum of squares: $W\mathbf{1}=Ay$, where $`y=\sum_{j\ge 0}\mathrm{diag}(g_j)`$.
- **(V4)** The relation holds: $W\Lambda^{\top}=AX$.

The trapdoor puts the hidden witness in the low digit of the phase, to a base $p$ that is coprime to $q$. $\mathsf{TGen}(i)$ sets $`A=[\bar{A};\,s^{\prime\top}\bar{A}+\kappa^{\top}]`$ with $`\kappa=\mathbf{e}_i+pe`$, and keeps $s=(-s',1)$. So $s^{\top}A=\kappa^{\top}$, which is $`\mathbf{e}_i^{\top}`$ modulo $p$. The extractor computes the phases $\varphi=s^{\top}W$, centered modulo $q$, and returns $`w^{*}`$, which is $\varphi$ centered modulo $p$.

### Parameters and theorem

Let $`0<\eta\le 1/24`$. Put $k_1=1+pk\beta$, which bounds $`|\kappa|_1`$, and $B=k_1\sqrt{\nu}$, which bounds the Euclidean norm of an honest block's phases. The proof will bound an accumulator's phases by $D_q=k_1(T+1)+TB$, and their low digits by $D_p=T+1+T\sqrt{\nu}$. We require three conditions on the moduli.

- **(C1)** $p\ge\nu(2D_p/\eta)^2$ and $p>t\nu D_p^2+2N+2\bar{l}$.
- **(C2)** $q-B^2\ge\nu(2D_q/\eta)^2$ and $q>t\nu(D_q^2+k_1^2)+(N+\bar{l})(D_q+k_1)$.
- **(C3)** $P\eta\ge 3\ell(\beta+1)$.

Put $\Pi_0=\lceil\log_2q\rceil+\lceil\log_2p\rceil$, and let $\delta'(t)=2P^{n'}(2/3+2\eta)^t$ be the bound of Lemma 1(b).

**Theorem 2 (the flat argument).**

(a) The scheme is perfectly complete, $`\varepsilon_{\mathrm{hid}}`$ is the advantage against $\mathrm{LWE}(n-1,q,k)$, and $`\varepsilon_{\mathrm{ext}}\le\nu\Pi_0(t\varepsilon_H+\delta'(t))`$. The number of bits in the proof is

```math
Nn\lceil\log_2q\rceil+(T+1)k^2\lceil\log_2(t\nu+1)\rceil+kt\nu\lceil\log_2(2T+3)\rceil.
```

(b) For $k_0$ circuits of size $N_0$, the proof and the string have size $k_0^{3/4}\mathrm{poly}(\lambda,N_0,\log_2k_0)$, and for index languages so does the verifier. The moduli $q$ and $P$ are polynomial in $(\lambda,N_0,k_0)$. So at a fixed dimension, this needs LWE at every polynomial ratio of modulus to noise.

(c) Suppose that each column $a\le\nu$ gets its own bits $`c_{j,a}`$, hashed from column $a$ of $U^{j-1}$, so that $\ell=tn\lceil\log_2q\rceil$. Then the factor $\nu$ drops out of $`\varepsilon_{\mathrm{ext}}`$. If also $t=\Pi_0t_0$ and the key is planted, extraction is statistical with error $\Pi_0\delta'(t_0)$, and $`\varepsilon_{\mathrm{hid}}`$ grows by $t\varepsilon_H$.

*Proof.* Completeness holds because each check is an identity over the integers, multiplied by $A$; for (V3) the identity is $w^2=w$. For index hiding, map the last row $b$ of an LWE instance to $`pb+\mathbf{e}_i`$. Multiplication by $p$ permutes $`\mathbb{Z}_q`$, so a uniform row stays uniform.

For extraction, assume that the verifier accepts, and let $\varphi_j$ and $`w_j^{*}`$ be block $j$ of $\varphi$ and of $`w^{*}`$. We use the gap that a Gram matrix gives twice, first modulo $q$ and then modulo $p$.

*(1) A long block modulo $q$ gives a fitting pair.* By (V2), $`|\varphi_{t+j}|_2^2\equiv\kappa^{\top}g_j\kappa\pmod q`$, and the right side has size at most $B^2$. If $`|\varphi_{t+j}|_2^2<q-B^2`$, the two sides differ by less than $q$ and are equal. Otherwise call the block *$`q`$-long*. By (C2), it then has an entry $v$, in some column $a$, with $|v|\ge 2D_q/\eta$.

Let $j$ be the last $q$-long block, and let $u_h$ be the phase of column $a$ of $U_h^{j-1}$. By (V1), $`u_h+c_{jh}v`$ is $`(\kappa^{\top}Z_h)_a`$ minus entries of later blocks, each of size at most $B$. So its size is at most $D_q$. Take $\alpha$ by doubling $v$ modulo $q$, so that $\alpha D_q/q\le\eta/3$. Then the bits of $U^{j-1}$, with $\delta=\alpha v/q$, fit $F^{\psi}$ for $`\psi(U)=\alpha(s^{\top}U)_a/q`$.

*(2) So does a long block modulo $p$.* Suppose that no block is $q$-long. Then the phases of all the $U_h^j$ have size at most $`D_q<q/2`$, so (V1), multiplied by $s^{\top}$, holds over $\mathbb{Z}$. In (V2), (V3) and (V4), the two sides of the equation on phases differ by at most $t\nu(D_q^2+k_1^2)$, by $N(D_q+k_1)$ since $|y|\le N$, and by $\bar{l}(D_q+k_1)$. All three are below $q$, so these equations also hold over $\mathbb{Z}$. We may therefore reduce them modulo $p$, where $`\kappa\equiv\mathbf{e}_i`$ and $`\varphi\equiv w^{*}`$.

Now $`|w_{t+j}^{*}|_2^2\equiv g_j[i,i]\pmod p`$, and $g_j[i,i]\in[0,\nu]$. So either the two are equal, or $`|w_{t+j}^{*}|_2^2\ge p`$ and we call the block *$`p`$-long*. By (C1), it then has an entry $v$ with $|v|\ge 2D_p/\eta$. For the last $p$-long block, with $a$ and $u_h$ as before, $`u_h+c_{jh}v`$ has size at most $D_p$ modulo $p$.

Take $\alpha$ by doubling $v$ modulo $p$. Reduction modulo $p$ is not an additive map on $`\mathbb{Z}_q`$, but on small phases we can approximate it by one. Put $`\psi(U)=\lfloor\alpha q/p\rceil(s^{\top}U)_a/q`$. Since $|u_h|\le D_q$, the value $\psi(U_h^{j-1})$ is within $D_q/(2q)\le\eta/8$ of $\alpha u_h/p$. So the pair with $\delta=\alpha v/p$ fits $F^{\psi}$, with an error of at most $\eta/3+\eta/8\le\eta/2$.

*(3) With no long block, $`w^{*}`$ is a witness.* The entries of the top blocks of $`w^{*}`$ have size at most $D_p$. So $`\sum_{h\le t}|w_h^{*}|_2^2`$ and $g_0[i,i]$ both lie in $[0,t\nu D_p^2]$, and being congruent modulo $p$ they are equal. Summing over all blocks, $`\sum w^{*2}=y_i\le N`$. Next, (V3) gives $`\sum w^{*}\equiv y_i\pmod p`$. This too is an equality, because $`|\sum w^{*}|\le\sum w^{*2}\le N`$ and $`2N<p`$. So $`\sum w^{*}(w^{*}-1)=0`$. No term of this sum is negative, so $`w^{*}`$ is binary. Finally, (V4) and $`2\bar{l}<p`$ give $`\Lambda w^{*}=\mathsf{x}_i`$.

The fitting pairs in (1) and (2) can be computed from $s$, and they use at most $\nu\Pi_0$ maps $\psi$, one for each column and multiplier. Lemma 2(a), with the bound of Lemma 1(b) in place of $\delta_H$, gives (a).

For (c), steps (1) and (2) read only column $a$, and step (3) uses only that the challenges are bits. So the same maps serve every column. Apply Lemma 2(a), or Lemma 2(b) for the statistical form.

For (b), gather the circuits into $k=k_0^{1/4}$ groups, and treat each group as one statement with $N=O(N_0k_0^{3/4})$. Take $T=k_0^{1/4}$, so that $\nu=O(N_0k_0^{1/2})$, and $t=O(n'\log_2P+\lambda)$. The three terms of the proof's size then obey the bound. So do the key's $t\ell\log_2P$ bits, and the verifier's $Tt\ell+tnN+n^2N+Tnk(k+n)+tnk\nu$ operations. In an index language, each column of $X$ is constant or is one bit of the group's number, so $AX$ has only $O(\log_2k_0)$ distinct columns to compute. ∎

The Lean file [FlatBatch.lean](../../lean/short-proofs/coinless-lwe-batching/FlatBatch.lean) proves completeness and the bound on $`\varepsilon_{\mathrm{ext}}`$ in (a), under the names `complete` and `extraction_of_lwe`. The verifier formalized there bounds the off-diagonal Gram entries only in absolute value, and therefore accepts every proof that ours accepts. So the extraction bound covers our verifier, and completeness leaves out only that those entries are nonnegative, which holds for sums of products of bits. The extraction theorem fixes $A$ and its trapdoor, and assumes that each explicit reduction, one per map $\psi$ and per row of the key, has advantage at most $\varepsilon_H$ against LWE. Running time is not modeled. Index hiding, the sizes, and parts (b) and (c) are argued on paper.

The same file proves that (C1) to (C3) hold at the parameters of this theorem's row in Section J, for every output of $\mathsf{TGen}$, and that $\nu\Pi_0\delta'(t)\le 2^{-128}$ there. It also shows that soundness depends on the hash: with all challenges set to zero, the verifier accepts a proof of false statements for every matrix $A$, including at the sizes of that row.

All the sizes above are fixed with the string. The matrices $g_j$ and $Z_h$ leak information about the witnesses, and the proofs are easy to maul. A proof for $(\Lambda,X)$ is also one for any $(M\Lambda,XM^{\top})$ that passes the norm checks. In form (c), anyone can permute the columns, or add proofs whose column supports are disjoint. None of this affects extraction, which already lets the adversary choose $\Lambda$.

## E. Labels and folds

Theorems 3 to 5 do without Gram matrices, so they need another way to check products. They use multiplication tables. Let two values $x$ and $x'$ head both the rows and the columns of a table, and write them again on its diagonal:

```math
\begin{array}{c|cc}&x&x'\\\hline x&x&y\\x'&y'&x'\end{array}
```

The prover fills in $y$ and $y'$. If every entry is the product of its two headings, then $x^2=x$ and $x^{\prime 2}=x'$, and modulo 4 only bits do that. Now add one column to the other, heading included, and then one row to the other. A correct table stays correct, and what remains is the single claim $(x+x')^2=x+y+y'+x'$.

A fixed sum like this one would let errors cancel. So the schemes keep $t$ rows and $t$ columns, and the hash chooses which of the others to add to each. There is a price. Every step loosens the bound on the phases by a factor, and with no Gram check these factors multiply. The modulus grows exponentially with the number of steps taken in sequence.

### Labels

The tables hold ciphertexts, which we call labels. Let $q=q_1q_2$, where $q_1$ and $q_2$ are powers of 2. A *label* is a vector $`X\in\mathbb{Z}_q^{n_1+1}`$, and its phase under a secret $s$ is $\varphi(X)=\langle(-s,1),X\rangle$. We read the phase as two digits, with noise in the low one and a message in the high one. The label is *$`B`$-good* if

```math
\varphi(X)=a+q_1z\quad\text{for integers }|a|,|z|\le B,
```

and its *value* is then $\mathrm{val}(X)=z\bmod 4$. Bounds add under sums and differences of labels, and values are additive as long as the bounds total less than $q_1/2$. All our bounds are integers no larger than some $`B^{*}`$, and we require $`q_1\ge 2^{13}B^{*}`$ and $`q_2\ge 2^9B^{*}`$, so a good label's digits are unique.

Doubling can magnify a defect in either digit.

**Lemma 3 (magnifying a label's defect).** If $X$ is not $64B$-good, then some power of two $`\alpha<q`$ has $\Vert\alpha\varphi(X)/q\Vert\ge 1/3$, while $\Vert\alpha\varphi(Y)/q\Vert\le 1/96$ for every $B$-good $Y$.

*Proof.* Write $\varphi(X)=a+q_1z$, with $a$ centered modulo $q_1$ and $z$ modulo $q_2$. If $|a|>64B$, get $\alpha'$ by doubling $a$ modulo $q_1$, and take $\alpha=q_2\alpha'$. This erases the high digit of every label, and leaves $\alpha\varphi/q=\alpha'a/q_1$ on the circle.

Otherwise $|z|\ge 64B+1$, and the centered phase has size at least $(64B+1)q_1-64B\ge 64B(q_1+1)$. Indeed, nothing wraps around if $`|z|<q_2/2`$, and if $|z|=q_2/2$ the size is $q/2-|a|$. A $B$-good $Y$ has $|\varphi(Y)|\le B(q_1+1)$, so we can double modulo $q$. ∎

### Folds

A *fold* is a run of $T$ steps that absorbs a list of items, $r$ at a time, under a key with the second standard set. Each accumulator or item is a tuple $x$ of labels $x[0],\ldots,x[S-1]$, one per *slot*. Tuples and lists are padded with zeros, so that one $S$ serves all the folds of a scheme.

We use two kinds of additive map. The first catches a label that is not good. The second catches a slot whose value is not $`a^{*}`$ times that of slot 0.

```math
\begin{aligned}\psi(x)&=\alpha\,\varphi(x[\sigma])/q&&\text{for powers of two }\alpha<q,\\\psi(x)&=\alpha\,\big(a^{*}\varphi(x[0])-\varphi(x[\sigma])\big)/(4q_1)&&\text{for }\alpha\in\{1,2\}\text{ and }a^{*}\in\{0,1,2,3\}.\end{aligned}
```

Over all slots $\sigma$ there are $\Pi=S(\log_2q+8)$ maps, and each depends only on $s$. We call a step bad if it is bad for any of them. A fold's slack is $f=(1+64r)^T$.

**Lemma 4 (going back through a fold).** Suppose that no step of a fold is bad, and that $`fB\le B^{*}`$.

(a) If the outputs are $B$-good in slot $\sigma$, then all the accumulators and items are $fB$-good in that slot.

(b) Let the outputs be $B$-good in slots 0 and $\sigma$. If the defect $`\mathrm{def}(x)=a^{*}\mathrm{val}(x[0])-\mathrm{val}(x[\sigma])`$ vanishes modulo 4 on all the outputs, then it vanishes on all the accumulators and items.

*Proof.* Go backward through the steps.

(a) Let a step have $B'$-good outputs. By Lemma 3, an item that is not $64B'$-good would make it bad. An incoming accumulator is an output minus at most $r$ items, so it is $(1+64r)B'$-good.

(b) By (a), both slots are $`B^{*}`$-good throughout. So the second map equals $`\alpha\,\mathrm{def}/4`$, up to an error of $`2B^{*}/q_1<1/96`$. If an item had a nonzero defect, the $\alpha$ with $`\alpha\,\mathrm{def}\equiv 2\pmod 4`$ would make the step bad. The incoming accumulators follow by additivity. ∎

### Matrix merges

A *table* of side $t'$ has row labels $`\rho_1,\ldots,\rho_{t'}`$, column labels $`\varsigma_1,\ldots,\varsigma_{t'}`$, and a label $`\epsilon_{ji}`$ in each entry. A table of good labels is *correct* if $`\mathrm{val}(\rho_j)\mathrm{val}(\varsigma_i)=\mathrm{val}(\epsilon_{ji})`$ modulo 4, for all $j$ and $i$. A *matrix merge* shrinks a table of side $t'>t$ to side $t$, in two folds. In each, the first $t$ tuples are the accumulators and the rest are the items.

1. The *column fold* takes the tuples $`(\varsigma_i;\epsilon_{1i},\ldots,\epsilon_{t'i})`$, and outputs $`(b_i;\epsilon'_{1i},\ldots,\epsilon'_{t'i})`$ for $i\le t$.
2. The *row fold* takes the tuples $`(\rho_j;\epsilon'_{j1},\ldots,\epsilon'_{jt})`$, and outputs $`(a_j;c_{j1},\ldots,c_{jt})`$ for $j\le t$.

The new table is $(a,b,c)$. An honest label is a linear function of an integer vector, and the prover applies the same challenges to these vectors. Write $\circ$ for the coordinatewise product. Since it is bilinear, both folds preserve the equation $\text{entry}=\text{row}\circ\text{column}$ modulo 4.

**Lemma 5 (going back through a matrix merge).** Suppose that no step is bad, that the new table's labels are $B$-good, and that $`f^2B\le B^{*}`$. Then the old table's labels are $f^2B$-good. If the new table is correct, so is the old one. If all $\mathrm{val}(a_j)=0$, then all $\mathrm{val}(\rho_j)=0$.

*Proof.* By Lemma 4(a) for the row fold, the $\rho_j$ and $`\epsilon'_{ji}`$ are $fB$-good. Thus all the outputs of the column fold are $fB$-good, and Lemma 4(a) applies again.

A product is linear once we fix one of its factors. Lemma 4(b) for the row fold, in slot $i$ with $`a^{*}=\mathrm{val}(b_i)`$, gives $`\mathrm{val}(\epsilon'_{ji})=\mathrm{val}(\rho_j)\mathrm{val}(b_i)`$ for all $j\le t'$. Then Lemma 4(b) for the column fold, in slot $j$ with $`a^{*}=\mathrm{val}(\rho_j)`$, shows that the old table is correct. The last claim is Lemma 4(b) for the row fold, with $`a^{*}=0`$ and $\sigma=0$. ∎

### Selectors

The last tool lets anyone combine two vectors into one that, under the trapdoor, stands for just one of them. Let $m=n_2\log_2q_2$, take a second secret $`\tilde{s}=(-s_0,1)\in\mathbb{Z}_{q_2}^{n_2}`$, and put $v^{\top}=\tilde{s}^{\top}G$ and $\Delta=q_2/4$. Let $u$ be the unit vector with $`Gu=\Delta\mathbf{e}_{n_2}`$, so that $\langle v,u\rangle=\Delta$.

A *selector* is a matrix $`C\in\mathbb{Z}_{q_2}^{n_2\times m}`$. It *encrypts* the bit $\chi$ with noise $\beta'$ if $\tilde{s}^{\top}C=\chi v^{\top}+\phi^{\top}$ and $|\phi|\le\beta'$. An LWE matrix plus $\chi G$ does so with $\beta'=\beta$.

Put $D_1=G^{-1}(C)$ and $D_0=I-D_1$. The rows of both have 1-norm at most $m$. Since $v^{\top}D_1=\tilde{s}^{\top}C$, any integer vectors $x^0$ and $x^1$ satisfy

```math
\langle v,D_0x^0+D_1x^1\rangle=\langle v,x^{\chi}\rangle+\langle\phi,x^1-x^0\rangle.\qquad(*)
```

So if both vectors are short, their combination decrypts like $x^{\chi}$, and whoever computes it need not know $\chi$.

## F. Theorem 3: halving the batch by folds

Here a label stands for a vector of $k$ values, one per statement. The prover builds one table whose correctness says that every wire is a bit and every gate is satisfied. It splits this into a table for the first half of the statements and a table for the second half, and merges the two. After $\log_2k$ rounds each label stands for a single number, and the verifier can check the products itself.

### The string and the labels

Let $k=2^d$ and $q=q_2$. The string holds one hash key and selectors $C_1,\ldots,C_d$, from which we get matrices $`D_{l0}`$ and $`D_{l1}`$. $\mathsf{TGen}$ makes $C_l$ encrypt bit $\chi_l$ of the hidden index $\chi$. For a vector $w\in\mathbb{Z}^{2^l}$ with halves $w^0$ and $w^1$, put

```math
U(w)=D_{l0}U(w^0)+D_{l1}U(w^1),\qquad\text{starting from }U(w)=uw\text{ at }l=0.
```

The map $U$ is linear, $U(\mathbf{1})=u$, and $|U(w)|\le(2m)^l|w|$. The label of $w$ is $Y=GU(w)$. By $`(*)`$, its phase $\varphi(Y)=\tilde{s}^{\top}Y$ is $`\Delta w_{\chi}`$ plus noise.

So in this section a label is $B$-good if $\varphi=\Delta z+a$ with $|a|\le B$, and its value is $z\bmod 4$. For $`q\ge 2^{10}B^{*}`$, Lemmas 4 and 5 hold with the same proofs. The maps of the first kind become $4\alpha'\varphi/q=\alpha'a/\Delta$, with doubling modulo $\Delta$. Those of the second kind become $`\alpha(a^{*}\varphi(x[0])-\varphi(x[\sigma]))/q`$, which on good tuples is within $`8B^{*}/q`$ of $`\alpha\,\mathrm{def}/4`$. There are $\Pi\le(2t+1)(\log_2q+8)$ maps.

### The scheme

To *join* two tables of side $t$, place them on the diagonal of a table of side $2t$. The prover fills in the other $2t^2$ entries with the labels of the products, reduced modulo 4, and both parties run a matrix merge. For a NAND circuit with $N$ wires and gates in all, the proof goes as follows.

1. The prover sends a label for each wire. The verifier computes those of the statement wires itself, sets the output's label to $Gu$, and forms $`Y_{\mathsf{a}}+Y_{\mathsf{b}}+2Y_{\mathsf{c}}-2Gu`$ for each gate. All these labels should stand for bits.
2. They are padded with zeros and divided into groups of $t$. Each group makes the rows, the columns and the diagonal of a table, and the prover sends the other entries. These tables are joined in a balanced tree, until one is left.
3. For $l=d,\ldots,1$, the prover *splits* each of the table's $t^2+2t$ labels $Y$, by sending $x^0=U(w^0)$ and $x^1=U(w^1)$. The verifier checks that $|x^0|,|x^1|\le B_0$ and $`Y=G(D_{l0}x^0+D_{l1}x^1)`$. Then the table of the $Gx^0$ is joined with the table of the $Gx^1$.
4. The verifier checks that every label of the last table is a multiple $zGu$, and that these multipliers form a multiplication table modulo 4.

The extractor returns the values of the wires' labels. A fold has $T=\lceil t/r\rceil$ steps, and a label passes through at most $J=d+\max(0,\lceil\log_2(N/t)\rceil)$ joins. Put

```math
B_0=3(t+1)^{2J}(2m)^d,\qquad B^{*}=2dm\beta B_0f^{2J}.
```

**Theorem 3 (the direct argument by folds).** For $`q\ge 2^{10}B^{*}`$ the scheme is perfectly complete, with proofs of $`(Nt+dt^2)\,\mathrm{poly}(\lambda,\log_2(kN))`$ bits. The error $`\varepsilon_{\mathrm{hid}}`$ is the advantage against $\mathrm{LWE}(n_2-1,q,dm)$, and $`\varepsilon_{\mathrm{ext}}\le\Pi(t\varepsilon_H+\delta_H)`$. For polynomial $kN$ we can take $\log_2q=O(\log_2(kN)\log_2^2\lambda)$, so the ratio of modulus to noise is quasi-polynomial.

*Proof.* Honest vectors start with entries of size at most 3, and a join multiplies this by at most $(t+1)^2$. So the splits meet the bound $B_0$, which gives completeness. The prover sends at most $6Nt+(2d+1)t^2$ labels and $2d(t^2+2t)$ vectors. The bound on $q$ follows from $T=O(\log_2t)$, which makes $\log_2f=O(\log_2^2t)$.

For extraction, exclude bad steps by Lemma 2(a). The last table is 0-good and correct, and we work backward from it. By Lemma 5, a join passes goodness and correctness to both of its tables, at a factor of $f^2$. By $`(*)`$, a label that was split has the value of its half $\chi_l$, with at most $2m\beta B_0$ more noise. So every label of step 1 is $`B^{*}`$-good, and its value equals its own square and is a bit.

By $`(*)`$ again, the statement's labels have the values $`\mathsf{x}_{\chi}`$, and the output's label has the value 1. Since $`4B^{*}<\Delta/2`$, a gate's label has the value $\mathsf{a}+\mathsf{b}+2\mathsf{c}-2$ modulo 4. This integer lies in $[-2,2]$, so it is a bit modulo 4 only if the gate is satisfied. ∎

## G. Theorem 4: proofs that merge

A mergeable proof carries a multiplication table in the clear, into which all the witnesses below it have been folded. The table holds integer vectors, with a coordinate for every wire. The challenges for the folds were hashed from these vectors' labels, which have far fewer coordinates. So a circuit can repeat the last merge on labels alone, and the proof also carries that circuit's *trace*, the values of its wires. At the next merge, the trace is one more witness to fold in. This is the outline of accumulation, as in the work of [Bünz et al.](https://eprint.iacr.org/2020/1618)

The difficulty is to extract with no oracle and no rewinding. Under the trapdoor, a label reveals just one linear function of its vector, such as the value of one wire. But to follow a merge downward we need its whole trace. So the proof carries a third part, the *references*. For each lower level and each wire, a reference encrypts that wire's value at the node on the hidden path. Selectors let anyone keep the references up to date, and the extractor simply decrypts them.

To show that it gets valid traces, we look at the first wire or constraint where it does not, and tune the labels to reveal just that one. The traces above it are valid, so we can follow their folds down, and we find that the wire or constraint was right after all. It does no harm that the circuits compute the hash. The maps of Section E depend only on $s$, and Lemma 2 does not care what an algorithm builds from the key.

### Relations

The vectors have positions $1,\ldots,N$, divided into *blocks* $0,\ldots,d$, one for each level. Block $l$ is divided in turn into $\mathrm{io}(l)$, which begins with a wire fixed to 1, and $\mathrm{priv}(l)$. The relation of level $l$ asks for a vector of bits $\omega$ on block $l$ with $M_l\omega=0$ modulo 4, where $M_l$ has entries in $[0,4)$. A NAND gate is the constraint $\mathsf{a}+\mathsf{b}+2\mathsf{c}-2-\mathsf{d}=0$, as in Section D. On bits its left side lies in $[-3,2]$, so nothing is lost modulo 4. Constants and hardwired bits are multiples of the wire 1.

At level 0, $M_0$ is the relation $R$, $\mathrm{io}(0)$ is just the wire 1, and the statement lies in $\mathrm{priv}(0)$. For $l\ge 1$, $M_l$ expresses the circuit $`\mathcal{C}_l`$ described below, with its outputs in $\mathrm{io}(l)$ and all its other wires in $\mathrm{priv}(l)$. This layout does not depend on the bits that $`\mathcal{C}_l`$ hardwires. Let $M$ be block diagonal with blocks $M_l$, and let $N'$ be $N$ plus the number of constraints in $M$.

### The string

The string holds a matrix $`A\in\mathbb{Z}_q^{(n_1+1)\times N}`$, one hash key, and selectors. The label of a vector $W\in\mathbb{Z}^N$ is $AW$. We say that $A$ is *planted* at $\mu\in[0,4)^N$ if its last row is $s^{\top}\bar{A}+e^{\top}+q_1\mu^{\top}$, where $\bar{A}$ consists of the other rows. Then

```math
\varphi(AW)=\langle e,W\rangle+q_1\langle\mu,W\rangle,
```

so the label of a short $W$ is good, and has the value $\langle\mu,W\rangle$ modulo 4.

Each node $\zeta$ of the tree has a selector $`C_{\zeta}`$, with matrices $`D_{\zeta 0}`$ and $`D_{\zeta 1}`$. There are two ways to get it.

*Fixed selectors* hide one path, chosen in advance. The string has one selector $C_l$ for all the nodes of level $l$. When planted, it encrypts $\chi_l$ with noise $\beta'=\beta$.

*Weighted selectors* hide a random walk, which enters each child with a probability nearly proportional to its weight. The string has selectors $`C_{l,i}`$ for $`i<\kappa`$. When planted, they encrypt the bits of a uniform integer $`\xi_l<2^{\kappa}`$. At a node of level $l$ whose children have weights $w_0$ and $w_1$, put $`\tau=\lfloor 2^{\kappa}w_1/(w_0+w_1)\rfloor<2^{\kappa}`$. We compare $\xi_l$ with $\tau$ under encryption. Start from $C=0$, and for $i=0,\ldots,\kappa-1$ set

```math
C\gets\begin{cases}G-C_{l,i}+C_{l,i}G^{-1}(C)&\text{if bit }i\text{ of }\tau\text{ is }1,\\(G-C_{l,i})G^{-1}(C)&\text{otherwise.}\end{cases}
```

Suppose that $C$ encrypts $\chi$ and $`C_{l,i}`$ encrypts $\xi$. Then $`\tilde{s}^{\top}C_{l,i}G^{-1}(C)`$ is within $m\beta$ of $`\xi\,\tilde{s}^{\top}C`$. So the new matrix encrypts $1-\xi+\xi\chi$ in the first case and $(1-\xi)\chi$ in the second, with at most $(m+1)\beta$ more noise. This is comparison from the low bit up. The result $`C_{\zeta}`$ encrypts the bit $`[\xi_l<\tau]`$, with noise $\beta'=\kappa(m+1)\beta$.

### The scheme

A proof of level $l$ has four parts.

- A table of vectors $`a_j,b_i,c_{ji}\in\mathbb{Z}^N`$, for $j,i\le t$.
- A trace $\omega$, on block $l$.
- References $U^h[g]\in\mathbb{Z}^m$, for levels $`h<l`$ and positions $g\le N$. We write $U_i^h\in\mathbb{Z}^N$ for the vector of their $i$-th entries.
- Accumulators $y_1,\ldots,y_t$, each a tuple of vectors $y_j[h,i]\in\mathbb{Z}^N$ for $`h<d`$ and $i\le m$. They absorb the references of earlier proofs, to show that those references' labels were good.

Let $\Lambda$ list the labels of the table and of the accumulators, and the labels $Z^h[i]=AU_i^h$ of the references. At a leaf, $\omega$ holds the statement and its witness, and the other vectors are zero.

$\mathsf{Merge}$ works at a node $\zeta$ of level $l$, with children marked by $`\gamma\in\{0,1\}`$.

1. Form a table of side $2t+2$, with rows $a^0,a^1,\omega^0,\omega^1$, columns $b^0,b^1,\omega^0,\omega^1$ and diagonal blocks $c^0,c^1,\omega^0,\omega^1$. Fill the other entries with the products modulo 4, the *cross* vectors, and run a matrix merge. In every fold, the challenges are hashed from the accumulators' labels.
2. In a third fold, absorb $t+2$ items into $y^0$: the $t$ tuples $y_j^1$, and each child's references. Slot $(h,i)$ of a child's item is $U_i^{h,\gamma}$, or 0 if $h\ge l-1$.
3. Select between the children's references, by $`U^h[g]=\sum_{\gamma}D_{\zeta\gamma}U^{h,\gamma}[g]`$ for $`h<l-1`$. Make new references from their traces, by $`U^{l-1}[g]=\sum_{\gamma}D_{\zeta\gamma}u\,\omega^{\gamma}[g]`$ for $g\in\mathrm{priv}(l-1)$, and 0 elsewhere.
4. Let the new $\omega$ be the trace of $`\mathcal{C}_l`$, which repeats all this on labels.

The inputs of $`\mathcal{C}_l`$ are the lists $\Lambda^0$ and $\Lambda^1$, the labels $`X^{\prime\gamma}=A\,\mathrm{priv}(\omega^{\gamma})`$, the cross labels, and $`D_{\zeta 1}`$. The circuit completes the labels of the children's traces itself, as

```math
X^{\gamma}=X^{\prime\gamma}+A\iota^{\gamma},\qquad\text{where }\iota^{\gamma}=(1,\text{bits of }\Lambda^{\gamma})\text{ on }\mathrm{io}(l-1).
```

This ties each child's outputs to its parent's inputs. For $l=1$, the lists $\Lambda^{\gamma}$ are the constant 0, and $\iota^{\gamma}$ is just the wire 1. The circuit then runs the three folds, computes $`Z^h=\sum_{\gamma}D_{\zeta\gamma}Z^{h,\gamma}`$ and $`Z^{l-1}[i]=\sum_{\gamma}(D_{\zeta\gamma}u)_iX^{\prime\gamma}`$, and outputs $\Lambda$. It hardwires the hash key and the columns $\mathrm{io}(l-1)$ of $A$, and nothing else.

The verifier knows some wires from the shape: the statement wires of block 0, and the wires of $\mathrm{priv}(l)$ that hold $`D_{\zeta 1}`$. We call these *public*. $\mathsf{Check}$ accepts if the level and the weight are within their caps, and the following all hold.

- *Size.* The table, the accumulators and the references have entries of size at most $B_l$.
- *Support.* $U^h$ is zero outside $\mathrm{priv}(h)$.
- *Table.* $`a_j\circ b_i=c_{ji}`$ and $Ma_j=0$, modulo 4.
- *Trace.* $\omega$ is binary, $M_l\omega=0$ modulo 4, and its public wires have their known values. Its part on $\mathrm{io}(l)$ is $(1,\text{bits of }\Lambda)$, or just 1 at a leaf.
- *Public references.* The references of the public wires equal those that the verifier recomputes along the shape, by step 3.

### Parameters and theorem

A fold has $T=\lceil(t+2)/r\rceil$ steps and $S=\max(2t+3,md)$ slots. The bounds on vectors are $B_0=0$ and $`B_l=(t+2m+3)^2\max(B_{l-1},4)`$. The labels at the top will be $B^{\circ}$-good, and those below $`B^{*}`$-good, where

```math
B^{\circ}=N\max(4,\beta)B_d,\qquad B^{*}=B^{\circ}(1+64r)f^{2d}.
```

We require $`q_1\ge\max(2^{13},8m)B^{*}`$ and $`q_2>256\,dm\beta'NB^{*}`$. A reference decrypts to $\mathrm{Dec}(U)=\lfloor\langle v,U\rangle/\Delta\rceil\bmod 4$, and $\mathsf{Ext}$ outputs $`(1,\mathrm{Dec}\,U^0)`$.

Let $\varepsilon_A$ be the advantage against $\mathrm{LWE}(n_1,q,N)$. Let $\varepsilon_U$ be that against LWE in dimension $n_2-1$ modulo $q_2$, with one sample for each column of the string's selectors. Put

```math
\mathrm{Err}=N'\big[\varepsilon_A+\Pi(t\varepsilon_H+\delta_H)\big].
```

**Theorem 4 (the mergeable argument).**

(a) The scheme is robustly complete.

(b) With fixed selectors, a string that hides a path is told from uniform with advantage at most $\varepsilon_U$, and path extraction fails with probability at most $\mathrm{Err}$.

(c) With weighted selectors, if the language has a decider, an adversary that wins the game of adaptive soundness with probability $\varepsilon$ has $\varepsilon(1/k-d2^{-\kappa})\le\varepsilon_U+\mathrm{Err}$.

(d) Let $|R|$ be the size of the relation, and $\bar{y}=\lambda d\kappa\log_2|R|$, with $\kappa=1$ for fixed selectors. Assume that LWE in dimension $n$ is hard at a ratio of modulus to noise of $2^{n^{\epsilon}}$, for some constant $\epsilon>0$. Then we can take $\log_2q=O(d\log_2^2\bar{y}+\log_2|R|)$. Each $`\mathcal{C}_l`$ has size $\mathrm{poly}(\bar{y})$, and both the size of a proof and the time to merge are $`(|R|+1)\,\mathrm{poly}(\bar{y})`$.

When $d$, $\kappa$ and $|R|$ are polynomial in $\lambda$, the ratio of modulus to noise is thus $2^{O(d\log_2^2\lambda)}$.

*Proof of (a) and (d).* If both children pass $\mathsf{Check}$, every row $\rho$ of the large table has $M\rho=0$. Every entry is the product of its row and column, since $\omega^{\gamma}\circ\omega^{\gamma}=\omega^{\gamma}$. Folds preserve both facts. A fold multiplies sizes by at most $t+3$, and a selection by at most $2m$. Finally, the labels that $`\mathcal{C}_l`$ computes are those of the new vectors, because $A$ is linear and $\mathrm{io}(\omega^{\gamma})=\iota^{\gamma}$.

For (d), take $\beta$ and $n'$ polynomial in $\bar{y}$, put $\lambda'=\lambda+\log_2(N'\Pi)$, and try $\log_2q\le\bar{y}^2$. The circuit handles only labels, so it depends on $N$ only through logarithms. Hence $n_1,n_2,m,t,\ell$ and the size of $`\mathcal{C}_l`$ are at most $\bar{y}^c$, for a constant $c$. Then $\log_2f=O(\log_2^2\bar{y})$ and $N\le|R|+d\bar{y}^c$. The conditions on $q$ ask for $O(d\log_2^2\bar{y}+\log_2|R|)$ bits, which for large $\bar{y}$ is indeed below $\bar{y}^2$. ∎

### Extracting a path

*Proof of (b).* Hiding the path in the selectors is one use of LWE. For extraction, let the top level be $d$; a lower one is the same with fewer levels. Let $\zeta_l$ be the path's node at level $l$, and let $U^l$ be the references of the top proof. We recover a trace $\omega_l$ for each node of the path. Put $\omega_d=\omega$. For $`l<d`$, put $`\mathrm{priv}(\omega_l)=\mathrm{Dec}\,U^l`$, and read $`\mathrm{io}(\omega_l)=\iota^{\chi_{l+1}}`$ from the input wires of $`\omega_{l+1}`$.

Put $\vartheta=q_2/(128N)$, so that $`2dm\beta'B^{*}<\vartheta`$. A level $`l<d`$ can *fail* in two ways.

- It fails at a position $g\in\mathrm{priv}(l)$ if $\langle v,U^l[g]\rangle$ is not within $\vartheta$ of 0 or $\Delta$.
- It fails at a constraint $\mu$ of $M_l$ if $\langle\mu,\omega_l\rangle\ne 0$ modulo 4.

The references that the verifier recomputes at level $l'$ have size at most $`B_{l'}`$. So by $`(*)`$, the public wires of $\omega_l$ hold $`D_{\zeta_l1}`$, or $`\mathsf{x}_{\chi}`$ if $l=0$. Thus if nothing fails, $\omega_0$ is a witness for $`\mathsf{x}_{\chi}`$.

There are at most $N'$ possible failures. Order them from the top level down, and within a level put positions before constraints. Fix one failure $E$, at level $l$, and let $\mu$ be its constraint, or $`\mathbf{e}_g`$ for a position $g$. Whether $\mathsf{Check}$ accepts with $E$ as the first failure can be decided from $\tilde{s}$. We show that this has probability at most $\mathrm{Err}/N'$.

*(1) Plant $A$ at $\mu$.* This looks circular, since the constraints hardwire parts of $A$. But $M_l$ reads only columns of block $l-1$, and planting changes only block $l$. So the reduction takes $(\bar{A},b)$ from its LWE instance, and samples the key and the selectors. It computes $\mu$ from the key and the columns $\mathrm{io}(l-1)$ of $(\bar{A},b)$, or from $R$ if $l=0$, and it uses $b+q_1\mu$ as the last row of $A$. A uniform $b$ gives a uniform $A$, so this costs $\varepsilon_A$.

*(2) Exclude bad steps.* No level $l'>l$ fails, so $`\omega_{l'}`$ is binary and satisfies $`M_{l'}`$. It is therefore the trace of $`\mathcal{C}_{l'}`$ on its inputs, and the steps in it use the real hash. Its outputs are the inputs $`\Lambda^{\chi_{l'+1}}`$ of $`\omega_{l'+1}`$, or the true labels $\Lambda$ at the top.

An algorithm that holds $\sigma=(s,\bar{A},e,\tilde{s},\text{selectors})$ and receives the key can build $\mu$, $A$ and $M$, run the adversary, decrypt these traces, and output a bad step if they contain one. By Lemma 2(a), they contain one with probability at most $\Pi(t\varepsilon_H+\delta_H)$. Assume that they do not.

*(3) Descend through the folds.* The labels at the top belong to vectors of size at most $B_d$. So they are $B^{\circ}$-good, with $\mathrm{val}(AW)=\langle\mu,W\rangle$. If $`\mu=\mathbf{e}_g`$, the top table of labels is correct. If $\mu$ is a constraint, its row labels have the value 0.

Go through the traces $l'=d,\ldots,l+1$, applying Lemma 5 to the matrix merge and Lemma 4(a) to the third fold. At a factor of $f^2$ per level, they pass these properties to both children's tables, and show that both $X^{\gamma}$ and all the labels in $\Lambda^{\gamma}$ are good. Since $A\iota^{\gamma}$ is $B^{\circ}$-good, $X^{\prime\gamma}$ is $`B^{*}`$-good too.

Let $X$ and $X'$ be the labels of child $`\chi_{l+1}`$ in $`\omega_{l+1}`$. The label $X$ heads a row and a column, and is also their entry. So $\mathrm{val}(X)$ is a bit if $`\mu=\mathbf{e}_g`$, and 0 if $\mu$ is a constraint. In both cases,

```math
\mathrm{val}(X)=\mathrm{val}(X')+\langle\mu,\mathrm{io}(\omega_l)\rangle.
```

*(4) Link the label to the references.* We have shown that the label $X$ is as it should be, but the extractor reads $U^l$. The labels $Z^l$ connect the two. Let $`z_{l'}\in\mathbb{Z}^m`$ hold the high digits of the labels $Z^l$ that $`\omega_{l'}`$ outputs. At the top, by the check on support,

```math
z_d=\sum_{g\in\mathrm{priv}(l)}\mu_gU^l[g].
```

In each equation $Z=D_0Z^0+D_1Z^1$, all the labels are $`B^{*}`$-good. The low digits of the two sides agree modulo $q_1$ and differ by at most $`(2m+1)B^{*}<q_1`$, so they are equal. Hence there is no carry, and the high digits obey $z=D_0z^0+D_1z^1$ modulo $q_2$. By $`(*)`$, $`\langle v,z_{l'}\rangle`$ is within $`2m\beta'B^{*}`$ of $`\langle v,z_{l'-1}\rangle`$ for $l'\ge l+2$. Likewise $`\langle v,z_{l+1}\rangle`$ is within $`2\beta'B^{*}`$ of $`\Delta\,\mathrm{val}(X')`$. So $\langle v,z_d\rangle$ is within $\vartheta$ of $`\Delta\,\mathrm{val}(X')`$.

If $`\mu=\mathbf{e}_g`$, then $z_d=U^l[g]$, and $\mathrm{val}(X')=\mathrm{val}(X)$ is a bit. So position $g$ does not fail.

If $\mu$ is a constraint, then no position of level $l$ fails, so $\langle v,z_d\rangle$ is within $3N\vartheta$ of $\Delta\langle\mu,\mathrm{priv}(\omega_l)\rangle$. Since $`4N\vartheta<\Delta`$, we get $\mathrm{val}(X')=\langle\mu,\mathrm{priv}(\omega_l)\rangle$, and so $\langle\mu,\omega_l\rangle=\mathrm{val}(X)=0$. Either way $E$ does not occur. ∎

*Proof of (c).* Run the adversary on a uniform string. Draw the $\xi_l$ independently of it, and let $\chi$ be the path that takes child $`[\xi_l<\tau]`$ at each node. Fix a route to a false leaf. At a self-merge the path cannot go wrong. At any other node it follows the route with probability at least the child's share of the node's weight, less $2^{-\kappa}$. Each $\xi_l$ is used once, and the shares multiply to at least $1/k$. So the path reaches the leaf with probability at least $1/k-d2^{-\kappa}$.

With $\xi$ and the decider, we can test whether $\mathsf{Check}$ accepts while $`\mathsf{x}_{\chi}`$ is false. So planting the selectors changes the probability of this by at most $\varepsilon_U$. Now $`C_{\zeta_l}`$ encrypts $\chi_l$, and the proof of (b) applies, with $\chi$ read from $\xi$ and the shape. The path depends on the adversary's output, but neither $\mu$ nor any map $\psi$ depends on the path. First failures are decided from $(\tilde{s},\xi)$, and bad steps from $(\sigma,\xi)$. ∎

### Limits of merging

With fixed selectors, adaptive soundness costs a guess among $2^d$ paths. Weighted selectors bring this down to about $k$. But proofs that overlap have their shared leaves counted again, so the weight can reach $2^d$. Adding one leaf to a proof of level $l$ takes $l$ self-merges. And although a merge makes its children's proofs unnecessary, $\mathsf{Check}$ still reads the whole shape, with every statement.

Our scheme can be forged if either of two conditions is dropped.

- *The relation is fixed before the string.* Suppose that the caps allow $t+1$ leaves, with the unit vectors of length $t+1$ as their statements. Merge them honestly, which never reads $R$. Modulo 2, some nonzero vector $\nu$ is orthogonal to the statement parts of all $t$ rows $a_j$. Now choose $R$ to be the one constraint $2\langle\nu,\mathsf{x}\rangle=0$ modulo 4. Some leaf is false, and $\mathsf{Check}$ accepts. To allow a relation chosen later, let $R$ be a universal circuit, and put the relation in the statement.
- *The support of the references is checked.* Otherwise the prover could include $-1$ at the wire 1 in a leaf's label $X'$, and in its references to match. That cancels the 1 that the circuit adds. The zero vector satisfies every constraint, so the all-zero statement would pass, whatever $R$ is.

We leave open how to make this scheme merge to unbounded depth, extract every leaf at once, hide its witnesses, or end in a short final proof. It is also open whether a subtree can be *cut* from the shape, leaving only a digest, at a polynomial loss.

## H. Theorem 5: any hash, one game

Our hash needs many steps for one fold, and loses a factor of $1+64r$ in each. Uniform challenges would do the whole fold in one step, at a factor of $2t+5$. So what must a hash do to stand in for them? One instance of *correlation intractability* is enough: it should be hard to find an input whose own challenges hide a defect.

In Section G, replace the hash by any keyed function $H$ whose keys can be sampled efficiently, and which one circuit of polynomial size computes from the key and the input. The key is part of the string, and $`\mathcal{C}_l`$ hardwires it together with that circuit. If keys are not uniform bits, a uniform string means one whose other parts are uniform, and Section J's expansion from a seed does not apply. The hash is called once per node, on

```math
\mathsf{w}=(l,\Lambda^0,\Lambda^1,X^0,X^1,\text{cross labels}),
```

and returns a matrix of challenges $`\Gamma\in\{0,1\}^{t\times(t+2)}`$ for each of the three folds. A fold is now the single step $`y_j+\sum_i\Gamma_{ji}x_i`$. Put $f=2t+5$ and $`B^{*}=B^{\circ}f^{2d+1}`$, with the same conditions on $q_1$ and $q_2$. At level $l$, put $B=B^{\circ}f^{2(d-l)}$.

The relation $`\mathrm{Rel}_s`$ holds a pair $(\mathsf{w},\text{challenges})$ in six cases. In the first three, a fold hides a label that is not good.

- **(1)** The outputs of the row fold are $B$-good in every slot, but some item is not $2B$-good in some slot.
- **(2)** The same holds for the third fold.
- **(3)** The same holds for the column fold, with $fB$ in place of $B$.

In the other three, none of these occurs and the new table $(a,b,c)$ is $B$-good, but a fold hides a wrong value.

- **(4)** The new table is correct, but some item of the row fold has $`\mathrm{val}(\rho_j)\mathrm{val}(b_i)\ne\mathrm{val}(\epsilon'_{ji})`$.
- **(5)** We have $`\mathrm{val}(\rho_j)\mathrm{val}(b_i)=\mathrm{val}(\epsilon'_{ji})`$ for all $j\le 2t+2$ and $i\le t$, but some item of the column fold has $`\mathrm{val}(\rho_j)\mathrm{val}(\varsigma_i)\ne\mathrm{val}(\epsilon_{ji})`$.
- **(6)** All $\mathrm{val}(a_j)=0$, but some item of the row fold has $\mathrm{val}(\rho_j)\ne 0$.

**The game.** Draw $s$, and then the key of $H$. The adversary gets both, and wins if it finds $\mathsf{w}$ with $`(\mathsf{w},H(\mathsf{w}))\in\mathrm{Rel}_s`$. Let $`\varepsilon_{\mathrm{CI}}`$ be its probability of winning.

**Theorem 5 (merging with any hash).** The relation $`\mathrm{Rel}_s`$ depends only on $s$ and the sizes, and can be decided efficiently from $s$. For each $\mathsf{w}$, it holds for at most a fraction $6\cdot 2^{-t}$ of the challenges. For every preset depth $d$, Theorem 4(a) to (c) hold with $`\mathrm{Err}=N'[\varepsilon_A+\varepsilon_{\mathrm{CI}}]`$, and we can take $\log_2q=O(d\log_2(t+m)+\log_2(N\beta'))$.

*Proof.* We show that each case has density at most $2^{-t}$. For (1), (4) and (6), first fix the challenges of the column fold. In every case, the tuples that enter the fold in question are then fixed.

In (1) to (3), fix the first item $i$ and slot that are not good. Given the other challenges for output $j$, the two values of $`\Gamma_{ji}`$ cannot both leave that output good, since the item is the difference of the two results. The $t$ outputs have independent challenges, which gives $2^{-t}$.

If a fold's outputs are $B$-good and its items $2B$-good, then its accumulators are $fB$-good, as $f=1+2(t+2)$. So in (4) to (6), the tuples of the row fold are $fB$-good, and those of the column fold are $f^2B$-good. For (4) and (6), the first of these facts and the goodness of the $b_i$ are settled by what we have fixed. For (5), so are the second fact and the goodness of the $\rho_j$. If they fail, the case is empty. Otherwise defects are additive under any challenges, because $`(t+3)f^2B\le B^{*}<q_1/2`$. Fix the first item $i$ and slot with a defect. Again at most one value of $`\Gamma_{ji}`$ clears output $j$.

Outside $`\mathrm{Rel}_s`$, these facts give the conclusions of Lemmas 4(a) and 5, with the accumulators' values following by additivity. So in the proof of Theorem 4(b), only the exclusion of bad steps changes. The reduction receives $s$ and the key, and builds $\mu$, $A$ and $M$. With its own $\tilde{s}$, it decrypts the traces above the first failure, and it outputs a $\mathsf{w}$ that wins the game if they contain one. ∎

The ratio of modulus to noise falls to $2^{O(d\log_2\lambda)}$, which is polynomial at constant depth. And although the scheme computes $H$ in a circuit, $`\mathrm{Rel}_s`$ does not depend on the key of $H$. That is why we hash $X^{\gamma}$. Hashing $X^{\prime\gamma}$ would make $`\mathrm{Rel}_s`$ depend on $\mu$, and so on the key.

LWE gives a hash that is secure in this game, through general-purpose tools. A *product relation* forbids, for each input, the outputs in a set $`S_1\times\cdots\times S_t`$. [Holmgren, Lombardi and Rothblum](https://eprint.iacr.org/2021/286) build one hash that is correlation intractable for every such relation fixed before the key, if each $S_j$ holds at most half of its alphabet, a circuit of preset size decides membership, and $t\ge 2\lambda$ (their Theorem 5.5). It is the hash of Choudhuri, Jain and Jin's scheme.

Give each fold a key of its own. Hash $\mathsf{w}$ for the column fold and for the third fold, and hash $\mathsf{w}$ with the column fold's challenges for the row fold. For each of the six cases, take the item and slot that the proof above fixes, and let $S_j$ hold the rows $\Gamma_j$ that leave output $j$ good, or clear its defect, in that slot. Let $S_j$ be empty if there is no such item, or if in (4) to (6) the facts on goodness that the proof uses fail. The proof puts the case inside the product and bounds each $S_j$ by half, and $s$ decides membership in time polynomial in the length of $\mathsf{w}$. So $`\varepsilon_{\mathrm{CI}}`$ is at most the sum of six of their advantages. Their theorem is asymptotic, and holds for a fixed relation against classical circuits, so we apply it to the worst $s$. The hash's circuit depends on $N$ only through logarithms, so the sizes close as in the proof of Theorem 4(d).

That hash evaluates a circuit homomorphically, where the hash of Section B is one matrix product. We leave open how to build a direct one. Lemma 1 does not supply it, since it needs a factor of 64 where the game has 2, and several steps. Treating $H$ as a random function gives the heuristic $`\varepsilon_{\mathrm{CI}}\approx 6Q\,2^{-t}`$ after $Q$ classical evaluations, or $O(Q^22^{-t})$ after $Q$ quantum ones.

## I. Theorem 6: a lower bound for one class of schemes without challenges

Theorems 1 to 5 all derive challenges from the proof. It would be simpler to have none, and to send with each digest just one short preimage under a fixed matrix, its *certificate*. Here is why the most direct way to do that cannot be succinct.

Let $`w\in\{0,1\}^k`$ be the values of one wire in the $k$ instances, and let $i$ be the hidden index. Suppose that, under the trapdoor, the check decrypts to the bit $w_i$, modulo a public prime. Then, modulo that prime, $w_i$ is a linear function of the certificate. Take $k=3$ and a certificate that is a single integer, and run the prover on the three unit vectors $w$. Modulo the prime, exactly one of the three certificates will be nonzero, and it gives the hidden index away. In the same way, certificates with $M$ entries narrow the index down to at most $M$ candidates.

### The class of schemes

The string has a *mode* for each hidden index $i=1,\ldots,k$, and any two modes are told apart with advantage at most $\mathrm{adv}$. It holds a matrix $A$ over $`\mathbb{Z}_q`$, of width $M$, that does not depend on the proof. An efficient public prover maps $w$ to a digest $`U(w)\in\mathbb{Z}_q^D`$ and a certificate $z(w)\in\mathbb{Z}^M$, with $Az(w)=\mathcal{T}(U(w))$ for some public map $\mathcal{T}$.

Run the prover on every $w$ in a set $S$ of polynomial size. We say that the scheme is *sound by projection* if, in mode $i$, with probability at least $1-\delta$ over the string and the prover's randomness, some $e\in\mathbb{Z}^M$ has

```math
\langle e,z(w)\rangle=\Phi(w)\quad\text{over }\mathbb{Z},\text{ for all }w\in S\text{ at once},
```

where $\Phi$ has one of the forms in the theorem. We call this the *event of projection*. The equation arises when a secret $s_A$ has $s_A^{\top}A=e^{\top}$ and $`|\langle e,z\rangle|<q/2`$. Then $\Phi$ is the centered phase of $\mathcal{T}(U)$.

Form (a) below has the hidden bit in the low digit of the phase. Form (b) has it in the high digit of the digest's phase, and checks the noise beneath it. Form (c) applies a polynomial to a linear digest, such as $\Psi(u)=u(1-u)$ to test for a bit. Let $t_0$ be a public prime, the same in all modes, and put $`k^{*}=(1-\delta-\mathrm{adv})k`$.

**Theorem 6 (the width bound).** Let the scheme be sound by projection.

(a) Let $S$ be the unit vectors. If $\Phi(w)\equiv w_i\pmod{t_0}$, then $`M\ge k^{*}`$.

(b) Let $S$ be the unit vectors, and $t_0\mid p\mid q$. If $s^{\top}U(w)\equiv(q/p)w_i+a(w)\pmod q$ for a secret $s$ and an integer-valued $a$, and $\Phi=pa$, then $`M+D\ge k^{*}`$.

(c) Let $S$ be the vectors with at most $h$ ones, for a constant $2\le h\le k$, and let $q$ be a prime power. Let $U=\sum_jw_jc_j$ with public $c_j$. Suppose that there are integers $\nu_j\equiv s^{\top}c_j\pmod q$, with $`|\nu_j|<q`$ and $\nu_j\equiv[j=i]\pmod{t_0}$, and that $\Phi=\Psi(\sum_j\nu_jw_j)$ for a rational polynomial $\Psi$ of degree $h$. Then $`hM+(2h-3)D\ge k^{*}`$. If $h=2$ and the event of projection also includes that $\nu_j\ne 0$ for some $j\ne i$, then $`M\ge k^{*}/2`$.

(d) For each $i$ in a set $I$, let $H_i$ be a public, efficiently computable list of functions on $S$. If in each mode $i\in I$ the function $\Phi$ lies in $`\mathrm{span}\,H_i`$ and outside $`\sum_{j\in I\setminus i}\mathrm{span}\,H_j`$, then $M\ge(1-\delta-\mathrm{adv})|I|$.

*Proof.* For each $i$ we give an efficient test on the string and the prover's outputs, which passes in mode $i$ whenever the event of projection holds. We then show that at most $M_0$ of the tests can ever pass together. In mode 1, each passes with probability at least $1-\delta-\mathrm{adv}$, so the expected number that pass gives $`M_0\ge k^{*}`$.

Let $V$ be the rational span of the coordinates $z_1,\ldots,z_M$, as functions on $S$, so that $\Phi\in V$. For any rational space $V$, let $\bar{V}$ be the lattice of its integer points, reduced modulo $t_0$. Then $\dim\bar{V}\le\dim V$, and a basis can be computed by Hermite normal form.

(a) Test whether $w_i\in\bar{V}$. The functions $w_i$ are independent on $S$, so $M_0=M$.

(b) Take integer representatives of $U$ and $s$, and let $V'$ be the span of $V$ and the $D$ coordinates of $U$. We have $s^{\top}U-a=(q/p)(w_i+pc)$ for an integer-valued $c$, and $a=\Phi/p\in V$. So $w_i+pc$ is an integer point of $V'$, and $w_i\in\bar{V}'$. Testing this gives $M_0=M+D$.

(c) For a function $F$ on $S$ and a set $J$ of $h$ indices, take the finite difference $`\partial F(J)=\sum_{J'\subseteq J}(-1)^{|J\setminus J'|}F(\mathbf{1}_{J'})`$. It kills every monomial in $w$ whose set of variables is not $J$. So $\partial\Phi$ is a nonzero multiple of the vector $\pi$ with entries $`\pi_J=\prod_{j\in J}\nu_j`$. Thus $W=\partial V$ contains $\pi$, and has dimension at most $M$. We give a test for each of two cases, and let $i$ pass if it passes either.

*Case 1: at least $h-1$ of the $\nu_j$ with $j\ne i$ are nonzero.* Then $\pi\ne 0$. If $i\notin J$ and $\pi_J\ne 0$, swapping an element of $J$ for $i$ lowers the power of $t_0$ that divides $\pi_J$. So dividing $\pi$ by as many factors $t_0$ as possible gives a nonzero vector of $\bar{W}$ that is supported on sets containing $i$. Test for such a vector. Some $M$ or fewer sets $J$ determine every vector of $\bar{W}$. Each $i$ that passes lies in one of them, so at most $hM$ pass. In the last claim of (c), only this case occurs.

*Case 2: all but at most $h-2$ of the other $c_j$ are orthogonal to $s$.* But $c_i$ is not, as $`0<|\nu_i|<q`$. So test whether some set $E_i$ of at most $h-2$ indices leaves $c_i$ outside the $`\mathbb{Z}_q`$-span of the $c_j$ with $`j\notin E_i\cup\{i\}`$. Make a graph on the indices that pass, joining $i$ to the members of $E_i$. Every subgraph has a vertex of degree at most $2h-4$, so $2h-3$ colors suffice.

Within one color, no $c_i$ lies in the span of the others. Let $`\mathcal{N}\subseteq\mathbb{Z}_q^D`$ be the span of them all, and let $p'$ be the prime that divides $q$. Their images in $\mathcal{N}/p'\mathcal{N}$ are independent. Otherwise a proper subset would span this quotient, and then $\mathcal{N}$, since $p'$ is nilpotent. The quotient has the size of the $p'$-torsion of $\mathcal{N}$, which is at most $p^{\prime D}$. So at most $(2h-3)D$ indices pass.

(d) Test whether $`V\cap\mathrm{span}\,H_i`$ has a vector outside the sum of the other spans. Such vectors for different $i$ are independent, since a dependence would put one of them in that sum. So at most $M$ pass, and we average over $I$. ∎

[ZeroCertificate.lean](../../lean/short-proofs/coinless-lwe-batching/ZeroCertificate.lean) proves (a) when the phase does not wrap around, (b) with its test carried out modulo $p$, and the final claim of (c) when $\Psi(u)=u(1-u)$. Each of its theorems assumes that the corresponding test cannot distinguish the modes. That the test is efficient, which makes this a consequence of index hiding, is argued above for sets $S$ of polynomial size. The remainder of (c), and (d), are argued on paper.

### What the bound covers

The theorem does not rule out short certificates without challenges in general. The width $M$ counts the entries of the certificate, and not the bits sent to describe it. A check of degree $h'$ on $M'$ entries is the case $M=\binom{M'+h'}{h'}$, so there the bound forces only about $k^{1/h'}$ entries. It applies once per projection, so one certificate for all the wires would pay it only once. The scheme that sends $w$ itself meets the hypothesis of (d), and we leave open which others do.

Outside the class are checks whose matrix or noise depends on the proof, as in Theorems 1 to 5. So are provers that hold a trapdoor, a prime $t_0$ that is secret or varies with the index, and tests that use two keys, bootstrapping or unbounded degree. Soundness can also come from binding instead of decryption, as in the functional commitments of [Wee and Wu](https://eprint.iacr.org/2022/1515).

## J. Sizes and further questions

### Sizes

Take $k=2^{12}$ statements of $2^{17}$ gates each, so that $d=12$ and the witnesses total $2^{29}$ bits. [A script](../../code/short-proofs/coinless-lwe-batching) iterates each scheme's conditions to a fixed point, with worst-case norms and $\lambda=128$. It sets each LWE dimension to $60\log_2(\text{modulus})$, and the Gaussian parameter to $2\sqrt{n}$ for the largest dimension $n$. This is the textbook rule, extrapolated to very large moduli. Its target is BKZ block size 624, the figure for the LWE instance of ML-DSA-65: the constant 60 is $1/(4\log_2\delta_0)$, rounded up, for the root Hermite factor $\delta_0$ at that block size.

| Scheme | Proof, in bits | String, in bits | $\log_2q$ | Verifier's work | Loss |
|-|-|-|-|-|-|
| Theorem 1 | $2^{199}$ | $2^{243}$ | 842 | $2^{314}$ | $2^{115}$ |
| Theorem 1, with lanes | $2^{198}$ | $2^{75}$ | 842 | $2^{229}$ | $2^{31}$ |
| Theorem 2(a), for witnesses of $2^{89}$ bits | $2^{88}$ | $2^{105}$ | 513 | $2^{127}$ | $2^{64}$ |
| Theorem 3 | $2^{102}$ | $2^{118}$ | 187,000 | $2^{125}$ | $2^{65}$ |
| Theorem 4, weighted selectors, $\kappa=40$ | $2^{240}$ | $2^{204}$ | 392,000 | $2^{254}$ | $2^{249}$ |
| Theorem 5, fixed selectors | $2^{148}$ | $2^{129}$ | 2,166 | $2^{155}$ | $2^{101}$ |

Work counts modular operations, in hashing for Theorems 1 to 3 and in computing labels for Theorems 4 and 5. The loss is the largest factor by which the bound on extraction multiplies an advantage. The dimensions pay neither for this loss nor for the verifier's running time, which enters every reduction. In each row their product exceeds $2^{182}$, the classical core-SVP cost at the target block size. So hardness at the target would not be enough for any of the bounds, and parameters that met the target after paying for both would be larger still.

No scheme compresses a batch this small. Theorem 1 spends about $2^{52}$ bits on each gate, so it needs at least that many statements, and by then its levels alone take $2^{208}$ bits. Theorem 2 compresses much sooner. Its row shows the smallest batch for which, in a search over a grid of $k$, $T$ and $\nu$, the proof is half the size of the witnesses. These witnesses hold every wire, and one further bit for each gate. The inputs of a circuit with one output are at most about a third of those bits, so the proof in this row is at least 1.4 times as long as the inputs. On the same grid, the proof first falls to half of that third, a sixth of the witnesses, when they total $2^{96}$ bits. Theorems 3 and 4 owe their moduli to folds of about 380 steps.

The last two rows are rougher estimates, since we count $`\mathcal{C}_l`$ at four wires for each bit that it adds. That makes it $2^{158}$ wires in Theorem 4, and $2^{97}$ in Theorem 5, whose row leaves out $H$ itself. In both, a merge costs about as much as $\mathsf{Check}$, and adaptive soundness loses another factor of $2^{12}$. For Theorem 5 we take $t=245$, so that the heuristic error per evaluation of $H$ is $2^{-128}$ after both losses. An error of $2^{-256}$ takes $t=373$, and a proof of $2^{149}$ bits.

### Expanding the string from a seed

The theorems take a uniform string. Expanding one from a short seed brings back a random oracle, although no circuit has to compute it. The oracle's input must then include everything that is fixed with the string: the sizes and caps, the layout of chunks, lanes and groups, the order of the claims, and the network's name. For Theorems 4 and 5 it must also include $R$, the program that generates $`\mathcal{C}_l`$, and the description of $H$. Reusing a string for a second relation lets that relation be chosen after the string, as in the first forgery of Section G.

*Sketch of the reduction.* The answer at a new input is uniform, given $R$. So the reduction guesses which input the adversary will use, and answers it with the theorem's string. After $Q$ classical queries, each bound for a uniform string is multiplied by $Q+1$, since that input may be one that was never queried. After $Q$ quantum queries the factor is $(2Q+1)^2$, by Theorem 2 of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282), and simulating the oracle adds time polynomial in $Q$ and the lengths of the input and the string. If the input is fixed before the oracle, the reduction programs it at the start and the factor is 1. Otherwise Theorem 4(c) needs a decider for every $R$ that the adversary may name.

### Statistical extraction in general

There is a generic route to statistical soundness at the hidden index. It takes the scheme of Choudhuri, Jain and Jin, with a hash that is *somewhere statistically* correlation intractable: for any relation whose bad outputs can be listed efficiently, the key looks like one under which no input has a bad output. [Holmgren and Waters](https://eprint.iacr.org/2024/1080) build such hashes from obfuscation and LWE, or from circular-secure fully homomorphic encryption, and ask whether LWE alone suffices (their Section 2). [Nassar, Waters and Wu](https://eprint.iacr.org/2026/1932) build them from witness encryption and LWE at a subexponential ratio (their Theorem 1.3).

Theorem 1(c) avoids this question, because it needs the property only for the fitting pairs of Lemma 1. Can LWE at a polynomial ratio give it in general, perhaps by homomorphic evaluation as in the hash of [Peikert and Shiehian](https://eprint.iacr.org/2019/158)?
