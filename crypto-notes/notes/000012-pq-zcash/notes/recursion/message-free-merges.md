# Merging lattice proofs without a message

In Tachyon, the proposed next protocol for Zcash, [anyone can merge proofs and take them apart again](../../goals.md#r26), at any depth and with no help from wallets. Tachyon does this by folding over elliptic curves ([Chapter 7](../../07-recursion.md)). How simple can a merge be with lattices?

Suppose that a proof is a short vector that solves a fixed system of linear equations, whose right-hand side depends on the statement. To merge two such vectors, we could hash the two right-hand sides to a challenge $c$ and output

```math
Z=Z_0+cZ_1.
```

The merger sends no message, only a nonce for the hash. No circuit computes the challenge, so we can model the hash as a random oracle.

We build a scheme around this merge. A witness can be extracted for every statement at the leaves of a tree of merges, and the tree may have any shape within caps that are fixed at setup. The proof assumes decision Module-LWE, and like every proof on this page it covers classical attackers. The price is a modulus $q$ that grows with the depth of the tree. Some growth is unavoidable: in a long enough chain of our merges, true statements can carry a false one through. The scheme is a theoretical one, since a merged proof of 4,096 small statements takes gigabytes.

## The idea

The usual way to extract from a fold is to undo it: run the prover with two challenges, and solve for $Z_0$ and $Z_1$. In a tree this multiplies the number of runs at every level. Our extractor never opens $Z$, which we call the *body*. To extract a leaf it rewinds to a single point, however deep the tree.

**A leaf is a claimed evaluation.** A wallet encodes its witness $w$ as a few polynomials that satisfy an identity. It commits to $w$, hashes the commitment to a point $\rho$, and reveals the values $y$ of the polynomials there. The verifier tests the identity on those values in the clear. It remains to show that the values are right, and Horner's rule makes this a linear problem. For the polynomial $w_0+w_1W+w_2W^2$, the rule is

```math
u_1=w_2,\qquad u_0=w_1+\rho u_1,\qquad y=w_0+\rho u_0.
```

The wallet commits to the partial sums $u$ as well. Commitments are linear, so anyone can compute a commitment to $\rho u$. As equations in the three vectors $w$, $u$ and $\rho u$, Horner's rule has the same coefficients at every leaf, whatever its $\rho$. These three vectors are the leaf's body, and any linear combination of bodies solves the same system.

**The extractor interpolates.** It reruns the prover from the hash that gave $\rho$. Each successful rerun reveals $y$ at a new point, and enough points determine the polynomials. The danger is that the values from different runs fit no polynomials of the right form. Such values fail a linear parity check. In the example, let four runs have $\rho=0,1,2,3$ in a large prime field. Their values lie on a quadratic exactly when

```math
y(0)-3y(1)+3y(2)-y(3)=0.
```

**The check can be verified one coefficient at a time.** Suppose that the last step of Horner's rule, $y=w_0+\rho u_0$, holds in all four runs. The commitment to $w$ came before $\rho$, so $w_0$ is the same in each. The weights $1,-3,3,-1$ sum to zero, so $w_0$ cancels and leaves a weighted sum of the four values of $u_0$. The step before cancels $w_1$ in the same way, and leaves a weighted sum of the values of $u_1$. The first step cancels $w_2$ and leaves zero. At no time did we look at more than one step.

A compressing commitment cannot show us the whole vector, but it can show us one step. The reduction can *plant* a linear function in a row of a commitment key, hidden under an LWE sample, and then decrypt that function of the committed vector. Two planted rows in the key for $w$, and two in the key for $u$, expose one step of Horner's rule. The prover cannot tell which step is exposed, so a hybrid argument can walk through all of them. In general the coefficients are linearly related and cancel only in total, so the planted rows also carry their running sum. We call this the *planted walk*, and Section D carries it out for a random parity check.

**Undoing a merge gives fractions.** Decryption needs a value that is small modulo $q$, and the verifier checks smallness only at the root. What does that say about the children's values $\delta_0$ and $\delta_1$? If $\delta_0+c\delta_1$ is 1 at $c=2$ and 3 at $c=5$, then $\delta_0=-1/3$ and $\delta_1=2/3$. Modulo 101 these are 67 and 68, which are not small. But they are simple fractions, and with a large enough modulus we can recognize and decrypt them. The fractions grow more complicated at each level down, and that is why $q$ grows with the depth.

## What it gives and what it costs

Theorem 1 bounds the probability that extraction fails, for one leaf or for all of them at once. It holds over the integers, where the modulus is far too large for use (Lemma 5), and in a ring of degree 256 (Lemma 7). In the ring, at our parameters and depths up to 20, each level of the tree costs about 6 bits of $q$. A right child is multiplied by $c$, so each right turn that we allow on a path costs up to 8 bits more.

Section F shows the other side, with attacks on our own scheme and on cheaper variants of it. A false leaf has a long body that solves the equations, and true leaves can be arranged to cancel its long part piece by piece. Against an attacker who makes about $2^{128}$ queries per level, our scheme in the ring therefore needs at least half a bit of $q$ for each level. Nor can we escape by flattening the tree, with each leaf hashing its own coefficient, or by letting anyone subtract leaves from a sum. With modest slack in the norm bound, both variants accept a false leaf once there are enough leaves for the length of $q$.

For a concrete case, take 4,096 leaves at depth up to 20, each proving two circuits of 256 gates over $`\mathbb{F}_{3^{128}}`$. We compute a body of 3.5 to 8.1 MB, according to whether we allow 4 or 12 right turns. Each leaf also brings two commitments, which we estimate at 364 to 581 kB each, for a witness of 26 kB. They add up to 3.0 to 4.8 GB, and the merged proof is smaller than a plain list of witnesses only from $2^{13}$ or $2^{14}$ gates on.

The commitments need not stay on chain. We can derive the challenges from their digests under a collision-resistant hash (Corollary 2). With 32-byte digests and a counter for a nonce, each leaf then takes 65 bytes on chain, besides its statement and its share of a *final proof*, one that cannot be merged again. Corollary 2 takes that proof as a hypothesis: it must have a straight-line extractor, and its relation hashes every commitment. Before its error is added, our bound on the probability that extraction misses some leaf reaches 1 at about $2^{70}$ work, for this case and in the random-oracle model. Section G has the full table, and the estimates for LWE and for collisions behind that figure.

The scheme is also far from what a private payment system needs. We prove no hiding: mergers see witnesses, and the shape of the tree is public. A merged body cannot be rebuilt from a wallet's seed and the chain. Anyone can use up the caps by merging in more leaves. Anyone can also *cut* a subtree, which withdraws its statements but leaves its share in the body.

## Related work

[Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236), [Paneth and Pass](https://eprint.iacr.org/2023/1394), and [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) build arguments from LWE that can be merged repeatedly. They need neither an oracle nor data for each leaf, and their merges prove that a verifier accepts. We take the opposite trade, and get a merge that is a single linear combination. Lattice folding, as in the LatticeFold of [Boneh and Chen](https://eprint.iacr.org/2024/257), also combines commitments linearly. It splits witnesses into digits and proves by a sumcheck at each fold that they are short, so its modulus need not grow with the depth, but every merge sends messages.

[Lipmaa, Parisella and Siim](https://eprint.iacr.org/2024/173) extract a committed polynomial by interpolating its evaluations over reruns. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) and [Külaots, Lipmaa, Parisella and Siim](https://eprint.iacr.org/2026/326) study the binding properties that make such arguments work. Our partial sums are the coefficients of a quotient by $W-\rho$, and [Boneh, Drake, Fisch and Gabizon](https://eprint.iacr.org/2020/1536) use quotients to aggregate evaluations at different points.

Planting a function in a key is the idea behind the functional somewhere statistically binding commitments of [Fauzi, Lipmaa, Pindado and Siim](https://eprint.iacr.org/2020/652). Somewhere statistically binding hashing is due to [Hubáček and Wichs](https://eprint.iacr.org/2014/669), and [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788) build a multi-extractable form of it from LWE. Carrying what one planted function shows over to the next has forms in the work of [González and Ràfols](https://eprint.iacr.org/2019/326), [González and Zacharakis](https://eprint.iacr.org/2021/353), [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788), [Lipmaa](https://eprint.iacr.org/2023/1416), and [Wee and Wu](https://eprint.iacr.org/2024/688). [Bünz and Fisch](https://eprint.iacr.org/2022/458) show that random integer challenges rarely cancel a large denominator, which is the idea of Lemma 5.

The theorems are proved on paper. [Lean](../../lean/recursion/message-free-merges) proves Lemma 4, one step of Lemma 5 and three parts of the proof of Theorem 1. After each of these proofs we name the Lean declarations and the part of it that they cover. [The code](../../code/recursion/message-free-merges) computes the figures.

## A. The scheme and its games

Throughout, $\log_2^{+}=\max(\log_2,0)$ and $\mathrm{e}$ is Euler's number. Letters introduced inside a lemma or proof are local to it.

### Rings and norms

The ring $R$ is either $\mathbb{Z}$, in which case $D=1$, or $\mathbb{Z}[X]/(X^D+1)$ with $D\ge 2$ a power of two. Its field of fractions is $\mathbb{K}$. We use two odd primes $p\ne q$: circuits compute modulo $p$, and commitments lie over $R_q=R/qR$. Since $p$ is unramified, $R/p$ is the product of the *residue fields* $F=R/P$ over the primes $P\mid p$. A tilde is the centered lift $R/p\to R$, and $\langle\cdot,\cdot\rangle$ is the bilinear product over the ring at hand.

The norm $\Vert\cdot\Vert$ is the Euclidean norm of the coefficient vector, except in the integer instance below, where it is the maximum norm. For $D\ge 2$ the field $\mathbb{K}$ has $D/2$ complex *places* $v$, its embeddings into $\mathbb{C}$ up to conjugation. We write $z_v$ for the coordinatewise embedding of $z\in\mathbb{K}^m$, and $|z_v|$ for its Hermitian norm. Then

```math
\Vert z\Vert^2=\mathrm{mean}_v|z_v|^2,\qquad\mathrm{op}(z)=\max_v|z_v|\le\sqrt{D/2}\,\Vert z\Vert.
```

The norm of an ideal or an element is $\mathrm{N}$, so that $\mathrm{N}(a)=\prod_v|a_v|^2$.

### Statements as polynomial identities

An *assignment* $w\in(R/p)^m$ defines $\nu$ polynomials, whose coefficients are linear in $w$:

```math
a_b(W)=\sum_{j<N_b}\langle\phi_{bj},w\rangle W^j,\qquad b=1,\ldots,\nu.
```

The $C=\sum_bN_b$ vectors $`\phi_{bj}`$ are the rows of a matrix $\Phi$ common to all leaves. The *positions* $J=(b,j)$ are ordered lexicographically and numbered $0,\ldots,C-1$. Those of one polynomial form a *block*, and $(b,N_b-1)$ is the *top* of block $b$.

The identity for a statement $x$ is a polynomial $V(x,W,y)$ over $R/p$, such that $`V(x,W,(a_b(W))_b)`$ has degree at most $\Delta$ in $W$ for every $w$. A *witness* for $x$ is an assignment that makes this polynomial in $W$ zero. The extractor will need $M=\max(\Delta+1,\max_bN_b)$ points.

Our running example is a quadratic arithmetic program ([Gennaro, Gentry, Parno and Raykova](https://eprint.iacr.org/2012/215)). Take $N$ gates, $N$ points of $R/p$ whose differences are units, and their vanishing polynomial $\mathsf{z}(W)$. The assignment holds the private wires and the $N-1$ coefficients of a quotient. The polynomials $a_1$ and $a_2$ interpolate the private parts of the gates' inputs, and $a_3$ is the private part of the outputs plus $\mathsf{z}$ times the quotient. With $x_1,x_2,x_3$ for the public parts,

```math
V=(y_1+x_1(W))(y_2+x_2(W))-y_3-x_3(W).
```

Then $C=4N-1$, $\Delta=2N-2$, $M=2N-1$ and $m\approx 2N$. Each residue field runs a separate circuit, and these circuits share no wire.

### Keys and challenges

There are two commitment keys, $A\in R_q^{(r+2)\times m}$ for assignments and $B\in R_q^{(r+2)\times(C-\nu)}$ for partial sums. The wider has $m'=\max(m,C-\nu)$ columns. Both are uniform, and are drawn after $\Phi$ and $V$ are fixed. Setup also fixes three *caps*: a depth $d$, a size $n$ and an order $`o_{\mathrm{max}}`$. The *size* of a tree counts its leaves, and its *order* is the greatest number of right turns on a path from the root.

The random oracle $G$ answers two kinds of query. A leaf query returns a *leaf challenge* $\rho\in R$ and a merge query returns a *merge challenge* $c\in R$, each an exact sample from a fixed distribution. We write $\mu$ for the largest probability that $\rho$ lies in a given class modulo a given $P$. A public test says which merge challenges are *admissible*. There are two instances.

- In the *integer instance*, $R=\mathbb{Z}$ and both challenges are uniform in $[0,2^k)$. We take $p>2^k$, so $\mu=2^{-k}$. Every challenge is admissible.
- In the *ring instance*, $D=256$. The merge challenge has the Gaussian distribution $\chi$ of Section B, with deviation $\sigma$ in each coefficient and typical norm $\tau=16\sigma\ge 120$. It is admissible if $\Vert c\Vert^2\le L^2=1.3\tau^2$. The leaf challenge has $\Vert\rho\Vert\le L_2$, and its coefficients have 1-norm at most $L_1$.

For $p\equiv\pm 3\bmod 8$ the ring instance has two residue fields, each the quotient of $`\mathbb{F}_p[X]`$ by an irreducible polynomial of degree 128. So polynomials of degree below 128 with coefficients in $(-p/2,p/2)$ are distinct modulo each $P$. If $\rho$ is uniform on a set of them, $\mu$ is one over the size of the set.

Every input of $G$ starts with a tag for its role and a description of the scheme, and our formulas omit both. The description holds $A,B,\Phi,V,D,r,p,q$, the distributions of the challenges, $L$, the norm bound $\beta_0$ below, the caps, the name of the instance and, in the hashed scheme of Section E, its hash $\mathsf{h}$. A digest of these will also do.

The theorems take the keys to be uniform. Keys expanded by an oracle are also allowed, if the oracle's input consists of a key tag and all the other parameters. The reduction then programs that oracle. The proof does not handle a seed reused under two matrices $\Phi$. In the closing corollary of Section D, the adversary chooses the parameters from a finite family of sets with the merge property, and $G$ reads the full description. The largest error in the family, with LWE taken against algorithms that get advice, plus the chance that a query guesses the keys, is then multiplied by the number of sets whose keys are asked for.

### The algorithms

A proof has a public right-hand side $T$, its *syndrome*, and a short solution $Z$, its *body*.

**Leaf.** Commit to the witness as $t_w=A\tilde{w}$, and put $\rho=G(x,t_w)$. Run Horner's rule modulo $p$,

```math
u_{b,N_b-1}=0,\qquad u_{b,j-1}=\langle\phi_{bj},w\rangle+\rho u_{bj},
```

which ends in $`y_b=u_{b,-1}=a_b(\rho)`$. Let $u\in(R/p)^{C-\nu}$ hold the partial sums at the positions that are not tops, and commit to it as $t_u=B\tilde{u}$. With $y$ listing all $\nu$ values $y_b$, the syndrome and the body are

```math
T=(T^w,T^u,T^{\rho},Y)=(t_w,t_u,\rho t_u,y),\qquad Z=(Z^w,Z^u,Z^{\rho})=(\tilde{w},\tilde{u},\rho\tilde{u}).
```

The body is a vector over $R$, and is never reduced.

**Mergeable proofs.** A mergeable proof is a binary tree and one body. Each end of the tree is of one of two kinds. An *active leaf* $(x,t_w,t_u,y)$ claims a statement, and has size 1 and order 0. A *cut item* $(T,n',o')$ claims nothing: it is a bare syndrome, with a declared size $n'\ge 1$ and order $o'\ge 0$. An inner node holds a nonce. With subscripts 0 and 1 for its left and right child, its challenge, syndrome, size and order are

```math
c=G(T_0,T_1,\text{nonce}),\qquad T=T_0+cT_1,\qquad n'=n'_0+n'_1,\qquad o'=\max(o'_0,o'_1+1),
```

where $Y$ is read modulo $p$ and the rest of $T$ modulo $q$. Repeated and overlapping subtrees are allowed, and are counted each time.

**Merge.** Put the proof of larger size on the left. Pick a fresh nonce, one never queried with these syndromes, and set $Z=Z_0+cZ_1$. Repeat until $c$ is admissible and $Z$ passes the norm test below. Nothing is sent but the nonce.

**Cut.** Replace a subtree by the cut item that holds its syndrome, size and order. The body is unchanged.

**Check.** Recompute all challenges and the root's $(T,n',o')$, and require the following.

1. *Shape.* The root has $n'\le n$ and $`o'\le o_{\mathrm{max}}`$. At each inner node, $`n'_0\ge n'_1`$ and $c$ is admissible. Each active leaf has depth at most $d$.
2. *Identity.* Each active leaf has $V(x,\rho,y)=0$.
3. *Commitments.* $AZ^w=T^w$, $BZ^u=T^u$ and $BZ^{\rho}=T^{\rho}$ modulo $q$.
4. *Horner's rule.* For every $J=(b,j)$, $`Z_{b,j-1}^u=\langle\phi_J,Z^w\rangle+Z_J^{\rho}`$ modulo $p$. Here $`Z_{b,-1}^u`$ is read as $Y_b$, and $Z^{\rho}$ at a top as 0.
5. *Norm.* $\Vert Z\Vert\le\beta(n',o')$.

The *budget* $\beta(n',o')$ follows the growth of honest bodies from a leaf's bound $\beta_0$. In the integer instance $\beta(n',o')=n'2^{ko'}\beta_0$, with $\beta_0=2^kp/2$. In the ring instance, with $\mathsf{x}=2\tau^2$,

```math
\beta(n',o')^2=\beta_0^2\min\big(n'\mathsf{x}^{o'},\,(n')^{\log_2(1+\mathsf{x})}\big),\qquad\beta_0^2=\frac{(p-1)^2}{4}D\big(m+(1+L_1^2)(C-\nu)\big).
```

Put $`\beta=\beta(n,o_{\mathrm{max}})`$, which bounds the norm of every accepted body.

### Games and assumptions

**Completeness.** A merger works with other people's proofs, so merging must succeed even on inputs that were made maliciously. In the *completeness game*, an adversary outputs two proofs that pass Check and whose merge respects the three caps. Merge must end in a proof that passes Check.

**Knowledge.** In the *knowledge game*, an adversary gets the keys, queries $G$ and outputs a proof. It runs in time $t_A$ and makes at most $Q$ distinct queries, both counting Check. A *target rule* is an efficient function of the public data that picks one active leaf, the *target*, of an accepted proof. An extractor runs the adversary, answers $G$ and may rewind. It has no trapdoor, and its first run is distributed as the real game. The *error* is the probability that the first run is accepted and the extractor outputs no witness for the target's statement. In the *all-leaves game* it must output a witness for every active leaf. Neither game asks that the witness open $t_w$.

**Assumptions.** The main assumption is decision LWE for $D=1$, and otherwise decision Module-LWE ([Langlois and Stehlé](https://eprint.iacr.org/2012/090)). The noise is a narrow Gaussian, as in the homomorphic encryption standard ([Albrecht et al.](https://eprint.iacr.org/2019/939)). Let $A_0\in R_q^{r\times m'}$ and $\mathsf{s}\in R_q^r$ be uniform, and let $e\in R^{m'}$ have independent discrete Gaussian coefficients of parameter $\sigma_e\sqrt{2\pi}$. We call $e$ *bounded* if all its coefficients are at most $B_e$ in size (for $D=1$), or if $\mathrm{op}(e)\le B_eD\sqrt{m'/2}$ (for $D\ge 2$), and we write $\varepsilon_e$ for the probability that it is not.

$`\mathrm{Adv}_{\mathrm{LWE}}(t)`$ is $\varepsilon_e$ plus the best advantage, in time $t$, in telling $(A_0,\mathsf{s}^{\top}A_0+e)$ from uniform. So it also bounds the advantage for noise that is conditioned on being bounded. Dropping columns covers the narrower key.

$`\mathrm{Adv}_{\mathrm{SIS}}(t)`$ is the best probability of finding $z\ne 0$ with $\Vert z\Vert\le 2\beta$ and $Az=0$ or $Bz=0$. This is Module-SIS, and only Lemma 3(ii) uses it. $`\mathrm{Adv}_{\mathrm{CR}}(t)`$ is the usual advantage against the collision resistance of $\mathsf{h}$.

## B. Gaussian challenges and completeness

In the ring, a merge challenge must be unlikely to fall in a given coset of an ideal, and also unlikely to land near given points at the complex places. A discrete Gaussian lets us bound both at once.

Let $\varrho_s(z)=\exp(-\pi\Vert z\Vert^2/s^2)$. The distribution $\chi$ on $R=\mathbb{Z}^D$ is proportional to $`\varrho_{\hat{s}}`$, with $\hat{s}=\sigma\sqrt{2\pi}$. Put $\tau^2=D\sigma^2$, so that $`\varrho_{\hat{s}}(c)=\exp(-\sum_v|c_v|^2/\tau^2)`$. For a full lattice $\Lambda\subset\mathbb{R}^D$ with dual $`\Lambda^{*}`$, Poisson summation gives

```math
\varrho_s(\Lambda+z)\le\varrho_s(\Lambda)=s^D\det(\Lambda)^{-1}\varrho_{1/s}(\Lambda^{*}).
```

For $D=256$ put $K_0=D\log_2(\hat{s}/7.2)$. With all $t_v=0$, the next lemma says that a coset of an ideal $\mathfrak{a}$ has mass at most $1.02/\mathrm{N}\mathfrak{a}$, nearly as if $c$ were uniform, for norms up to $2^{K_0}$. A positive $t_v$ asks in addition that $c$ be close to $z_v$ at the place $v$.

**Lemma 1 (weighted cosets).** Let $D=256$. For an ideal $\mathfrak{a}\ne 0$, $a\in R$, $z_v\in\mathbb{C}$, $t_v\ge 0$ and $\eta=\log_2\mathrm{N}\mathfrak{a}+\sum_v\log_2(1+t_v\tau^2)$,

```math
\mathbb{E}_{c\sim\chi}\Big[1(c\in a+\mathfrak{a})\prod_v\mathrm{e}^{-t_v|c_v-z_v|^2}\Big]\le 1.02\,\max(2^{-\eta},2^{-K_0})\prod_v\mathrm{e}^{-t_v|z_v|^2/(1+t_v\tau^2)}.
```

This is Lemma 3 of [height extraction for lattice folds](lattice-fold-height-extraction.md), at degree 256, and it is proved there. Completing the square turns the left side into the Gaussian mass of a coset of $\mathfrak{a}$, stretched at each place. The dual of a stretched ideal has no unusually short vectors, so Poisson summation bounds that mass through the determinant alone.

Section F will steer challenges by their classes modulo 2, and needs the following property. A distribution on $R^t$ is *balanced* with constants $(\vartheta,\tau')$ if it is invariant under changing the sign of any one coefficient, every class modulo 2 has mass at least $\vartheta 2^{-tD}$, and $\mathbb{E}[\Vert c\Vert^2\mid\text{class}]\le t\tau^{\prime 2}$ for every class.

**Lemma 2 (moments and tails).**

- (i) For $c\sim\chi$, $\mathbb{E}\Vert c\Vert^2\le\tau^2$. For $D=256$, $c$ is admissible except with probability 0.0081, and admissible challenges have $\mathrm{op}(c)\le 13\tau$.
- (ii) Let $\sigma\ge 4$ and $tD\le 2^{20}$. Then $\chi^t$ is balanced with $\vartheta=0.99$ and $\tau^{\prime 2}=1.01\tau^2$. For $D=256$, so is $\chi$ conditioned on being admissible.
- (iii) If the distribution of $c\in R^t$ is invariant under single sign changes, then $\mathbb{E}c=0$ and $\mathbb{E}\Vert cz^{\top}\Vert^2=\mathbb{E}\Vert c\Vert^2\cdot\Vert z\Vert^2$ for every $z\in\mathbb{K}^m$. This applies to a balanced distribution conditioned on any union of classes modulo 2.
- (iv) For $D\ge 2$ and $\sigma_e^2\le DB_e^2/4$, $\varepsilon_e\le\frac{D}{2}(2/\mathrm{e})^{m'}$. For $D=1$, $\varepsilon_e\le 2m'\mathrm{e}^{-B_e^2/2\sigma_e^2}$.

*Proof.* (i) The coefficients are independent. For one coefficient $c_j$ and real $y$, completing the square gives

```math
\mathbb{E}\,\mathrm{e}^{yc_j}=\mathrm{e}^{\sigma^2y^2/2}\varrho_{\hat{s}}(\mathbb{Z}-\sigma^2y)/\varrho_{\hat{s}}(\mathbb{Z})\le\mathrm{e}^{\sigma^2y^2/2}.
```

The second-order term at $y=0$ gives $\mathbb{E}c_j^2\le\sigma^2$. For a standard normal $\Gamma$ we have $`\mathrm{e}^{\theta c_j^2}=\mathbb{E}_{\Gamma}\,\mathrm{e}^{\sqrt{2\theta}\Gamma c_j}`$, so $`\mathbb{E}\,\mathrm{e}^{\theta\Vert c\Vert^2}\le(1-2\theta\sigma^2)^{-D/2}`$. Markov's inequality at $2\theta\sigma^2=1-1/1.3$ bounds the tail by $`(1.3\,\mathrm{e}^{-0.3})^{128}<0.0081`$. Finally $`\sqrt{128\cdot 1.3}<13`$.

(ii) Poisson summation gives $`\varrho_{\hat{s}}(2\mathbb{Z}+y)\in\frac{\hat{s}}{2}[1-\varepsilon,1+\varepsilon]`$ for all real $y$, with $`\varepsilon=2\sum_{j\ge 1}\mathrm{e}^{-\pi^2\sigma^2j^2/2}<2^{-112}`$. So each parity of a coefficient has mass at least $(1-2\varepsilon)/2$, and given its parity, $`\mathbb{E}\,\mathrm{e}^{yc_j}\le(1+3\varepsilon)\mathrm{e}^{\sigma^2y^2/2}`$. Both parity classes are symmetric, so $`y^2\,\mathbb{E}c_j^2/2\le\mathbb{E}\cosh(yc_j)-1`$. At $\sigma^2y^2/2=10^{-3}$ this bounds the conditional variance by $1.001\sigma^2$. The tail bound of (i) holds in each class up to a factor $(1+3\varepsilon)^D$, so it is below 0.0082 there. Conditioning on admissibility therefore keeps at least 0.9918 of each class's mass, and divides second moments by no less than that. It also keeps the sign invariance.

(iii) Each coefficient has mean 0, and distinct coefficients are uncorrelated. Row $\iota$ of $cz^{\top}$ is $`\sum_jc_{\iota,j}X^jz`$, and $\Vert X^jz\Vert=\Vert z\Vert$. Sign changes fix every class modulo 2.

(iv) We have $|e_v|^2=\Vert\mathsf{E}e\Vert^2$ for a real matrix $\mathsf{E}$ with $2m'$ orthogonal rows of squared length $D/2$. As in (i), $`\mathbb{E}\,\mathrm{e}^{\theta|e_v|^2}\le(1-\theta\sigma_e^2D)^{-m'}`$. Markov's inequality at $\theta\sigma_e^2D=1/2$ bounds $\Pr[|e_v|^2>2\sigma_e^2Dm']$ by $(2/\mathrm{e})^{m'}$, and $2\sigma_e^2Dm'\le B_e^2D^2m'/2$. Sum over the places. For $D=1$ use the displayed bound of (i). ∎

We can now show that merging works. Merge may also count its nonces up from zero, which makes them much shorter. The adversary can then see the challenges before it hands over the bodies. But to choose a body that defeats them it would need two bodies for one syndrome, which would solve Module-SIS, or a search over many syndromes.

**Lemma 3 (completeness).**

- (i) An honest leaf passes Check, and Cut preserves Check. In the completeness game each try of Merge succeeds with probability 1 in the integer instance. In the ring instance it succeeds with probability at least 0.245, so Merge takes at most 4.1 tries on average.
- (ii) Let Merge count nonces $0,1,2,\ldots$ instead, and let the adversary run in time $t_A$ with $Q$ queries, both counting Merge. The first $j$ tries all fail with probability at most $`0.755^j\,Q+\sqrt{Q\,\mathrm{Adv}_{\mathrm{SIS}}(2t_A)}`$.

In the hashed scheme of Section E, add $`\mathrm{Adv}_{\mathrm{CR}}(2t_A)`$ to $`\mathrm{Adv}_{\mathrm{SIS}}`$. Both parts then hold except with a further probability $`\mathrm{Adv}_{\mathrm{CR}}(t_A)`$.

*Proof.* (i) A leaf's equations are Horner's rule, and $V(x,\rho,y)=0$ holds for a witness. Its norm is at most $\beta_0$, because $\Vert\rho\tilde{u}\Vert$ is at most $L_1\Vert\tilde{u}\Vert$ in the ring and $2^kp/2$ over $\mathbb{Z}$. Cut changes no recomputed value. For Merge, the equations on $Z$ are $R$-linear in $(Z,T)$, so only admissibility and the norm remain. Write $`\beta_{(0)},\beta_{(1)}`$ for the children's budgets. Over $\mathbb{Z}$, the rule for $o'$ gives $`\beta_{(0)}+2^k\beta_{(1)}\le\beta(n',o')`$.

In the ring, consider the event that $c$ is admissible and $`\Vert cZ_1\Vert^2\le\mathsf{x}\beta_{(1)}^2`$. By Lemma 2 and Markov's inequality its mass is at least $1/2-0.0081$. It is invariant under $c\mapsto-c$, which negates the cross term of $\Vert Z_0+cZ_1\Vert^2$. So with probability at least 0.245, $c$ is admissible and the squared norm is at most $`\beta_{(0)}^2+\mathsf{x}\beta_{(1)}^2`$.

This is within both terms of the minimum in the budget. For the first, $`n'_0\mathsf{x}^{o'_0}+n'_1\mathsf{x}^{o'_1+1}\le n'\mathsf{x}^{o'}`$. For the second, put $\gamma=\log_2(1+\mathsf{x})\ge 1$. The function $(a+b)^{\gamma}-a^{\gamma}$ increases in $a$ and equals $\mathsf{x}b^{\gamma}$ at $a=b$, and $`n'_0\ge n'_1`$.

(ii) We use reruns as in Section D. The *prefix* at a query $f$ is everything fixed before its answer, and a *rerun* keeps the prefix and draws fresh answers from there on. Let $W(f)$ be the event that the outputs are valid and $f$ is the first query that names their pair $(T_0,T_1)$. Let $`\mathsf{p}_f`$ be its probability given the prefix.

Given the prefix, draw bodies $`Z'_0,Z'_1`$ from an independent rerun conditioned on $W(f)$. In the real run, the $j$ challenges of this pair are drawn at or after $f$, independently of those bodies. As in (i), each has probability at least 0.245 of being admissible with $`\Vert Z'_0+cZ'_1\Vert^2\le\Vert Z'_0\Vert^2+\mathsf{x}\Vert Z'_1\Vert^2`$. Such a challenge passes if the real run's bodies are $`Z'_0,Z'_1`$. Summing over $f$ gives the first term.

Let $`\mathsf{d}_f`$ be the probability, given the prefix, that two runs conditioned on $W(f)$ have different bodies. Their difference gives a short kernel vector, so one run and one rerun show that $`\sum_f\mathbb{E}[\mathsf{p}_f^2\mathsf{d}_f]\le\mathrm{Adv}_{\mathrm{SIS}}(2t_A)`$. Cauchy–Schwarz then bounds $`\sum_f\mathbb{E}[\mathsf{p}_f\mathsf{d}_f]`$ by the second term.

In the hashed scheme, different syndromes under one query give a collision. So does a merged proof that Check rejects because a digest has two preimages in it. ∎

A merger cannot see which nonces others have queried. After $Q$ queries, a random nonce of $\mathsf{l}$ bits is fresh except with probability at most $Q2^{-\mathsf{l}}$, so each try in (i) loses at most that much.

## C. Planted rows and the merge property

An accepted body lets the reduction decrypt its planted functions at the root, where they satisfy one equation of Horner's rule. This section carries both facts down to the leaves: the functions can still be decrypted, and the equation still holds. We work in one residue field $F=R/P$ throughout.

### Planting and reading

Let $A_0$ be the first $r$ rows of either key. Its last two rows are *slots*. A slot is *planted* with a vector $\psi$ over $F$ if it equals

```math
\mathsf{s}^{\top}A_0+pe+\tilde{\psi},
```

with its own secret $\mathsf{s}$ and bounded noise $e$. Here $\tilde{\psi}$ lifts the vector over $R/p$ that is $\psi$ in $F$ and 0 in the other residue fields.

Changing one slot from planted to uniform costs $`\mathrm{Adv}_{\mathrm{LWE}}`$. This holds even given the secrets of all other slots, and any data that determine $\psi$ independently of $A_0$. Given an LWE instance $(A_0,\mathsf{b})$, the reduction puts $p\mathsf{b}+\tilde{\psi}$ in the slot and samples the rest, which works because $p$ is a unit modulo $q$.

To read a commitment $t\in R_q^{r+2}$, we take its *phase* $`\mathrm{ph}(t)=t_{\mathrm{slot}}-\mathsf{s}^{\top}t_{1..r}`$, as in LWE decryption. This map is $R$-linear. If $t=Az$, the phase is $\langle pe+\tilde{\psi},z\rangle$ modulo $q$. That product is an element of $R$, and modulo $P$ it is the planted function $\langle\psi,z\rangle$.

One step of the walk reads five such products: two of $Z^w$, two of $Z^u$ and one of $Z^{\rho}$. When $\Vert Z\Vert\le\beta$, the vector of the five has norm at most

```math
\Theta=\Big\lceil m'\Big(pB_e+\frac{p-1}{2}\Big)\beta\Big\rceil\quad\text{(integer instance)},\qquad\Theta=\Big\lceil D\sqrt{m'}\Big(pB_e+\frac{p-1}{2}\Big)\beta\Big\rceil\quad\text{(ring instance)}.
```

To see this in the ring, put $g=pe+\tilde{\psi}$. Then $\Vert\langle g,z\rangle\Vert\le\mathrm{op}(g)\Vert z\Vert$ and $`\mathrm{op}(g)\le p\,\mathrm{op}(e)+\sqrt{D/2}\,\Vert\tilde{\psi}\Vert\le D\sqrt{m'/2}\,(pB_e+\frac{p-1}{2})`$, and each part of $Z$ is used at most twice.

### Fractions, level by level

Below the root, phases will be fractions, and these must make sense both modulo $q$ and modulo $P$. So let $`R_{*}\subset\mathbb{K}`$ be the ring of elements whose valuation is non-negative at $P$ and at every prime over $q$. It maps onto $R_q$ and onto $F$, and an element of $R$ that maps to $0\in R_q$ lies in $qR$. A vector $`s\in R_{*}^{\,l}`$ *represents* its image $`\delta\in R_q^{\,l}`$, as $2/3$ represents 68 modulo 101. Its denominator is the ideal $`\mathrm{den}(s)=\{a\in R:as\text{ integral}\}`$.

Each instance fixes nested sets of vectors over $`R_{*}`$, the *levels* $0,\ldots,d$. Level $i$ holds the fractions that we allow at $i$ merges below the root. Each level is closed under deleting coordinates, and level 0 contains all integral vectors of norm at most $\Theta$.

An instance has the **merge property**, with error $\kappa$ and time $t_D$, if the following hold.

- (a) *Uniqueness.* An element of $R_q$ has at most one representative of level $d$. If $(s,s')$ has level $d$ and represents $(\delta,\rho\delta)$ for a leaf challenge $\rho$, then $s'=\rho s$.
- (b) *Descent.* Fix $`\delta_0,\delta_1\in R_q^{\,l}`$, $Y_0,Y_1\in F^{\nu}$ and an $F$-linear form $\ell$ on $F^l\times F^{\nu}$. There is a set Bad of merge challenges, of mass at most $\kappa$, such that the following holds for admissible $c$ outside Bad and every $`i<d`$. If $\delta_0+c\delta_1$ has a level-$`i`$ representative $s$ with $\ell(s,Y_0+cY_1)=0$, then $\delta_0,\delta_1$ have level-$`(i+1)`$ representatives $s_0,s_1$ with $\ell(s_0,Y_0)=\ell(s_1,Y_1)=0$.
- (c) *Decoding.* For $\delta\in R_q$, let $\mathrm{Dec}(\delta)\in F$ be the image of its level-$`d`$ representative, undefined if there is none. It is computable in time $t_D$.

In (b), $\delta_0$ and $\delta_1$ will be the phases of the two children, and $\ell$ the equation of Horner's rule. The children are fixed before $c$ is drawn, and so is the set Bad. This is why Theorem 1 never rewinds a merge. We only argue about what other challenges would have done, and never have to run them.

The argument starts as in the opening example. Two challenges that work determine a line, and a third that works lies on the same line unless some arithmetic wraps around $q$.

**Lemma 4 (line step).** Fix the data of (b) and $`i<d`$. Let $\mathcal{S}$ be the set of admissible $c$ that meet the hypothesis of (b), with chosen representatives $s(c)$. Suppose that $c,c'\in\mathcal{S}$ and $c-c'$ is a unit of $`R_{*}`$. Put

```math
s_1=\frac{s(c)-s(c')}{c-c'},\qquad s_0=s(c)-cs_1.
```

Then $s_0,s_1$ represent $\delta_0,\delta_1$, and $\ell(s_0,Y_0)=\ell(s_1,Y_1)=0$. For $c''\in\mathcal{S}$, the vector $\zeta=(c'-c'')s(c)+(c''-c)s(c')+(c-c')s(c'')$ represents 0, and $\zeta=0$ means that $s(c'')=s_0+c''s_1$.

*Proof.* The first claim follows by reducing modulo $q$. The polynomial $\ell(s_0,Y_0)+W\ell(s_1,Y_1)$ over $F$ vanishes at the two distinct images of $c$ and $c'$, so both its coefficients vanish. The three coefficients of $\zeta$ annihilate $(1,1,1)$ and $(c,c',c'')$. So $\zeta$ maps to 0 in $R_q$, and $\zeta=(c-c')(s(c'')-s_0-c''s_1)$. ∎

[Lean](../../lean/recursion/message-free-merges/PlantedWalk.lean) proves this lemma for any commutative ring in place of $`R_{*}`$, with any two ring maps as its reductions, the second into a field (`Walk.line_step`).

For each $i$ this leaves three cases.

- (I) No two elements of $\mathcal{S}$ differ by a unit. Put $\mathcal{S}$ into Bad.
- (II) Two of them do, and the pair $(s_0,s_1)$ that they give, fixed once and for all, has level $i+1$. The conclusion of (b) holds, and nothing is bad.
- (III) That pair is not of level $i+1$. Put $\mathcal{S}$ into Bad.

It remains to show that $\mathcal{S}$ has little mass in cases I and III, and case III is the real work. The formula for $s_1$ multiplies two denominators, so a direct bound would double their length at every level. We do better because a complicated line passes through few simple points. In the opening example the line is $(2c-1)/3$, which is an integer for only one challenge in three. With a much larger denominator, almost no challenge would cancel enough of it.

### Over the integers

Here the denominators may grow by $k$ bits at each level, the length of a challenge.

**Lemma 5 (integer instance).** Let level $i$ hold the vectors with a common denominator at most $2^{ik}$ and entries at most $S_i=2^{(k+2)i}\Theta$ in size. Let $q>2^{3dk+k+2}S_d$. Let $E(H)=-\sum\log_2(1-\mathsf{p}^{-1/2})$, summed over the first primes $\mathsf{p}=2,3,5,\ldots$ for as long as their product stays at most $2^H$. Then the merge property holds with polynomial $t_D$ and

```math
\kappa=d\big(4d\,2^{1-k/2}+2^{1-k/4+E(2dk)}\big),\qquad E(H)\le 10\sqrt{H}.
```

So for a security parameter $\lambda$, some $k=O(\lambda+d)$ gives $\kappa\le d2^{-\lambda}$. With $`p<2^{k+1}`$ we can take $`\log_2q=O(k(d+o_{\mathrm{max}})+\log_2(nm'B_e))`$.

*Proof.* We use repeatedly that an integer which is divisible by $q$ and smaller than $q$ in size is 0.

(a) Let $a,a'$ be the denominators. Apply that fact to $aa'(s-s')$, of size at most $2^{2dk+1}S_d$, and to $a(s'-\rho s)$, of size at most $2^{dk+k+1}S_d$.

(b) Distinct challenges differ by less than $p$ and $q$, hence by a unit, so case I has $|\mathcal{S}|\le 1$. Otherwise, the product of $\zeta$ with three denominators has entries below $`2^{3ik+k+1}S_i<q`$, so $\zeta=0$ and all of $\mathcal{S}$ lies on the line. The entries of $s_1$ are at most $2S_i$, and those of $s_0$ at most $`(1+2^{k+1})S_i\le S_{i+1}`$. So only the denominator can keep the pair out of level $i+1$.

Write $(s_0,s_1)=(e_0,e_1)/a$ in lowest terms. Then $`a<2^{(2i+1)k}\le 2^H`$ with $H=2dk$. A challenge $c$ cancels the factor $g_c=\gcd(a,e_0+ce_1)$, leaving $s(c)$ with denominator $a/g_c$. In case III we have $a>2^{(i+1)k}$, while $a/g_c\le 2^{ik}$ on $\mathcal{S}$. So $g_c>2^k$ on $\mathcal{S}$.

Such a large factor is rarely canceled. If $g$ divides both $g_c$ and $`g_{c'}`$, then it divides $(c-c')a$, $(c-c')e_1$ and $(c-c')e_0=c(e_0+c'e_1)-c'(e_0+ce_1)$, hence $c-c'$. So

```math
\Pr[g\mid g_c]\le\lceil 2^k/g\rceil 2^{-k}\le 2/\min(g,2^k).
```

A number $g_c>2^k$ either has a prime factor at least $2^{k/2}$ or, as we see by multiplying its prime factors one at a time, has a divisor in $[2^{k/2},2^k)$. At most $2H/k=4d$ primes of the first kind divide $a$, each with mass at most $2^{1-k/2}$. Divisors of the second kind have total mass at most

```math
2^{1-k/4}\sum_{g\mid a}g^{-1/2}\le 2^{1-k/4}\prod_{\mathsf{p}\mid a}(1-\mathsf{p}^{-1/2})^{-1}\le 2^{1-k/4+E(H)},
```

since replacing the primes of $a$ by the first primes lowers their product and raises each factor. Summing over $i$ gives $\kappa$. The sum in $E(H)$ has at most $H$ primes, the $j$-th is at least $j+1$, and $-\log_2(1-y)\le 5y$ for $0\le y\le 2^{-1/2}$. So $E(H)\le 5\cdot 2\sqrt{H}$.

(c) This is rational reconstruction. With $S=S_d$, Gauss reduction finds a shortest nonzero vector $(Sa',e')$ of the lattice $`\{(Sa,e):e\equiv a\delta\bmod q\}`$. If $s=e/a$ has level $d$ and represents $\delta$, then $(Sa,e)$ has Euclidean length at most $`\Xi=\sqrt{2}\,2^{dk}S<q`$, so $a'\ne 0$. Also $a'e-ae'$ is divisible by $q$, and by Cauchy–Schwarz its size is at most $`\Xi^2/S<q`$. So $s=e'/a'$, and we test this candidate against the definition. ∎

[Lean](../../lean/recursion/message-free-merges/PlantedWalk.lean) verifies one step of this proof: by `Walk.gcd_step`, a common divisor of $g_c$ and $`g_{c'}`$ divides $c-c'$.

Since the larger proof goes on the left, a tree without cuts has order at most $\log_2n$. With that cap, $\log_2q=O((\lambda+d)(d+\log_2n)+\log_2(m'B_e))$. The constants are poor, however, since each level costs $4k+2$ bits of $q$.

### In the ring

The ring does much better, because the ideal $qR$ has norm $q^D$. A denominator can gain a few hundred bits of norm at each level, and cost only a few bits of $q$. But there is a second way for a fraction to be complicated. Two challenges may nearly agree at a complex place, and dividing by their difference then makes the fraction large there. We count both kinds of complexity, in bits, by one *height*. For $D=256$, a scale $S>0$ and $s\in\mathbb{K}^l$, it is

```math
h_S(s)=\log_2\mathrm{N}\,\mathrm{den}(s)+\sum_v2\log_2^{+}(|s_v|/S).
```

The next lemma says that $s_0+cs_1$ is rarely $k$ bits lower than the pair $(s_0,s_1)$, if we measure the pair at 16 times the scale. It is a form of the drop lemma in Section B of [height extraction for lattice folds](lattice-fold-height-extraction.md). For a sense of size, Section G uses $k$ from 227 to 309 to get an error of $2^{-165}$.

We first need some constants. For a prime $\mathfrak{p}$, let $`e_{\mathfrak{p}}(s)=\max(0,-\min_j\mathrm{ord}_{\mathfrak{p}}s_j)`$ be its exponent in $\mathrm{den}(s)$. The prime over 2 has norm 2. Every other prime is called *odd*, and has norm $1\bmod 512$. That norm is at least $N_0=7681$, the least such prime power.

Put $\alpha_0=0.7$, $\eta_0=0$ and $\eta_i=\log_2(1+512\alpha_04^{i-1})$ for $i\ge 1$, so that $`\eta_1<10`$. Fix $`0<k_{*}\le K_0-10`$. For $H>0$ and $`0<\theta<1`$ put $n_H=H/\log_2N_0+1$, $`\mathcal{Z}_0=(1+N_0^{\theta-1})^{n_H}/(1-2^{\theta-1})`$, and

```math
\mathcal{Z}_1(\theta)=\mathcal{Z}_0\Big(1+\mathrm{e}^{\alpha_0}\sum_{i\ge 1}4^{i\theta}2^{-\eta_i}\Big)^{D/2},\qquad\mathcal{Z}_2(\theta)=\mathcal{Z}_0\Big(1+\mathrm{e}^{\alpha_0}\sum_{i\ge 1}2^{-(1-\theta)\eta_i}\Big)^{D/2},
```

```math
\kappa(H,k)=1.02\min_{\theta}2^{-\theta k}\mathcal{Z}_1(\theta)+1.02\,(1+n_H2^{-10})\min_{\theta}2^{-\theta k_{*}}\mathcal{Z}_2(\theta).
```

**Lemma 6 (drop).** Let $\tau\ge 120$, $s=(s_0,s_1)$ with $s_0,s_1\in\mathbb{K}^l$, $\mathsf{w}(c)=s_0+cs_1$, and $H=h+k$. If $`h_{16S}(s)>H`$, then

```math
\Pr_{c\sim\chi}[c\text{ admissible},\ h_S(\mathsf{w}(c))\le h]\le\kappa(H,k).
```

A challenge lowers the height by canceling part of the denominator, which puts it in one coset, or by landing near a particular point at some places. We record how much of each it does as a *pattern*. Lemma 1 bounds the probability of one pattern, and we sum over patterns as in a Chernoff bound.

*Proof.* **Patterns.** The denominator may be huge, so we first trim it. Delete prime factors of $\mathrm{den}(s)$ one at a time, while some deletion keeps the norm at least $2^H$, and call the result $`\mathfrak{d}=\prod\mathfrak{p}^{e'_{\mathfrak{p}}}`$. Either nothing was deleted or $\mathrm{N}\mathfrak{d}\ge 2^H$. Removing any one factor of $\mathfrak{d}$ leaves a norm below $2^H$, so $\mathfrak{d}$ has at most $n_H$ odd factors, with multiplicity. The part of it that $c$ cancels is $`\mathfrak{a}(c)=\prod\mathfrak{p}^{j_{\mathfrak{p}}(c)}`$, where $`j_{\mathfrak{p}}(c)=\max(0,e'_{\mathfrak{p}}-e_{\mathfrak{p}}(\mathsf{w}(c)))`$.

If $s_1\ne 0$, write $`s_{0,v}=-z_vs_{1,v}+s_v^{\perp}`$ with $s_v^{\perp}$ orthogonal to $`s_{1,v}`$. So $z_v$ is the value of $c_v$ that makes $`\mathsf{w}_v`$ smallest. Call $v$ *far* if $|z_v|^2>200\tau^2$, and put $r_v^2=\max(\tau^2/512,(1+|z_v|^2)/256)$. Let $i_v(c)=0$ if $s_1=0$ or $v$ is far. Otherwise let $i_v(c)=\lceil\log_2^{+}(r_v/|c_v-z_v|)\rceil$, which may be infinite.

A pattern is $\Pi=(\mathfrak{a},(i_v))$ with $\mathfrak{a}\mid\mathfrak{d}$, and patterns are ordered coordinatewise. The pattern of $c$ is $\Pi(c)=(\mathfrak{a}(c),(i_v(c)))$. Let $n(\Pi)$ count the places with $i_v>0$. We measure the height that a pattern removes, and its rarity, by

```math
\mathrm{gain}(\Pi)=\log_2\mathrm{N}\mathfrak{a}+\sum_v2i_v,\qquad\eta(\Pi)=\log_2\mathrm{N}\mathfrak{a}+\sum_v\eta_{i_v}.
```

**The event forces a gain of at least $k$.** Let $c$ be admissible. For $s_1\ne 0$ we have $`|\mathsf{w}_v|^2=|c_v-z_v|^2|s_{1,v}|^2+|s_v^{\perp}|^2`$ and $`|s_v|^2=(1+|z_v|^2)|s_{1,v}|^2+|s_v^{\perp}|^2`$, so

```math
|s_v|/|\mathsf{w}_v|\le\max\big(1,\sqrt{1+|z_v|^2}/|c_v-z_v|\big).
```

If $v$ is not far this is at most $16\cdot 2^{i_v}$, since $\sqrt{1+|z_v|^2}\le 16r_v$. If $v$ is far, then $|c_v-z_v|\ge|z_v|-13\tau\ge 0.08|z_v|$, so the ratio is below 13. If $s_1=0$, then $`|s_v|=|\mathsf{w}_v|`$. In every case $`\log_2^{+}(|s_v|/16S)\le\log_2^{+}(|\mathsf{w}_v|/S)+i_v`$. Also $`\mathrm{N}\mathfrak{d}\le\mathrm{N}\mathfrak{a}(c)\,\mathrm{N}\,\mathrm{den}(\mathsf{w})`$. So

```math
H=\min(h_{16S}(s),H)\le\log_2\mathrm{N}\mathfrak{d}+\sum_v2\log_2^{+}(|s_v|/16S)\le h_S(\mathsf{w})+\mathrm{gain}(\Pi(c)).
```

**One pattern.** For finite $\Pi$ we claim that

```math
\Pr[\Pi\le\Pi(c)]\le 1.02\,\mathrm{e}^{\alpha_0n(\Pi)}\max(2^{-\eta(\Pi)},2^{-K_0}).
```

Take the primes first, and let $`j_{\mathfrak{p}}(c),j_{\mathfrak{p}}(c')\ge j\ge 1`$. Then $\mathsf{w}=\mathsf{w}(c)$ and $\mathsf{w}'=\mathsf{w}(c')$ have exponent at most $`e'_{\mathfrak{p}}-j`$, and so has $`(c-c')s=(c\mathsf{w}'-c'\mathsf{w},\ \mathsf{w}-\mathsf{w}')`$. Some coordinate of $s$ has valuation $`-e_{\mathfrak{p}}(s)\le-e'_{\mathfrak{p}}`$, so $`\mathrm{ord}_{\mathfrak{p}}(c-c')\ge j`$. Hence the event $\mathfrak{a}\mid\mathfrak{a}(c)$ lies in one coset of $\mathfrak{a}$.

Now take the places. If $i_v(c)\ge i\ge 1$, then $v$ is not far and $`|c_v-z_v|<r_v2^{-(i-1)}`$. So $1\le\mathrm{e}^{\alpha_0}\mathrm{e}^{-t_v|c_v-z_v|^2}$ for $t_v=\alpha_04^{i-1}/r_v^2$, and we apply Lemma 1 with these weights. Where $r_v^2=\tau^2/512$, we get $\log_2(1+t_v\tau^2)=\eta_i$, as the claim needs.

At the other places the radius $r_v$ is larger, but $z_v$ lies further out in the Gaussian's tail, and the last factor of Lemma 1 makes up the difference. Put $y=|z_v|^2/\tau^2\le 200$ and $y'=y+\tau^{-2}>1/2$. Then $\mathsf{t}=t_v\tau^2=256\alpha_04^{i-1}/y'\ge 179.2/y'$ and $2^{\eta_i}=1+2y'\mathsf{t}$. The last factor at $v$ is $\mathrm{e}^{-y\mathsf{t}/(1+\mathsf{t})}\le\mathrm{e}^{-\varphi}$, where $\varphi=179.2y/(y'+179.2)$ increases in $y$. For $y'\le 10$ we have $\varphi\ge 0.947y'-10^{-4}\ge\ln 2y'$, since $0.947y'-\ln 2y'$ has minimum $1-\ln(2/0.947)>0.25$. For $10\le y'\le 201$ we have $\varphi>9>\ln 402$. So the factor is at most $1/(2y')\le(1+\mathsf{t})/(1+2y'\mathsf{t})$. It turns $1/(1+\mathsf{t})$ into $2^{-\eta_i}$, and against $2^{-K_0}$ it is at most 1. This proves the claim.

**Low patterns.** These have $`\eta<k_{*}`$. The sum $`\sum_{\Pi}\mathrm{e}^{\alpha_0n}2^{\theta\,\mathrm{gain}-\eta}`$ over all finite patterns factorizes. The prime over 2 gives at most $1/(1-2^{\theta-1})$. An odd prime gives $1+y+\ldots+y^{e'}\le(1+y)^{e'}$ with $y\le N_0^{\theta-1}$. Each place gives the bracket of $`\mathcal{Z}_1`$. So

```math
\Pr[\mathrm{gain}(\Pi(c))\ge k,\ \eta(\Pi(c))<k_{*}]\le 1.02\cdot 2^{-\theta k}\mathcal{Z}_1(\theta).
```

In the same way $`\sum_{\Pi}\mathrm{e}^{\alpha_0n}2^{-(1-\theta)\eta}\le\mathcal{Z}_2(\theta)`$.

**High patterns.** The bound for one pattern stops improving at $2^{-K_0}$, so we catch a rare pattern when it first crosses $`k_{*}`$. If $`\eta(\Pi(c))\ge k_{*}`$, climb from the empty pattern toward $\Pi(c)$ by single steps, each adding one prime factor or one unit of one $i_v$. Let $\Pi$ be the first pattern with $`\eta\ge k_{*}`$, and $\Pi'$ the one before it. The climb gets there even if some $i_v(c)$ is infinite, because $\eta_i\to\infty$.

Patterns $\Pi$ with $`k_{*}\le\eta\le K_0`$ have total probability at most $`1.02\sum\mathrm{e}^{\alpha_0n}2^{-\eta}2^{\theta(\eta-k_{*})}\le 1.02\cdot 2^{-\theta k_{*}}\mathcal{Z}_2`$. Otherwise the last step added more than 10. A step at a place adds $\eta_1$ or at most 2, and the prime over 2 adds 1, so the step was one of at most $n_H$ odd primes. These cases have probability at most

```math
1.02\,n_H2^{-K_0}\sum_{\eta(\Pi')<k_{*}}\mathrm{e}^{\alpha_0n(\Pi')}\le 1.02\,n_H2^{-K_0}2^{(1-\theta)k_{*}}\mathcal{Z}_2\le 1.02\,n_H2^{-10}2^{-\theta k_{*}}\mathcal{Z}_2.
```

The low and high patterns together give $\kappa(H,k)$. ∎

So each level multiplies the scale by 16, which costs 4 bits of $q$, and adds some $k_i$ to the height, which costs two or three times $k_i/D$ bits. The three conditions below keep the arithmetic from wrapping around $q$ at a leaf, in the line step and in decoding. At the values of Section G the third is the largest, and a level costs about 6 bits. Near depth 25 the second takes over, at about 8 bits per level. The cost then keeps rising, because a larger denominator allows more patterns, and Lemma 6 needs a larger $k_i$ for the same error. For 256 gates, [we compute](../../code/recursion/message-free-merges/parameters.py) that the last level costs 9 bits at depth 100, and 17 bits at depth 1,000.

**Lemma 7 (ring instance).** Let $S_i=2\cdot 16^i\Theta$, $H_0=17$ and $`H_i=H_{i-1}+k_i`$, with integers $k_i>0$ such that $\kappa(H_i,k_i)\le\kappa_0$ for $1\le i\le d$. Let level $i$ hold the vectors with $`h_{S_i}\le H_i`$. Let $`\mu'=1.02\sum_{\mathfrak{p}}\max(1/\mathrm{N}\mathfrak{p},2^{-K_0})`$, summed over $P$ and the primes over $q$. Suppose that $\log_2q$ exceeds each of

```math
\log_2((1+L_2)S_d)+\frac{H_d}{D},\qquad\log_2(5.2LS_{d-1})+\frac{3H_{d-1}}{D},\qquad\log_2S_d+\frac{2H_d}{D}+28.7.
```

Then the merge property holds with $\kappa=d\max(\kappa_0,\mu')$. The time $t_D$ is that of polynomially many shortest-vector calls in dimension 64, plus polynomial time.

*Proof.* **Levels.** They are nested because $S_i$ and $H_i$ increase. Deleting coordinates raises neither part of the height. For integral $s$ with $\Vert s\Vert\le\Theta$, the numbers $y_v=|s_v|^2/4\Theta^2$ have mean at most $1/4$, and $\max(\ln y,0)\le y/\mathrm{e}$. So $`h_{2\Theta}(s)\le D/(8\mathrm{e}\ln 2)<17`$.

**No wrapping.** Let $`\zeta=\sum_j\gamma_js_j\in R_{*}`$ represent 0, where $\gamma_j\in R$ and each $s_j$ is a coordinate of one of $g$ vectors $`\mathsf{u}_1,\ldots,\mathsf{u}_g`$ of height $h_S\le H$. We claim that $\zeta=0$ if

```math
q>2^{gH/D}S\sum_j\Vert\gamma_j\Vert.
```

The ideal $`\mathfrak{d}=\prod_l\mathrm{den}(\mathsf{u}_l)`$ has $\mathfrak{d}\zeta\subseteq qR$, so $\zeta\ne 0$ would force $q^D\le\mathrm{N}\mathfrak{d}\prod_v|\zeta_v|^2$. Now $`|\zeta_v|\le S\sum_j|\gamma_{j,v}|\cdot\prod_l\max(1,|\mathsf{u}_{l,v}|/S)`$. The geometric mean over $v$ of $`\sum_j|\gamma_{j,v}|`$ is at most its root mean square, hence at most $\sum_j\Vert\gamma_j\Vert$. The claim follows.

(a) For $s-s'$ take $g=2$, which the third condition covers. For $s'-\rho s$ take $g=1$ and the first condition.

(b) In case I, pick one element of $\mathcal{S}$. Every other is congruent to it modulo $P$ or a prime over $q$, so $\mathcal{S}$ has mass at most $\mu'$, by Lemma 1 with all $t_v=0$. In case III, apply the claim to each entry of the vector $\zeta$ of Lemma 4, with $g=3$. Its coefficients are the sides of a triangle whose corners have norm at most $L$. The squared sides sum to $3\sum\Vert c\Vert^2-\Vert\sum c\Vert^2\le 9L^2$, so the perimeter is at most $\sqrt{27}L\le 5.2L$, and the second condition gives $\zeta=0$. Every $c\in\mathcal{S}$ therefore has $`h_{S_i}(s_0+cs_1)\le H_i`$, and Lemma 6 bounds the mass of $\mathcal{S}$ by $\kappa_0$. Sum over $i$.

(c) We reconstruct the fraction as in Lemma 5, but the lattice now has rank 512, so we settle for an approximately shortest vector. Let $S=S_d$ and $`\Lambda=\{(Sa,e):a,e\in R,\ e\equiv a\delta\bmod q\}`$, and let $s$ be the representative. The sublattice $`\{(Sa,as):a\in\mathrm{den}(s)\}`$ has rank $D$. Its squared norm is the form $`\mathrm{mean}_v(S^2+|s_v|^2)|a_v|^2`$, whose eigenvalues occur twice each. So its covolume is $`\mathrm{N}\,\mathrm{den}(s)\prod_v(S^2+|s_v|^2)\le 2^{D/2}S^D2^{H_d}`$. [Blichfeldt](https://doi.org/10.1090/s0002-9947-1914-1500976-6)'s bound on Hermite's constant, $`\gamma_{\mathsf{b}}\le\frac{2}{\pi}((1+\mathsf{b}/2)!)^{2/\mathsf{b}}`$, gives $`\sqrt{\gamma_{256}}\le 2^{2.5}`$. So some $(Sa,as)\ne 0$ has norm at most $\Xi=8S2^{H_d/D}$.

[Gama and Nguyen](https://doi.org/10.1145/1374376.1374408)'s slide reduction, at block size 64, returns a nonzero $(Sa',e')\in\Lambda$ of norm at most $\alpha\Xi$. Here $`\alpha=(1+\varepsilon)((1+\varepsilon)^2\gamma_{64})^{448/63}\le 2^{22.7}`$ at $\varepsilon=2^{-10}$. [Li and Walter](https://eprint.iacr.org/2023/140) give this bound in their Section 1, and [Micciancio and Walter](https://eprint.iacr.org/2015/1123) discuss the number of calls. The third condition says that $`\alpha\Xi^2/S<q`$. Then $`\alpha\Xi<q`$, so $a'\ne 0$. Each coefficient of $a'(as)-ae'\in qR$ is at most $\Vert a'\Vert\Vert as\Vert+\Vert a\Vert\Vert e'\Vert\le\alpha\Xi^2/S$ in size, so it vanishes and $s=e'/a'$.

It remains to test the candidate $e'/a'$. A Hermite normal form gives its denominator ideal and the norm of that ideal. Linear algebra decides whether the ideal holds an element $a''\equiv 1$ modulo $qP$. This tests membership in $`R_{*}`$, and gives the images in $R_q$ and $F$ through $a''s$. Since $S$ and $H_d$ are integers, the height test asks for the signs of real elements of $\mathbb{K}$ of polynomial size. Tests for zero are exact, and nonzero elements are bounded below through their norms. ∎

## D. The planted walk

We can now extract a witness. Number the adversary's distinct queries $f=1,\ldots,Q$. The *prefix* at $f$ is everything fixed before the $f$-th answer: the keys with their secrets, the adversary's randomness and the earlier answers. A *rerun from* $f$ keeps the prefix and draws fresh answers from $f$ on. Let $U(f)$ be the event that Check accepts and query $f$ is the target's leaf query $(x,t_w)$.

Fix $\epsilon>0$. The extractor runs the adversary once, and if $U(f)$ holds, it reruns from $f$ until $M$ runs satisfy $U(f)$, the first included. These *kept runs* $k=1,\ldots,M$ form a *family*. It gives up after $\lceil(1+QM)/\epsilon\rceil$ runs. From each kept run it takes the target's challenge $\rho_k$ and values $y(k)$. It solves the linear equations

```math
y_b(k)=\sum_j\rho_k^j\langle\phi_{bj},w\rangle\qquad\text{for all }b,k
```

for $w$ in each residue field, and combines the solutions by the Chinese remainder theorem. It uses the body only to test acceptance, and planted keys appear only in its analysis.

**Theorem 1 (extraction).** Let the merge property hold in every residue field, and put $t_E=t_A\lceil(1+QM)/\epsilon\rceil+(M+1)t_D+\mathrm{poly}$. The error in the knowledge game is at most

```math
\epsilon+\sum_{F}\Big(\frac{1}{2}QM^2\mu+\frac{1}{|F|}+4C\,\mathrm{Adv}_{\mathrm{LWE}}(t_E)+CMQ\kappa\Big),
```

where $F$ runs over the residue fields. In the all-leaves game the same bound holds with $n\kappa$ in place of $\kappa$. The tree may have any shape within the caps, with any repeats, cut items and other leaves.

The five terms pay, in turn, for giving up, for two equal points, for a parity check that misses an inconsistency, for changing the planted rows, and for bad merge challenges.

The extractor itself never calls Dec. It makes at most $1+QM$ runs in expectation, so its time is quadratic in the adversary's work. This holds for all leaves too, and in the hashed scheme of Section E, whose further reruns serve only the analysis and can be skipped. An argument that uses the witnesses must take its own assumptions against that running time, which Section G puts in figures.

### How the walk goes

Consider first an honest prover and a single polynomial, with coefficients $\alpha_j=\langle\phi_j,w\rangle$. Any weights $\xi_k$ on the runs give

```math
\sum_k\xi_ky(k)=\sum_j\gamma_j\alpha_j,\qquad\text{where }\gamma_j=\sum_k\xi_k\rho_k^j.
```

So $\xi$ is a parity check exactly when $\gamma$ is a linear relation among the rows $\phi_j$. In the opening example $\gamma$ was zero. We cannot plant $\xi$, which depends on challenges that come after the keys. But we can draw $\gamma$ first, plant functions that depend only on $\gamma$, and fit $\xi$ to it afterwards.

The same identity holds partway through Horner's rule, for the coefficients above any $j$:

```math
\sum_{j'>j}\gamma_{j'}\alpha_{j'}=\sum_k\xi_k\rho_k^{j+1}u_j(k).
```

This is the invariant of the walk. At the top it says that $0=0$, and at $j=-1$ it says that $y$ passes the parity check. Its left side is one linear function of $w$, and its right side needs one coordinate of each run's $u$. So one slot in each key lets us test it on the commitments, even for a malicious prover who may know no $w$ or $u$.

Passing from $j$ to $j-1$ takes one equation of Horner's rule, which the merge property brings down from the root. We must see both invariants at once, and that is why each key has two slots. Afterwards we replant the slots that the test for $j-1$ does not use, ready for the next step. If that test now failed more often, we would have a distinguisher for LWE. So the two slots take turns like feet, one standing while the other moves.

### The proof of Theorem 1

*Proof.* **Families.** Fix any distribution of the keys. Let $`\mathsf{p}_f=\Pr[U(f)\mid\text{prefix}]`$, and consider the extractor without its limit on runs. Given the prefix, and $U(f)$ in the first run, the kept runs are independent, and each is distributed as a run conditioned on $U(f)$. Three facts follow.

- (F1) The expected number of runs is at most $`1+\sum_f\mathbb{E}[\mathsf{p}_f\cdot M/\mathsf{p}_f]\le 1+QM`$.
- (F2) For an event $\mathcal{X}$ of a single run, kept run $k$ lies in $\mathcal{X}$ with probability $\sum_f\Pr[U(f)\cap\mathcal{X}]\le\Pr[\mathcal{X}]$, because the $U(f)$ are disjoint.
- (F3) Two given kept runs have $`\rho_k\equiv\rho_{k'}\bmod P`$ with probability at most $`\sum_f\mathbb{E}[\mathsf{p}_f\cdot\mu/\mathsf{p}_f]\le Q\mu`$.

The limit only removes families, so the bounds of F2 and F3 hold with it. Under uniform keys it is reached with probability at most $\epsilon$, by F1 and Markov's inequality.

Call a family *good* for $F=R/P$ if it is complete within the limit and its $\rho_k$ are distinct modulo $P$. Let $\mathcal{C}\subseteq F^{\nu M}$ be the code of honest evaluations, the vectors $`(\sum_j\rho_k^j\langle\phi_{bj},w\rangle)_{b,k}`$ for $w\in F^m$, and let $y=(y_b(k))\bmod P$. If in every residue field the family is good and $y\in\mathcal{C}$, the extractor finds some $w$. All kept runs share $x$, so $`V(x,W,(a_b(W))_b)`$ has $M>\Delta$ roots in each field, and $w$ is a witness. It remains to bound $`\Pr[\text{good},\,y\notin\mathcal{C}]`$ in one field.

**The parity check.** Before the keys, draw $\gamma$ uniformly from $`\{\gamma\in F^C:\gamma^{\top}\Phi=0\}`$. After a good family, draw $\xi\in F^{\nu M}$ uniformly, subject to $`\sum_k\xi_{bk}\rho_k^j=\gamma_{bj}`$ for all $(b,j)$.

These sums define a linear map $\xi\mapsto\gamma(\xi)$, which is onto $F^C$ because the $\rho_k$ are distinct and $N_b\le M$. The product of $\xi$ with the codeword of $w$ is $\gamma(\xi)^{\top}\Phi w$. So the dual code $\mathcal{C}^{\perp}$ is the preimage of the space from which we drew $\gamma$, and all fibers have equal size. Under uniform keys $\gamma$ is independent of the family, so $\xi$ is uniform in $\mathcal{C}^{\perp}$. If $y\notin\mathcal{C}$, then $\langle\xi,y\rangle=0$ with probability $1/|F|$. Hence

```math
\Pr[\text{good},\,y\notin\mathcal{C}]\le\Pr[\text{good},\,\langle\xi,y\rangle\ne 0]+1/|F|.
```

**The hybrids.** The key $A$ will carry the running sum $`\psi_J=\sum_{J'>J}\gamma_{J'}\phi_{J'}`$, which is zero at both ends: $`\psi_{C-1}=0=\psi_{-1}`$. A step must see the coefficient at $J$ even when its weight $\gamma_J$ is zero. So let $`\hat{\gamma}_J`$ be $\gamma_J$ if that is nonzero and 1 otherwise, and put $`\psi'_J=\psi_J+\hat{\gamma}_J\phi_J`$. Then $`\psi_{J-1}=\psi'_J`$ if $\gamma_J\ne 0$, and $`\psi_{J-1}=\psi_J`$ otherwise. The key $B$ will carry $`\mathsf{e}_J\in F^{C-\nu}`$, the unit vector of position $J$, which we take to be 0 for tops and for $J=-1$.

For $`0\le J<C`$, the hybrid $`\mathcal{H}_J`$ plants $\psi_J$ in slot $\mathsf{a}(J)$ of $A$ and $`\psi'_J`$ in the other. It plants $`\mathsf{e}_J`$ in slot $\mathsf{b}(J)$ of $B$ and $`\mathsf{e}_{J-1}`$ in the other. The slots are numbered 1 and 2, and we start from $\mathsf{a}(C-1)=\mathsf{b}(C-1)=1$. Those of $B$ always alternate, $\mathsf{b}(J-1)=3-\mathsf{b}(J)$. For $A$ we put $\mathsf{a}(J-1)=3-\mathsf{a}(J)$ if $\gamma_J\ne 0$, and $\mathsf{a}(J-1)=\mathsf{a}(J)$ otherwise. In this way slots $\mathsf{a}(J)$ and $\mathsf{b}(J)$ hold $\psi_J$ and $`\mathsf{e}_J`$ in both $`\mathcal{H}_J`$ and $`\mathcal{H}_{J+1}`$.

**The invariant.** The *reading* of a commitment in a planted slot is Dec of its phase. If the slot holds the zero vector, the reading is 0 by definition. Let $`\mathsf{A}_J`$ be the reading of $t_w$ in slot $\mathsf{a}(J)$, and let $`\mathsf{B}_J(k)`$ be the reading in slot $\mathsf{b}(J)$ of the target's $t_u$ in run $k$. For $J=(b,j)$, the invariant $I_J$ says that these readings are defined and

```math
\mathsf{A}_J=\sum_{b'>b}\sum_k\xi_{b'k}y_{b'}(k)+\sum_k\xi_{bk}\rho_k^{j+1}\mathsf{B}_J(k).
```

The double sum collects the blocks that the walk has finished. $`I_{C-1}`$ says that $0=0$. We read $J=-1$ as the top of an empty block 0, so that $`I_{-1}`$ says $\langle\xi,y\rangle=0$. Deciding $I_J$ takes the secrets of two slots and $M+1$ calls of Dec.

**One step.** We show that in $`\mathcal{H}_J`$, unless a merge challenge is bad, $I_J$ implies $`I_{J-1}`$. For a syndrome $T$, let $\delta(T)$ list five phases: those of $T^w$ in the slots of $\psi_J$ and $`\psi'_J`$, of $T^u$ in the slots of $`\mathsf{e}_{J-1}`$ and $`\mathsf{e}_J`$, and of $T^{\rho}$ in the slot of $`\mathsf{e}_J`$. Entries whose slot holds the zero vector are omitted, and read as 0. The map $\delta$ is $R$-linear. For a representative $s$ of these phases, put

```math
\ell(s,Y)=\hat{\gamma}_J(s^{(3)}-s^{(5)})-(s^{(2)}-s^{(1)}),
```

with $Y_b$ in place of $s^{(3)}$ if $j=0$. At an accepted root, $Z$ gives a representative of level 0, and $`\ell=\hat{\gamma}_J(Z_{b,j-1}^u-Z_J^{\rho}-\langle\phi_J,Z^w\rangle)=0`$ because Check tests Horner's rule.

A merge query names $(T_0,T_1)$, so its set Bad is a function of the prefix and $\gamma$, and its answer is independent of both. A run therefore has a bad answer with probability at most $Q\kappa$, and by F2 some kept run has one with probability at most $MQ\kappa$.

Suppose that none has. In each run $k$, part (b) of the merge property takes us down at most $d$ merges to the target, whose syndrome is $(t_w,t_u,\rho_kt_u,y(k))$. There part (a) gives $s^{(5)}=\rho_ks^{(4)}$. It also identifies $s^{(1)},\ldots,s^{(4)}$ modulo $P$ with the readings, which are therefore defined. Let $\mathsf{A}'$ be the reading of $t_w$ in the slot of $`\psi'_J`$, and let $\mathsf{B}'(k)$ be $`\mathsf{B}_{J-1}(k)`$ if $j>0$ and $y_b(k)$ if $j=0$. Then $\ell=0$ says that

```math
\mathsf{B}'(k)=\alpha+\rho_k\mathsf{B}_J(k),\qquad\alpha=(\mathsf{A}'-\mathsf{A}_J)/\hat{\gamma}_J.
```

This is a step of Horner's rule, and its coefficient $\alpha$ is the same in every run, because $t_w$ is part of query $f$ and Dec is a function. Whether or not $j=0$, the right side of $`I_{J-1}`$ is $`\sum_{b'>b}\sum_k\xi_{b'k}y_{b'}(k)+\sum_k\xi_{bk}\rho_k^j\mathsf{B}'(k)`$, which is the right side of $I_J$ plus $\gamma_J\alpha$. The left side is $`\mathsf{A}'=\mathsf{A}_J+\gamma_J\alpha`$ if $\gamma_J\ne 0$, and $`\mathsf{A}_J`$ otherwise. So $I_J$ implies $`I_{J-1}`$.

**The chain.** Let $`\mathcal{E}_J`$ be the event that the family is good and $I_J$ fails, which we can decide in time $t_E$. We want to bound $`\Pr[\mathcal{E}_{-1}]`$ under uniform keys. This event uses no secret, so planting the four slots of $`\mathcal{H}_0`$ changes its probability by at most $`4\,\mathrm{Adv}_{\mathrm{LWE}}`$. The step gives

```math
\Pr_{\mathcal{H}_J}[\mathcal{E}_{J-1}]\le\Pr_{\mathcal{H}_J}[\mathcal{E}_J]+MQ\kappa.
```

The hybrids $`\mathcal{H}_J`$ and $`\mathcal{H}_{J+1}`$ differ only in the two slots that $`\mathcal{E}_J`$ does not read, and replanting each by way of a uniform row costs $`2\,\mathrm{Adv}_{\mathrm{LWE}}`$. Finally, $`\mathcal{E}_{C-1}`$ is empty. The total is $`(4+4(C-1))\,\mathrm{Adv}_{\mathrm{LWE}}+CMQ\kappa`$.

**All leaves.** Now let $U(f)$ be the event that Check accepts and query $f$ is the leaf query of some active leaf, and read the first such leaf. Leaves with the same query share $x$. The extractor opens a family at every $f$ for which $U(f)$ holds in the first run. F1 and F3 were already summed over $f$. At most $n$ of the events $U(f)$ hold in a run, so the bound in F2 becomes $n\Pr[\mathcal{X}]$.

"Good" now refers to all the families. We draw $\xi$ and state $I_J$ for the first family with $y\notin\mathcal{C}$, and let $`\mathcal{E}_J`$ include that there is one. This choice is efficient and uses neither $\gamma$ nor a secret, so the rest of the proof is unchanged. ∎

[Lean](../../lean/recursion/message-free-merges/PlantedWalk.lean) checks three parts of this proof: the bound for the parity check (`Walk.fail_le`), the algebra of one step (`Walk.step`) and the sum over the chain of hybrids (`Walk.chain`). The chain takes the cost of each change of key and the merge error as hypotheses. Decoding, planting, rewinding, Module-LWE and the distribution of the challenges are not modeled.

The proof draws $\gamma$ before the keys, which is why $\Phi$ must not depend on $A$ or $B$. It shows that $w$ is a witness for $x$, and does not show that $w$ opens $t_w$.

The walk uses only the existence of a short body, so a final proof can replace the body by a sound argument that one exists.

**Corollary 1 (replacing the body).** Replace $Z$ by an argument for the statement $(A,B,T)$, which says that some $Z$ of norm at most $\beta'$ meets the linear equations of Check. Let its setup be independent of $A$ and $B$, and let it have adaptive soundness error $`\varepsilon_{\mathrm{seal}}`$ against time $t_A+\mathrm{poly}$. Then Theorem 1 holds with $\Theta$ taken at $\beta'$, and with $`CM\varepsilon_{\mathrm{seal}}`$ added for each residue field, or $n$ times that for all leaves.

*Proof.* The keys of $`\mathcal{H}_J`$ are sampled efficiently, so one run accepts a false statement $(A,B,T)$ with probability at most $`\varepsilon_{\mathrm{seal}}`$. Apply F2 in each step. ∎

Last, let the adversary choose the parameters. Fix a finite family of parameter sets, each of which names $\Phi$, $V$, the caps and all the other parameters but the keys, and has the merge property. A *key query* names one set, and an independent oracle answers it with uniform keys for that set. The adversary outputs a proof under a set of its choice, and every input of $G$ holds the full description of the scheme, keys included.

**Corollary (chosen parameters).** Let the adversary and Check make at most $Q'$ distinct key queries and $Q$ distinct queries to $G$. Let $\mathsf{err}$ bound the error of Theorem 1 for every set in the family, at the adversary's time plus the time to sample $Q'$ keys, and with $`\mathrm{Adv}_{\mathrm{LWE}}`$ taken against algorithms that get advice independent of the LWE instance. Let every set have at least $2^{\mathsf{k}}$ possible keys. Then the error in the knowledge game, or in the all-leaves game, is at most $Q'(\mathsf{err}+Q2^{-\mathsf{k}})$.

*Proof.* The extractor runs the adversary and reads the set that the proof names. It continues as the extractor of Theorem 1 for that set, and its reruns redraw only the answers to queries of $G$ that hold this set and its keys. All other answers come from tables that it fills as needed and keeps.

Number the key queries in the order of the first run, and let $j$ be the one that names the proof's set, which Check makes if the adversary did not. Fix $j$ and everything before the $j$-th answer. This fixes a set and at most $Q$ earlier queries to $G$, and leaves the keys uniform. An earlier query holds this set and these keys with probability at most $Q2^{-\mathsf{k}}$.

From the fixed state we build an adversary for that one set. It takes its keys as the $j$-th answer, and stops if an earlier query held them. It forwards the queries to $G$ that hold this set and these keys, answers all other queries from the fixed state or from its own randomness, and stops unless the final proof names this set. Whenever it does not stop in the first run, the extractor of Theorem 1 acts on it exactly as our extractor acts on the original adversary: every rerun starts after the $j$-th key query, and a run counts as accepted only if its proof names this set. So Theorem 1 bounds the error by $\mathsf{err}$, with the fixed state as advice. Sum over $j\le Q'$. ∎

## E. Hashing the commitments

So far a verifier needs every leaf's commitments to compute the challenges, and they take hundreds of kilobytes each. The *hashed scheme* derives the challenges from digests instead. Let $\mathsf{h}$ be a collision-resistant hash with tagged, injectively encoded inputs. Each node gets a digest $\eta$. At a leaf,

```math
d_1=\mathsf{h}(t_w),\qquad\rho=G(x,d_1),\qquad d_2=\mathsf{h}(t_u,y),\qquad\eta=\mathsf{h}(x,d_1,d_2,\rho),
```

and at an inner node $c=G(\eta_0,\eta_1,\text{nonce})$ and $\eta=\mathsf{h}(\eta_0,\eta_1,c)$. The chain stores $x,d_1,d_2$ for each active leaf, the shape, the nonces, and one digest $\eta$ for each cut.

Under each digest lies its *preimage tree*: its preimage, the preimages of the digests in that, and so on. A node's preimage tree determines its syndrome, size and order by the formulas of Section A. These trees travel with a mergeable proof, off chain, and they do so for cut subtrees too. So a cut leaves one digest on chain, but its commitments still travel.

Check verifies every hash in the preimage trees, and rejects if one digest has two preimages in the proof. It recomputes challenges and tests $V$ only outside cut subtrees.

It matters that $d_2$ covers all $\nu$ values $y_b$. Suppose that our scheme left out $y_3$. An attacker makes a false leaf with honestly formed commitments, and claims the $y_3$ that satisfies $V$, which is off by some $e$. They merge a true leaf on the right, with a challenge $c$ that is a unit modulo $p$. Then they cut the true leaf and shift its $y_3$ by $-e/c$. The two errors cancel, and Check accepts.

Our extractor needs $y$, which now lies under $d_2$. So the proof of Corollary 1 does not carry over, and we ask a final proof to supply the preimage trees through a straight-line extractor. In that case "accept" below includes that this extraction succeeds and its output passes Check. Its failure probability is added once, and in every run $t_A$ and $Q$ count that extractor and the final proof's queries.

**Corollary 2 (the hashed scheme).** Let $`\mathsf{cr}=\sqrt{Q\,\mathrm{Adv}_{\mathrm{CR}}(2t_A)}`$, and let $d$ be the cap on depth. Theorem 1 holds for the hashed scheme with $`M\sqrt{d+1}\,\mathsf{cr}`$ added to the error, and with $1+2QM$ in place of $1+QM$ in the limit on runs and in $t_E$. For all leaves, add $`M(n\sqrt{d}+\sqrt{n})\,\mathsf{cr}`$ and take $1+(n+1)QM$.

The difficulty is that a merge query no longer shows its syndromes, so it does not determine a set Bad. We learn the syndromes from an independent rerun. If the real run opens the digests differently, we have a collision.

*Proof.* Two different preimage trees under one digest give a collision: compare the preimages at the root, and if they agree, descend to a child where the trees differ. Let $W(f)$ be the event that Check accepts and query $f$ is the target's leaf query or a merge query on its path. At most $d+1$ of these events hold in a run. On $W(f)$, let $`\mathsf{r}_f`$ be the run's preimage tree under $d_1$, or its pair of trees under $(\eta_0,\eta_1)$.

**More reruns.** For each kept run and each merge query $f$ on its path, rerun from $f$ until $W(f)$ holds, and let $`\mathsf{r}'_f`$ be the trees found there. As in F2, a kept run with its reruns is distributed as a fresh accepted run with its reruns. With $`\mathsf{p}_f=\Pr[W(f)\mid\text{prefix}]`$, these reruns number at most $`\sum_f\mathbb{E}[\mathsf{p}_f/\mathsf{p}_f]\le Q`$ in expectation.

A good family must now also have $`\mathsf{r}'_f=\mathsf{r}_f`$ throughout, and the same $t_w$ in all kept runs. Testing this needs no secret. Define Bad at $f$ from the syndromes in $`\mathsf{r}'_f`$. Given the prefix, we can draw $`\mathsf{r}'_f`$ before the run's answer and independently of it, so under any keys the answer is bad with probability at most $\kappa$. In a good family these are the run's own syndromes, and the step of the walk goes through.

**Mismatches.** Under uniform keys, let $`\mathsf{d}_f`$ be the probability, given the prefix, that two independent runs conditioned on $W(f)$ have different trees. A family has a mismatch with probability at most $M\mathsf{m}$, where $`\mathsf{m}=\sum_f\mathbb{E}[\mathsf{p}_f\mathsf{d}_f]`$. A collision finder runs once, picks $i\le d+1$ uniformly, and reruns once from the $i$-th $f$ with $W(f)$. By Cauchy–Schwarz it succeeds with probability at least $`\sum_f\mathbb{E}[\mathsf{p}_f^2\mathsf{d}_f]/(d+1)\ge\mathsf{m}^2/((d+1)Q)`$. So $`\mathsf{m}\le\sqrt{d+1}\,\mathsf{cr}`$.

**All leaves.** Let $W_i(f)$ be the event that Check accepts and $f$ is a merge query on the path of the $i$-th active leaf. A kept run that reads its $i$-th leaf reruns until $W_i(f)$ holds. In one run, different families read different $i$. So for each $k$, summing over $i\le n$ bounds the reruns by $nQ$, bad challenges by $nQ\kappa$, and mismatches at merges by $`n\sqrt{d}\,\mathsf{cr}`$. For leaf queries we use the events $U(f)$, of which at most $n$ hold, and get $`\sqrt{n}\,\mathsf{cr}`$. ∎

The knowledge and all-leaves games concern one proof. If the adversary outputs $\mathsf{g}$ proofs under the same keys and we want every active leaf of each accepted one, the all-leaves bounds of Theorem 1 and Corollary 2 hold with $\mathsf{g}n$ in place of $n$: number those leaves in order, and start each step of the walk from the root of its leaf's own proof. The failure probability of a final proof's extractor is then added once per proof.

## F. Carrying a false claim

Must our modulus really grow with the tree? We show that it must, by attacking our own scheme and two cheaper variants of it. The attacks use the real keys, and leave the lattice assumptions untouched.

With a quadratic arithmetic program, a prover whose statement is false can pass every test of Check but one. It commits to anything, sees $\rho$, and then changes one coordinate modulo $p$ so that the identity holds at $\rho$. By the Chinese remainder theorem it can do so without changing that coordinate modulo $q$, so the commitment still opens. Only the norm test objects, because the coordinate has gained a long part $p\delta_0$.

But a long residue may be a short fraction. Modulo 101, the residue $\delta_0=51$ is $1/2$. Let a *helper*, a leaf whose statement is true, add the same long part to its own assignment before it commits, which changes nothing modulo $p$. If the two leaves enter a sum with coefficients 3 and 5, their long parts add up to $p$ times $8\cdot 51\equiv 4$, which is short. Any two small coefficients of the same parity will do, so the helper rehashes until its parity is right.

Every residue modulo $q$ is a short fraction with denominator $2^K$, once $2^K\ge q$. So we can clear the denominator a few bits at a time, with one helper for each step. This is the pattern of the attack on the ROS problem by [Benhamouda et al.](https://eprint.iacr.org/2020/945), where each of many hashes settles one bit of a sum. [Joux, Loss and Santato](https://eprint.iacr.org/2025/306) settle larger digits at a time, and [Katsumata, Lai and Reichle](https://eprint.iacr.org/2023/1603) treat a parallel form of ROS that arises in lattice blind signatures.

### What the attacks need

We allow a leaf's coefficient to have $t$ rows, so that a body holds $t$ linear combinations. Our scheme has $t=1$. Let $q$ be odd, let $p\ge 1$ be prime to $q$, and let $\Psi$ be an $R$-linear map on $R^{\mathsf{m}}$ that vanishes on $pqR^{\mathsf{m}}$. It stands for the linear equations that the verifier tests, modulo $p$ and $q$, on a row of $\mathsf{m}$ ring elements.

A *record* is the visible part of a leaf. It has a syndrome $T$, and it is *valid* if it passes some public test, which may be anything. An aggregate of valid records $i\in\mathcal{S}$, with coefficients $`\bar{c}_i\in R^t`$, is accepted with a body $Z\in R^{t\times\mathsf{m}}$ if

```math
\Psi(Z_{\iota})=\sum_{i\in\mathcal{S}}\bar{c}_{i,\iota}T_i\ \text{ for each row }\iota,\qquad\Vert Z\Vert\le\mathsf{B},
```

in the Euclidean norm. Fix a set $\mathcal{I}$ of coordinates, put $\omega=\sqrt{D|\mathcal{I}|}/2$, and let $\beta_0>p\omega$. We need helpers that can shift these coordinates, and a lie that is confined to them.

- *Free.* For every $\delta\in R^{\mathcal{I}}$, the holder of a true statement can make as many distinct valid records as needed, each with syndrome $\Psi(z+p\delta)$ for a known $z$ with $\Vert z\Vert\le\beta_0-p\omega$.
- *Patch.* For some false statement, one can find a valid record with syndrome $\Psi(z_0+p\delta_0)$, for known $\delta_0\in R^{\mathcal{I}}$ and $z_0$ with $\Vert z_0\Vert\le\beta_0-p\omega$. This is the *false record*, and has index 0.

Lemma 9 and Theorems 2 and 3 assume both properties. They are not automatic: a format in which each record reveals a short linear function of its body, under a row special to that record, need not satisfy Free. Our own leaves have both.

**Lemma 8 (our leaves qualify).** Take the ring instance with the quadratic arithmetic program, $p=3$, $N=2^8$, and $\rho$ ternary of weight 38 with uniform signs. Let $\Psi$ be the linear part of Check, and let $\mathcal{I}$ be the coordinate of $Z^w$ that holds the constant term of the quotient. Let some other column of $A$ be nonzero modulo every prime over $q$, as it is for almost all keys. Then Free and Patch hold, with fewer than 1.2 leaf queries per record in expectation.

*Proof.* For Patch, commit to any $w'$ and get $\rho$. Except with probability $2N\mu$, $\mathsf{z}(\rho)$ is a unit, and changing the coordinate in $\mathcal{I}$ gives a $w''$ whose values satisfy $V=0$ at $\rho$. Make $u,y,t_u$ from $w''$. Take $z_0=(\tilde{w}'',\tilde{u},\rho\tilde{u})$ and $\delta_0=(\tilde{w}'-\tilde{w}'')/p\bmod q$. Then $\tilde{w}''+p\delta_0$ is $\tilde{w}'$ modulo $q$ and $w''$ modulo $p$.

For Free, commit to $t_w=A(\tilde{w}+p\delta'+p\delta)$ and continue honestly. Here $\delta'$ lies on the coordinate of that other column, and has coefficients 0 or 1. Varying it gives $2^{256}$ distinct records, and it adds at most 48 to the norm.

By Hoeffding's inequality on real and imaginary parts, $\mathrm{op}(\rho)>36$ with probability at most $`512\,\mathrm{e}^{-648/76}<0.11`$, and then we try again. Otherwise the unshifted body has norm at most $0.95\beta_0$. This leaves room, since $0.05\beta_0>900$ and $48+p\omega=72$. ∎

The next lemma reduces the whole task to making one vector $E\in R^t$ divisible by $2^K$, however many coordinates the lie touches.

**Lemma 9 (canceling fractions).** Let $K\ge 0$, let $a\in R^{\mathcal{I}}$ be the centered lift of $2^K\delta_0\bmod q$, and put $\varepsilon_0=a/2^K$. A helper with *multiplier* $\theta_i\in R$ takes $\varepsilon_i=[\theta_ia]/2^K$, where $[\cdot]$ is the centered residue modulo $2^K$, and makes a record by Free for $\delta_i\equiv\varepsilon_i\bmod q$. Put $`z'_i=z_i+p\varepsilon_i`$. If

```math
E=\bar{c}_0+\sum_{i\ne 0}\bar{c}_i\theta_i\in 2^KR^t,
```

then $`Z=\sum_i\bar{c}_i{z'_i}^{\top}`$ is integral and meets the linear equations. Helpers have $`\Vert z'_i\Vert\le\beta_0`$. The false record has $`\Vert z'_0\Vert\le\beta_0-p\omega+pq\omega/2^K`$, which is at most $\beta_0$ for $K=\lceil\log_2q\rceil$.

*Proof.* The sum $`\sum_i\bar{c}_i\varepsilon_i^{\top}`$ differs from $Ea^{\top}/2^K$ by an integral matrix, so it is integral. Since 2 is a unit modulo $q$, it is congruent to $`\sum_i\bar{c}_i\delta_i^{\top}`$ modulo $q$. So $`Z\equiv\sum_i\bar{c}_i(z_i+p\delta_i)^{\top}\bmod pq`$. The coefficients of a helper's $\varepsilon_i$ are at most $1/2$ in size, and those of $\varepsilon_0$ at most $q/2^{K+1}$. ∎

That makes $tDK$ bits to clear. For $D\ge 2$ we can take them in steps finer than a factor of 2, using $\pi=1+X$. It has $\mathrm{N}(\pi)=2$ and $\pi^D\equiv 0\bmod 2$, so $\pi^DR=2R$. For $g\le D$, $R/\pi^g$ is a quotient of $R/2$ with $2^g$ elements. The units of $R/2$ are the classes not divisible by $\pi$, half of all.

### Own challenges

The first variant has no tree. Each record hashes its own coefficient, and an aggregate is a plain sum. This is attractive, because no leaf is deep, and anyone who has a leaf's body can add it or subtract it.

**Theorem 2 (own challenges).** Let $`\bar{c}_i=G(\text{record }i)`$ have a balanced distribution with constants $(\vartheta,\tau')$. Allow any set of at most $n$ distinct records, and let $`\mathsf{B}\ge 1.1\,\tau'\beta_0\sqrt{nt}`$. Let $`h<n`$ and $K$ satisfy $(\beta_0-p\omega+pq\omega/2^K)^2\le(n-h)\beta_0^2$, as $K=\lceil\log_2q\rceil$ always does. With at most $h$ true helpers, an attacker gets the false record accepted with probability above $1/6$, in either of two cases.

- (a) $h=tDK$. The attacker queries $2tDK/\vartheta$ coefficients in expectation.
- (b) $D\ge 2$, $1\le g\le D$ and $h=\lceil DK/g\rceil$. The attacker queries $2^{gt}h/\vartheta$ coefficients in expectation.

If repeats are allowed, $p$ copies of the false leaf of Lemma 8 pass, within the norm bound of $p$ copies of an honest leaf.

*Proof.* (a) Start with $`E=\bar{c}_0`$. At stage $j=0,\ldots,K-1$ we have $E\in 2^jR^t$. Make helpers with $\theta=2^j$ until their challenges span $`(R/2)^t=\mathbb{F}_2^{tD}`$. A challenge falls outside a proper subspace with probability at least $\vartheta/2$, which bounds the queries. Keep a subset of a basis whose sum is $E/2^j$ modulo 2. Then $E\in 2^{j+1}R^t$.

(b) At stage $`j=0,g,2g,\ldots<DK`$ we have $E\in\pi^jR^t$. Make helpers with $\theta=\pi^j$ until one has $\bar{c}\equiv-E/\pi^j\bmod\pi^g$, and keep it. Each try succeeds with probability at least $\vartheta 2^{-gt}$. In the end $E\in\pi^{DK}R^t=2^KR^t$.

It remains to bound the norm. In both cases each $`z'_i`$ is fixed before its challenge, and independently of the challenges of its stage. Condition on all earlier stages, and on the classes modulo 2 of this stage's challenges. The kept set is then determined, and the kept challenges are independent, each conditioned on its class. By Lemma 2(iii) the cross terms vanish, so $`\mathbb{E}\Vert Z\Vert^2\le t\tau^{\prime 2}(\Vert z'_0\Vert^2+h\beta_0^2)\le t\tau^{\prime 2}n\beta_0^2`$. By Markov's inequality the attack succeeds with probability at least $1-1/1.21$.

For repeats, $p(z_0+p\delta_0)\equiv p(\tilde{w}',\tilde{u},\rho\tilde{u})\bmod pq$. ∎

The bound on $\mathsf{B}$ is near what completeness needs. Honest bodies of norm $\beta_0$ already give $`\mathbb{E}\Vert Z\Vert^2=n\,\mathbb{E}\Vert c\Vert^2\beta_0^2`$, and a plain sum has no nonce to retry. If $\mathsf{B}$ depends on the number of records, the attacker pads the set with helpers of multiplier 0.

For a sense of size, take $D=256$, $t=1$ and the 219-bit modulus of Section G. Part (b) needs at most 3,504 helpers and about $2^{28}$ queries at $g=16$, or 484 helpers and about $2^{125}$ queries at $g=116$. A longer modulus or more rows would put the attacks out of reach, but both take space.

**Corollary 3 (size).** In the setting of Theorem 2, let $1\le\lambda'\le D$ and $K=\lceil\log_2q\rceil$, and suppose that neither attack is available within $n2^{\lambda'}/\vartheta$ queries. Then $tDK\ge n$. If each record holds at least $DK$ bits of commitment, and the body at least one bit per coefficient, then an aggregate of $n$ records has at least $`\min((n-1)\sqrt{2\lambda'\mathsf{m}D},\ \lambda'\mathsf{m}D)`$ bits.

*Proof.* The first claim is (a). If $t>\lambda'$, the body alone has $\lambda'\mathsf{m}D$ bits. Otherwise $g=\lfloor\lambda'/t\rfloor\ge\lambda'/2t$, and (b) forces $DK>(n-1)g$, as (a) does when $D=1$. Then $nDK+t\mathsf{m}D\ge 2\sqrt{n(n-1)\lambda'\mathsf{m}D/2}$. ∎

Take 4,096 records and $\lambda'=116$, which allows about $2^{128}$ queries. With $\mathsf{m}D=10\cdot 2^{17}$ coefficients, about as many as our body has at $2^9$ gates, the aggregate must take 2.2 kB per record.

Conversely, over the integers this variant is sound if the challenges and the modulus are both long enough, because a sum can be read as a chain of merges.

**Proposition 1 (converse).** In the unhashed scheme, replace the tree by a set of at most $n$ leaves with distinct queries $`c_i=G(x_i,T_i,\text{nonce}_i)`$, all admissible. Let the syndrome be $T=\sum c_iT_i$, and let the norm bound be $\beta=\beta(n,1)$, which in the integer instance is $n2^k\beta_0$ and admits every honest sum. If the merge property holds at depth $d=n$, then Theorem 1 holds with $`\kappa\sum_{j\le n}\binom{Q}{j}`$ in place of $Q\kappa$. The integer instance makes this at most $2^{-\lambda}$ with $k=O(\lambda+n\log_2Q)$ and $\log_2q=O(nk+\log_2(m'B_e))$.

*Proof.* Order the members by the time of their queries, and put $`T_{(0)}=0`$ and $`T_{(j)}=T_{(j-1)}+c_jT_j`$. For a fixed set of indices $`f_1<\ldots<f_j`$, the pair $`(T_{(j-1)},T_j)`$ is a function of the prefix at $f_j$, so the answer there is bad with probability at most $\kappa$. Take the union over all such sets. Outside it, part (b) of the merge property descends the chain to any member within $n$ levels. For the last claim, apply Lemma 5 with $d=n$, order 1 and $\lambda+O(n\log_2Q)$ in place of $\lambda$. ∎

So over the integers, challenges of length linear in $n$ and a modulus of length quadratic in $n$ suffice. In the setting of Theorem 2 we need $tD\lceil\log_2q\rceil\ge n$, so at fixed $t$ and $D$ the length of the modulus must be at least linear.

### Free subtraction

Our Cut leaves the withdrawn syndrome in the sum. The second variant keeps the tree, but lets anyone subtract leaves outright. An attacker can then see all the coefficients first, and choose the helpers that it likes.

**Theorem 3 (free subtraction).** Let $t=1$ and $D\ge 2$. Let the records be the leaves of a binary tree, whose inner nodes have balanced challenges $G(\text{any data},\text{nonce})$. Let $`\bar{c}_i`$ be the product of the challenges at the nodes where the path to $i$ turns right. Allow any subset of the leaves as $\mathcal{S}$, chosen after the challenges. Suppose that $K\ge 1$ and

```math
2^K\ge 8pq\omega/\mathsf{B},\qquad 2^l>K(D+\lceil\log_2K\rceil+2),\qquad\mathsf{B}\ge 4(1+\tau')^l\beta_0.
```

On the complete tree of depth $l$, an attacker gets the false record accepted with probability above 0.46, making $2/\vartheta$ queries per node in expectation. The budget $\beta(2^l,l)$ of the ring instance meets the last condition for $l\ge 5$.

*Proof.* Put the false record leftmost, so that $`\bar{c}_0=1`$. For each stage $`j<K`$, make $s=D+\lceil\log_2K\rceil+2$ helpers with $\theta_i=2^jb_i$, where $b_i$ has uniform coefficients in $`\{0,1\}`$. Fill the tree with helpers of multiplier 0. Merge with fresh nonces, retrying until each challenge is a unit modulo 2. The kept challenges are independent of each other and of all the records.

Given the challenges, each $`\bar{c}_i`$ is a unit modulo 2, so the $`b_i\bar{c}_i`$ are independent and uniform in $R/2$. The $s$ vectors of a stage lie in a hyperplane with probability below $2^{D-s}\le 1/(4K)$. If every stage spans, select helpers as in Theorem 2(a), subtract all the others, and apply Lemma 9.

The norm is at most $`\mathsf{B}/8+\Vert z_0\Vert+\sum_{i\ne 0}\Vert\bar{c}_iz'_i\Vert`$, with the sum over all the helpers. If the path to $i$ turns right $e_i$ times, then applying Lemma 2(iii) at each turn gives $`\mathbb{E}\Vert\bar{c}_iz'_i\Vert\le\tau^{\prime e_i}\beta_0`$. Since $\sum_i\tau^{\prime e_i}=(1+\tau')^l$, the terms after $\mathsf{B}/8$ exceed $7\mathsf{B}/8$ with probability at most $2/7$. Then $1-1/4-2/7>0.46$.

Finally $\beta(2^l,l)=(1+2\tau^2)^{l/2}\beta_0$. For $\tau\ge 120$ we have $`(1+1.005\tau)/(\sqrt{2}\tau)<0.72`$, and $`0.72^5<1/4`$. Discarding inadmissible challenges costs under 1% more queries. ∎

At $D=256$, a tree of 4,096 leaves is large enough if $K\le 15$. With the long moduli of Section G, this attack needs a tree of $2^{16}$ leaves. Parameters chosen for that tree give $K$ from 177 to 185, and so 47,000 to 49,000 helpers.

At $p=3$ there is another attack on this variant, which no modulus prevents. It leaves every body short, and finds false leaves whose errors sum to zero modulo 3. Gaussian elimination gives a relation with coefficients $\pm 1$, whereas a subset has only 0 and 1, so we take a relation among relations. [Imran and Ivanyos](https://doi.org/10.1007/s11128-023-04228-2) find zero sums over prime fields in layers of this kind. For composite moduli, [Chen, Liu and Zhandry](https://eprint.iacr.org/2021/1093) describe a similar folklore technique that they learned from Regev, and [Ding, Gong, Jiang and Tang](https://eprint.iacr.org/2026/2083) sharpen it for powers of two.

**Proposition 2 (zero sums at $p=3$).** Take the leaves of Lemma 8 with any $q$, and the rule of Theorem 3 with $l=15$ and $\mathsf{B}\ge 4(1+\tau')^l\beta_0$. Take a statement that is false in one residue field and has a known witness in the other. Among $129^2=16{,}641$ of the leaves, an attacker finds in polynomial time a nonempty set of false leaves that is accepted with probability at least $3/4$.

*Proof.* Each leaf takes an assignment that is a witness in the second field, computes $u,y_1,y_2$ honestly, and claims the $y_3$ that satisfies $V$. This is off by some $e_i$ in the first field $`F\cong\mathbb{F}_3^{128}`$. The honest body $`\sum_{\mathcal{S}}\bar{c}_iz_i`$ meets all the linear equations exactly when the vectors $`\mathsf{v}_i=\bar{c}_ie_i`$ sum to 0 over $\mathcal{S}$.

Form 129 groups of 129 vectors. A linear relation in a group gives disjoint sets $\mathcal{A}$ and $\mathcal{B}$, not both empty, with the same sum $\mathsf{s}$. If one is empty, take the other as $\mathcal{S}$. Otherwise the group can contribute $0$, $\mathsf{s}$ or $2\mathsf{s}$, through $\emptyset$, $\mathcal{A}$ or $\mathcal{A}\cup\mathcal{B}$. So a linear relation among the 129 sums gives $\mathcal{S}$. The norm is at most the sum of the norms over all leaves, whose mean is at most $\mathsf{B}/4$, as in Theorem 3. ∎

With only 4,096 leaves, about $2^{75}$ steps suffice. A uniform constant term in each quotient makes the $`\mathsf{v}_i`$ uniform. Fix a basis among them, and try random subsets of the rest. A subset can be completed to a zero sum when the negative of its sum has all 128 coordinates in $`\{0,1\}`$ in that basis, which has probability $(2/3)^{128}\approx 2^{-75}$.

### Depth

Our own scheme escapes both attacks on free subtraction, since a cut changes no sum. But its nonces let an attacker steer each merge challenge, and so carry out Theorem 2(b) with one helper per level.

**Theorem 4 (depth).** Take the ring instance of Lemma 8 with any $q$. Let $1\le g\le D$ and $h=\lceil D\lceil\log_2q\rceil/g\rceil$, and let the caps satisfy $d\ge h$, $n>h\ge 2$ and $`o_{\mathrm{max}}\ge 1`$. An attacker gets a false leaf accepted with probability at least 0.49, making $1.03\cdot 2^g$ merge queries per level in expectation.

*Proof.* Start from the false leaf, with $E=1$. Merge the helpers of Theorem 2(b) on the right, one at a time, retrying the nonce until the challenge is admissible and in the wanted class. The bodies along the way may be fractional, but Check sees only the root's. As before, $\mathbb{E}\Vert Z\Vert^2\le(1+1.01h\tau^2)\beta_0^2$, while $\beta(h+1,1)^2=2\tau^2(h+1)\beta_0^2$. Apply Markov's inequality. ∎

So for $n>d$, soundness against about $d2^g$ queries needs $\lceil\log_2q\rceil>gd/D$. At $g=128$ that is half a bit per level, against the 6 to 8 bits that Lemma 7 pays at our parameters and depths up to about 30.

This bounds the whole length of $q$, so at depth 20 it asks for only about 10 bits. In the unhashed scheme the half bits come on top of the norm bound. Start the chain from the cut item $`(0,n-h-1,o_{\mathrm{max}})`$ with body 0. Merge the false leaf on its right, with an admissible challenge as the first $E$, and then the helpers. The root's budget is now $\beta$, with $\beta^2\ge 2\tau^2n\beta_0^2$ for $n\ge 4$. Take $K=\lceil\log_2^{+}(96\tau q/\beta)\rceil$ and $h=\lceil DK/g\rceil$, so that Lemma 9 gives $`\Vert z'_0\Vert\le\beta_0+\beta/4\tau`$. For $n\ge\max(4,h+2)$ we get $`\mathbb{E}\Vert Z\Vert^2\le 1.01\tau^2(\Vert z'_0\Vert^2+h\beta_0^2)<0.64\beta^2`$. So if $d>h$, the false leaf, at depth $h+1$, is accepted with probability above 0.36.

For $n>d\ge 3$, soundness of the unhashed scheme against about $d2^g$ queries therefore needs $\log_2q>\log_2(\beta/96\tau)-1+g(d-1)/D$. At $g=128$ and the parameters of Section G for $2^8$ gates, this is about 46 bits at order 4 and 101 at order 12, against the 219 and 275 that we take.

## G. Parameters and costs

We size the ring instance for quadratic arithmetic programs, with $m=2N$, at most $n=4{,}096$ leaves and depth $d=20$. We take $p=3$, which gives two residue fields of size $3^{128}\approx 2^{202.9}$. The noise has $B_e=1$ and $\sigma_e=8$, so $\varepsilon_e\le 2^{-444}$ by Lemma 2(iv). [A short script](../../code/recursion/message-free-merges/parameters.py) computes the table, the sizes off chain and the counts of operations below. It sizes a body by the volume of the ball of radius $\beta$, which is the length of an ideal encoding.

A tree of depth $d$ and order $o$ has at most $`\sum_{i\le o}\binom{d}{i}`$ leaves, which here is 1,351 at $o=3$ and 6,196 at $o=4$. So we need $`o_{\mathrm{max}}\ge 4`$, while $`o_{\mathrm{max}}=12`$ admits every shape without cuts. A pair of figures with a slash gives the values for these two caps.

We allow each kind of challenge an error of $2^{-128}$ per query in the all-leaves game, which means that $`2CMnd\,\kappa_0\le 2^{-128}`$ and $M^2\mu\le 2^{-128}$. The leaf challenge is ternary, of fixed weight, on degrees below 128. Each of the two terms of $\kappa(H,k)$ gets $\kappa_0/2$. For $N=2^8$ this gives $k_i$ rising from 227 to 309, with $`k_{*}=417`$ and $K_0=429.9$. The third condition of Lemma 7, the one for decoding, then decides the length of $q$. Any prime of that length has $\mu'\le 2^{-202}$.

The rank $r$ is the least for which LWE needs a BKZ block size of at least 624, as ML-DSA-65 does. We use the primal core-SVP estimate of [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092). This is the least $b$ with $`\sigma_e\sqrt{b}\le\delta_b^{\,2b-l-1}q^{\,1-rD/l}`$ for some dimension $l$, where $\delta_b$ is the root Hermite factor ([conventions](../../conventions.md#lattices)). At these ranks we estimate block sizes above 6,000 for Module-SIS, against 638 for ML-DSA-65.

| Gates per residue field, $N$ | $2^8$ | $2^{11}$ | $2^{16}$ |
|-|-|-|-|
| Merge error per level, $\kappa_0$ | $2^{-165}$ | $2^{-171}$ | $2^{-181}$ |
| Deviation $\sigma$; weight of $\rho$ | 9.2; 38 | 9.5; 41 | 9.9; 46 |
| Height $`H_{20}`$ | 5,524 | 5,708 | 6,014 |
| $\log_2\beta$ | 51 / 107 | 53 / 109 | 56 / 112 |
| $\log_2q$ | 219 / 275 | 224 / 280 | 232 / 288 |
| Rank $r$ | 50 / 64 | 52 / 65 | 54 / 67 |
| Block size for LWE | 624 / 637 | 638 / 634 | 639 / 635 |
| Witness | 26 kB | 208 kB | 6.6 MB |
| One commitment | 364 / 581 kB | 387 / 600 kB | 416 / 636 kB |
| Body at the root | 3.5 / 8.1 MB | 29 / 65 MB | 0.9 / 2.1 GB |
| Expanded keys | 0.6 / 0.9 GB | 4.8 / 7.4 GB | 160 / 250 GB |
| Bits from LWE: unhashed; hashed, all leaves | 79.0; 73.0 | 76.0; 70.0 | 71.0; 65.0 |
| Bits from 32-byte digests: one leaf; all leaves | 77.5; 69.6 | 75.5; 67.6 | 72.2; 64.2 |

**Bits.** The last two rows show what our proof guarantees in the random-oracle model. They give $\log_2$ of the work $t_A=Q$ at which one part of the bound reaches 1, leaving out the decoding time $t_D$. For LWE we assume that $`\mathrm{Adv}_{\mathrm{LWE}}(t)=t/2^{182}`$, from the classical core-SVP cost at block size 624. The reduction runs the adversary about $QM/\epsilon$ times, so the work enters squared. At the best $\epsilon$, that leaves $(182-\log_2(8CM))/2-1$ bits, with $(n+1)M$ in place of $M$ for all leaves of the hashed scheme.

For 32-byte digests we assume that $`\mathrm{Adv}_{\mathrm{CR}}(t)=t^2/2^{257}`$. This gives $\frac{1}{3}(255-2\log_2\mathsf{f})$ bits, where $\mathsf{f}$ is the factor before $\mathsf{cr}$ in Corollary 2. Digests of 48 bytes would raise this to between 107 and 112 bits for all leaves, but the LWE term would still hold the bound to between 65 and 73.

These figures are for one proof under one parameter set. With one full proof for each of the 4,096 blocks of [an epoch](../../conventions.md#working-values) (end of Section E), the part for 32-byte digests at $N=2^8$ reaches 1 at about $2^{62}$ work in place of $2^{70}$. With chosen parameters (end of Section D) the bound is multiplied by the number $Q'$ of key queries, so each doubling of $Q'$ takes at least a bit off the figure for LWE, and $Q'=Q$ at least halves it.

Using the witnesses costs more. At $N=2^8$, work $2^{70}$ gives an extractor of about $2^{149}$ steps, more than a collision of 32-byte digests costs. An argument that needs such digests to resist collisions by the extractor must stop it after $(1+QM)/\epsilon$ runs, and at the best $\epsilon$ its bound reaches 1 at about $2^{59}$ work.

**Bytes on chain.** In the hashed scheme, each leaf puts two 32-byte digests on chain. The shape takes 2 bits per leaf. There is about one nonce per leaf, and a counted nonce (Lemma 3(ii)) takes about 3 bits on average. That makes 65 bytes per leaf, without the statement and the share of the final proof. A random 16-byte nonce would make it 80.

**Bytes off chain.** At $N=2^8$, a leaf's two commitments take 730 / 1,160 kB, against 26 kB for its witness. All of them travel to whoever makes the final proof, 3.0 / 4.8 GB in all. Commitments barely grow with the circuit, so the merged proof does become smaller than the list of witnesses. Among powers of two, that happens from $2^{13}$ / $2^{14}$ gates on. About half of each witness is the quotient of Section A, which a verifier who checks the gates does not need. Against the wires alone it happens from $2^{15}$ gates on, at both caps. A list of succinct proofs, one for each leaf, also merges by joining and cuts by deleting. In [our leading designs](../../conventions.md#our-sizes) a wallet uploads 81 to 286 kB for the reference payment, less than one commitment here.

**Work.** At $N=2^8$, a leaf computes $(r+2)(m+C-\nu)$ ring products modulo $q$, about 80,000 / 100,000. One try of Merge multiplies $c$ by the $m+2(C-\nu)=2{,}552$ entries of $Z_1$, over the integers. Check takes about 130,000 / 170,000 ring products for the body. In the hashed scheme it takes $3(r+2)$ more per leaf for the root's syndrome, or 640,000 / 810,000 for a full tree, and it hashes every commitment, 3.0 / 4.8 GB in all.

The unhashed scheme does more of both. It needs the syndrome at every node, which takes $4(r+2)$ products per leaf. Each merge query holds two syndromes, 2.2 / 3.5 MB, and with the leaf queries that makes 10 / 17 GB of hashing for a full tree. These counts leave out the arithmetic modulo $p$, for Horner's rule and for $V$ at each leaf. A merger that does not trust its two inputs must also run Check on each.

A final proof for the hashed scheme would have to prove the hashing of the commitments, about 11,400 / 18,200 blocks of 64 bytes per leaf, along with the identities $V$, the sum of the syndromes and the checks on the body. Its verifier would make two oracle queries and compute two hashes per leaf.

**The integer instance.** At $\lambda=128$, depth 20 and order 12, Lemma 5 gives $k=748$ and $\log_2q\approx 72{,}000$, against 275 in the ring. So this instance is only of asymptotic interest. It rests on LWE with a subexponential ratio of modulus to noise, for a depth fixed at setup.

## H. What is left open

**How fast must the modulus grow?** In the ring, Theorem 4 demands half a bit per level. Lemma 7 pays 6 to 8 at depths up to about 30, and ever more beyond that, since $k_i$ grows with the height. Would a fixed number of bits per level suffice at every depth? In the other direction, we have not shown that the numbers of helpers in Theorems 2(b) and 4 are the least possible, and other multipliers in Lemma 9 might need fewer. Section F also does not treat other kinds of commitment, merges with messages, or the growth of the norm.

**Would challenges with several rows help?** Theorems 3 and 4 cover only $t=1$. For $t\ge 4$, Lemma 26 of [releasing and absorbing proofs](release-then-absorb.md) bounds a moment of the height, and suggests that more rows lose less height at each level. Do parts (a) and (b) of the merge property then cost fewer bits of $q$ than in Lemma 7, and does Theorem 1 carry over? Does Proposition 1 then hold with $\log_2q$ linear in $n$?

**Must the merge challenge be Gaussian?** For extraction, an approximate sampler will do: if its probabilities are at most $2^{\mathsf{s}}$ times those of $\chi$, it multiplies $\kappa$ by $2^{\mathsf{s}}$. But Lemma 6 does not cover challenges of fixed weight, and these can be much more concentrated than their number suggests. There are $\binom{256}{25}2^{25}\approx 2^{140}$ ternary polynomials of weight 25 and degree below 256. At $p=3$, a trinomial in $X^{64}$ vanishes in a given residue field. It has eight multiples of weight 3 on each class of exponents modulo 64. Taking one from each of eight nonzero classes, and adding 1, gives $\binom{63}{8}8^8$ challenges that equal 1 in that field. Together they have mass above $2^{-84}$.

**Can the leaves be lighter?** Only the inner nodes are free of messages. Each leaf still sends one, the commitment $t_u$, between its challenge $\rho$ and the first merge. Our theorems do not cover merges that forget the leaves' commitments. Nor do they cover relations that contain the keys $A$ or $B$, or give simulation extractability, which is extraction from a prover who has seen simulated proofs.
