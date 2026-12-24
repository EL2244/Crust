# Four limits on rerandomizing a proof without recursion

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a proof can pass through several hands on its way to the chain, and [those who handled it earlier should not recognize it](../../goals.md#r18). So a *stranger*, who shares no secret with the prover and has no witness, must be able to *rerandomize* the proof: to turn it into another that cannot be linked to the first. We call one such step a *hop*. Tachyon makes its hops by recursion, and [hash-based proofs can do the same](../../08-zero-knowledge.md): the stranger proves that they know a valid proof.

With pairings there is a more direct way. The proofs of [Groth and Sahai](https://eprint.iacr.org/2007/155) can be rerandomized by algebra alone, any number of times. [Belenkiy et al.](https://eprint.iacr.org/2008/428) show how, and [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012) go on to change the statement as well. From LWE, [Afshar et al.](https://eprint.iacr.org/2024/1806) build homomorphic proofs, but out of a scheme for delegating computation, and each evaluation proves that its inputs verify, which is recursion again. Could lattices do it by algebra alone?

We try four natural approaches, three with lattices and one with ideal proofs, and show what each must pay. In the first the proof's vector gets wider at every hop, and in the second the proof can be forged or leaks its message. In the third the verifier's equation needs many unknowns, and in the fourth the proofs turn out to nest after all. Each result has its own model and assumptions. Together they still leave room for a scheme with a few hops, and they do not show that recursion is necessary.

## An example to keep in mind

Suppose that we want to prove that some lattice commitments hold bits. Let the commitments determine a public matrix $A$, built so that a trapdoor for it should be hard to find unless they do. The proof is such a trapdoor, in the sense of [Micciancio and Peikert](https://eprint.iacr.org/2011/501): a matrix $T$ of short columns with $AT=G$ modulo $q$, where $G$ is a fixed gadget matrix. The verifier checks this equation and a bound on the operator norm of $T$.

A hop first *shifts* each commitment, by adding a fresh commitment to zero. Suppose that whoever chose the shift can carry the trapdoor along to the new matrix. The carried trapdoor is still recognizable. But a trapdoor can sample short preimages without revealing itself, so the holder uses it to sample a new trapdoor, one column at a time. This replaces $T$ by $P+TZ$, where $Z$ is a short integer matrix and $P$ is noise that hides $TZ$.

We call this template *trapdoor resampling*. It serves as an example, with no claim of security, and its cost is plain. The sampler's output is wider than the trapdoor that it uses, so every hop multiplies the width, and soon the columns are no longer short. Is that the fault of this sampler, or of the whole approach?

## The four limits

**1. Affine hops make the vector wider (Section B).** Let the proof be a short vector $T$, roughly Gaussian on a lattice coset, and let a hop output $XT+y$ for a secret integer matrix $X$ and noise $y$. To hide its input statistically, the output must be wide enough to cover the distance between two inputs after $X$ has acted on them. An integer matrix can shrink that distance much only by ignoring most directions. If it ignores nearly all of them, a forger can run the hop with no input at all.

Theorem 1 turns this into a bound, provided that $X$ comes from a small family, the hop's randomness depends only mildly on its input, and anyone can sample the commitments. For general integer matrices the bound is only asymptotic. It is concrete if $X$ contracts no direction, as when it is a nonzero integer scalar: each hop then multiplies the width by a factor of at least order $\sqrt{M}$ in dimension $M$. Under further asymptotic conditions, even rational matrices leave a proof of $\Omega(k^2)$ bits after $k$ hops. The bound for integer matrices also holds for computational unlinkability, against an observer who has a second vector for the same commitments and can list the family. Proposition 2 is a version for one column at a time, aimed at trapdoor resampling.

For a sense of scale, take randomness that ignores the input. We [estimate](../../code/zero-knowledge/lattice-rerandomisation-growth/estimates.py) that a 1 MB proof of fixed dimension lasts at most 44 hops if $X$ is an integer scalar, and 56 if it is one of $2^{20}$ non-contracting matrices. If the dimension may grow, these become 59 and 114. The estimates rest on assumptions about the lattice parameters (Section G.2). They are for the security of ML-DSA-65, and become vacuous at $2^{24}$ matrices. At the security of ML-DSA-44 the first count is 53, and $2^{12}$ matrices make them vacuous. All these counts hold for any unlinkability error up to $2^{-9}$, and do not fall with it. By comparison, [our recursive prototype](unlinkable-reproofs.md) for a toy relation stays at 109 kB. Its soundness under recursion is assumed, as is a condition on its circuit that unlinkability needs.

**2. Short polynomial moves allow a forgery or a leak (Section D).** This limit and the next concern schemes that, like Groth and Sahai's, have two indistinguishable modes, one hiding and one binding. When a Groth–Sahai commitment shifts, the proof is corrected by a few cross terms. To imitate this over the integers, cut the commitment and proof into blocks, and build a hop from short *moves* that add to every block a polynomial in the earlier ones.

The trouble is that such a move can be applied a real number of times, as well as a whole number. Theorem 3 uses these real powers either to forge a proof or to learn the committed message, in polynomial time if the degree and the number of blocks are fixed. It assumes that the verifier's bounds leave room for half a step of the moves and their commutators, and that a noticeable share of the values a commitment can hold lies far from any that soundness tolerates.

**3. An equation that follows public shifts must be wide (Section E).** Let the verifier check a linear equation in a short vector, with a matrix that depends on a commitment, and let anyone be able to update the vector when the commitment shifts. A familiar way to argue soundness is to exhibit a short dual vector that excludes a false commitment.

Theorem 4 limits this kind of argument when it has room to spare. Multiply the false commitment's equation by the dual vector. The right side must then be at least a sixth of the equation's modulus away from zero. A worst-case bound on the left side, for honest vectors and with an allowance for twenty further shifts, must stay below a twelfth. The theorem covers commitments with one secret modulo a prime $q$, and attackers who can afford time about $q^2$. If the modes look alike and the messages stay hidden, one such dual vector can exclude at most about a sixth of the $q$ values. And excluding even one value between the two honest messages takes many unknowns. In the examples of Section G.2 the lower bound is about 1 to 3 times $n_0$, the rank below which lattice reduction can find the commitment key's short error vector. This is a bound on the width of one equation, rather than on bytes or time.

**4. Ideal proofs must nest (Section F).** Now leave lattices aside, and give the scheme ideal proofs that can be rerandomized or otherwise altered, at most $H$ times in succession. Let the statement be about a function that is given as an oracle. Theorem 5 shows that a sound, witness-indistinguishable scheme with $k$ unlinkable hops must nest proofs inside proofs, to depth at least $\lceil(k+1)/(H+1)\rceil$. If the ideal proofs carry their witnesses and can only be rerandomized, the size is at least linear in $k/(H+2)$. For 1,024 hops and the parameters of Section G.2, which call for a security parameter $\lambda\ge 210$, the bound is 11 kB at $H=0$, but only 0.26 kB at $H=40$. The theorem says nothing about relations that use no oracle.

Section G lists what each model leaves out, and so where to look for a way around: computational unlinkability against other observers, folding, long moves and correlated secrets are among the openings. Two other pages take up the same question, for [proofs whose hash is only an oracle](rerandomising-proof-barriers.md) and for [lattice certificates that move without growing](lattice-certificate-lightning.md).

## A. Conventions

A scheme has a *public string* (its common reference string), a prover, a public deterministic *check* and a public hop, which keeps no state and draws fresh randomness each time. We call the thing that is passed along, a proof together with its commitments, an *object*. It is *valid* if the check accepts it, and any holder can run the hop on it. All the parties and attackers here are classical, so the limits also bind a scheme that is meant to resist quantum attackers.

Sections B, D, E and F can be read independently, except that D and E share the lemmas of Section C. Each section fixes its own letters. Throughout, $\log$ is $\log_2$, $\log^{+}x=\max(0,\log x)$, and $\mathrm{SD}$ is statistical distance. We write $|\cdot|$ for the Euclidean norm of a vector and the operator norm of a matrix. The singular values of a matrix $Y$ with $M$ columns are $\sigma_1(Y)\ge\ldots\ge\sigma_M(Y)\ge 0$. For a modulus $q$, $\mathrm{cm}(x)$ is the centered representative of $x$, in $(-q/2,q/2]$, taken coordinatewise.

The successive minima of a lattice $L$ of rank $n$ are $\lambda_1(L),\ldots,\lambda_n(L)$. Minkowski's inequality says that their product is at most $n^{n/2}\det L$, and the vectors of an LLL basis have norm at most $2^{(n-1)/2}\lambda_n(L)$. Hermite normal forms and convex quadratic programs take polynomial time. Two theorems call a standard lattice algorithm and take its running time as a parameter: enumeration or integer programming in Theorem 1, and lattice reduction such as BKZ in Theorem 4.

Two lemmas are [proved in Lean](../../lean/zero-knowledge/lattice-rerandomisation-growth/). Lemma 4 is proved for finitely many inputs and headers, with countable randomness, in the terms of Section B.1 (`shared_randomness`). Lemma 14 is proved for the loop in its proof, which always stops (`run_inv` bounds its steps) and yields the subspaces whichever columns it picks (`thin_fat`, `thin_fat_run`).

## B. Affine hops make the vector wider

Start with the simplest hop, which adds independent noise and outputs $T+y$. Let the inputs be Gaussian of width $s$ in dimension $M$. Two of them lie at a distance of order $s\sqrt{M}$. An observer who knows both, and wonders which was rerandomized, looks at the output along the line that joins them. Along any one line, a Gaussian output of width $s'$ spreads only over a distance of order $s'$. So the observer can tell the two cases apart unless $s'$ is at least of order $s\sqrt{M}$. Unless the lattice gets coarser too, each hop adds about $\frac12\log M$ bits to every coordinate.

A cleverer hop might first multiply $T$ by a secret matrix $X$, or let its randomness depend on $T$, as rejection sampling does. Within limits the argument survives both. It then has three steps.

1. Most values of the randomness could have been drawn for many different inputs. Many of those inputs must land close together, on the scale of the output's width, or the observer's test would work (Lemma 4).
2. So $X$ maps a good share of a Gaussian into a small ball. This bounds the sum of squares of most of its singular values in terms of the growth $s'/s$ (Lemmas 3 and 5).
3. An integer matrix with such a bound has low rank (Lemma 2). If the growth is small, the output therefore lies in a space of low dimension, which a forger can search without holding any input (Theorem 1).

[Devevey, Fawzi, Passelègue and Stehlé](https://eprint.iacr.org/2022/1249) (Section 3) prove lower bounds with the same rate in a different model, that of rejection sampling in Lyubashevsky's signatures. [Boneh, Partap and Rotem](https://eprint.iacr.org/2023/1241) deal with the growth in a construction, their publicly rerandomizable lattice commitments.

### B.1 Model

**Objects.** Objects come in *levels*, and a hop takes level $h$ to level $h+1$. An object of level $h$ is a pair $o=(c,T)$. The *header* $c$ stands for the commitments. It determines, efficiently, a lattice $L_c$ with $q\mathbb{Z}^{M_h}\subseteq L_c\subseteq\mathbb{Z}^{M_h}$ and a vector $v_c\in\mathbb{Z}^{M_h}$. If $o$ is valid then $T\in v_c+L_c$ and $|T|\le b$. Put $M=\max_hM_h$.

**Hops.** The randomness of a hop is a triple $r=(c',X,y)$: a new header, a rational matrix and a shift. The output is $(c',XT+y)$, and $X$ stays secret. The map takes the old coset into the new one, so $`XL_c\subseteq L_{c'}`$ and $`Xv_c+y\in v_{c'}+L_{c'}`$. Three parameters say how much freedom the hop has.

- $\Xi\ge 1$ bounds the matrix: $|X|\le\Xi$.
- $F$ bounds the choice of matrix, in bits. For each pair $(c,c')$ there is a set of at most $2^F$ matrices such that every $X$ that occurs is a real multiple of one of them. Scalar matrices have $F=0$.
- $W\ge 1$ bounds how much the randomness depends on $T$. There is a *blind distribution* $\nu_c$, which can be sampled efficiently from $c$ alone, and on input $T$ the hop draws $r$ with probability $a_T(r)\nu_c(r)$, where $0\le a_T(r)\le W$. We say that the randomness has *density* at most $W$ against $\nu_c$.

At $W=1$ the randomness ignores $T$. Rejection sampling with acceptance rate $1/W$ has density at most $W$, but $W$ can also be large for a hop that never aborts.

**Gaussians.** Put $\rho_s(x)=\exp(-\pi|x|^2/s^2)$, and let $`D_{v+L,s}`$ be the distribution on $v+L$ proportional to $\rho_s$. We call $s$ its *width*. The smoothing parameter $\eta(L)$ is the least $s$ with $`\rho_{1/s}(L^{*}\setminus 0)\le 1/3`$, where $`L^{*}`$ is the dual lattice. Above this width a discrete Gaussian behaves much like a continuous one.

**Honest objects.** At level $h$ they follow a distribution $`\mathcal{D}_h`$ on valid objects, which draws a header $c\sim\pi_h$ and then a vector $T\sim\mu_c$. The vector is Gaussian up to a factor $C\ge 2$, meaning that $`\mu_c\le C\cdot D_{v_c+L_c,s_h}`$ pointwise. This allows, for instance, a Gaussian whose tail has been cut off. For all $c$ in the support of $\pi_h$ we require $\eta(L_c)\le\eta_h$ and $\lambda_1(L_c)\ge l_h$, and the width must satisfy $`s_h\ge\sqrt{2}\,\eta_h`$. Three ratios will matter.

- The *growth* $`g_h=s_{h+1}/s_h`$ is the factor by which a hop widens the vector.
- The *slack* $\Gamma_h=s_h/\eta_h$ is how far the width stands above smoothing. It is what costs bits: about $\log\Gamma_h$ or more per coordinate.
- The *skew* $\kappa_h=\eta_h/l_h$ is large if the lattice is much finer in some directions than in others.

Level $h$ is *open* if $\pi_h$ can be sampled efficiently without a witness or a trapdoor.

**Unlinkability** is statistical, and is asked only for honest inputs. For $`o\sim\mathcal{D}_h`$, the input and output must be close to independent honest objects:

```math
\mathrm{SD}\big((o,\mathsf{Hop}(o)),\ \mathcal{D}_h\times\mathcal{D}_{h+1}\big)\le\varepsilon.
```

**Security.** The scheme is *$`\lambda`$-secure* if every algorithm that gets no witness, runs in time $\tau$ and outputs a valid object with probability $p$ has $\tau/p\ge 2^{\lambda}$. For a relation whose witnesses are hard to find, knowledge soundness implies such a bound, because the extractor would turn that algorithm into one that finds a witness.

**The blind search.** Our forger runs $J$ hops with no input vector. At an open level $h$ it samples a header $c_0\sim\pi_h$, and then $`r_i=(c_i,X_i,y_i)\sim\nu_{c_{i-1}}`$ for $i=1,\ldots,J$. It composes these hops into one affine map $T\mapsto YT+y$. Whatever the input would have been, the output lies in $`y+Y(v_{c_0}+L_{c_0})`$. If $`\mathrm{rank}\,Y\le n`$, the forger searches this set for a point that is valid with header $c_J$. Let $\tau_J(n)$ bound its time.

For any check, $`\tau_J(n)\le(2b+1)^n\,\mathrm{poly}`$ by enumeration. The set consists of integer points in an affine space of dimension at most $n$, so a valid point is fixed by at most $n$ suitable coordinates, each an integer in $[-b,b]$. We can do better for a *convex check*, whose valid set is the coset intersected with a convex body given by a separation oracle. Then the integer programming algorithms of [Kannan](https://doi.org/10.1287/moor.12.3.415), and of [Dadush, Peikert and Vempala](https://arxiv.org/abs/1011.5666), give $`\tau_J(n)\le n^{O(n)}\,\mathrm{poly}`$. We use this second bound only in asymptotic statements.

### B.2 Lattice lemmas

The first lemma collects standard facts about Gaussians above smoothing, with the constants that we need.

**Lemma 1 (smooth Gaussians).** Let $L\subset\mathbb{R}^M$ have full rank, and let $\eta=\eta(L)$, $v\in\mathbb{R}^M$ and $s\ge\eta$.

- (a) For a matrix $\Pi$ with $0\prec\Pi\preceq\eta^{-2}I$, we have $`\sum_{x\in v+L}e^{-\pi x^t\Pi x}\in[\frac{2}{3},\frac{4}{3}]\cdot\det(\Pi)^{-1/2}/\det L`$.
- (b) For $`T\sim D_{v+L,s}`$, a unit vector $u$ and $t\ge 0$, we have $\Pr[|\langle T,u\rangle|>t]\le 4e^{-\pi t^2/s^2}$.
- (c) $\lambda_M(L)\le 2\eta\sqrt{M}$.
- (d) Every point has $`D_{v+L,s}`$-mass at most $2(\eta/s)^M$, and at most $`2\prod_{i\le n}(\lambda_i(L)/s)`$ for each $n\le M$.
- (e) If $L$ and $v$ are rational and $s\ge M2^{(M+1)/2}\eta$, then a polynomial-time sampler outputs each $x$ with probability at least $`D_{v+L,s}(x)/2`$, given exact one-dimensional samplers.

*Proof.* (a) By Poisson summation the sum is $\det(\Pi)^{-1/2}/\det L$ times $`\sum_{y\in L^{*}}e^{-\pi y^t\Pi^{-1}y}e^{2\pi i\langle y,v\rangle}`$. Since $\Pi^{-1}\succeq\eta^2I$, the terms with $y\ne 0$ have absolute sum at most $1/3$.

(b) Completing the square and using (a), $`\mathbb{E}\,e^{2\pi t\langle T,u\rangle/s^2}=e^{\pi t^2/s^2}\rho_s(v-tu+L)/\rho_s(v+L)\le 2e^{\pi t^2/s^2}`$. Markov's inequality at $e^{2\pi t^2/s^2}$ gives $2e^{-\pi t^2/s^2}$ for each sign.

(c) Suppose that all points of some coset have norm above $\eta\sqrt{M}$. Then $`\rho_{\eta}\le e^{-\pi M/2}\rho_{\sqrt{2}\eta}`$ on that coset, and (a) gives $`\frac{2}{3}\le\frac{4}{3}\,2^{M/2}e^{-\pi M/2}`$, which is false for $M\ge 1$. So every point of $\mathbb{R}^M$ is within $\eta\sqrt{M}$ of $L$. Now suppose that the lattice vectors of norm at most $2\eta\sqrt{M}$ lie in a hyperplane, and take $x$ orthogonal to it, of norm $\eta\sqrt{M}+\zeta$. The lattice point nearest to $x$ is off the hyperplane and has norm at most $2\eta\sqrt{M}+\zeta$. As $L$ is discrete, this is a contradiction for small $\zeta>0$.

(d) The mass of a point is at most $1/\rho_s(v+L)$. By (a), $`1\le\rho_{\eta}(L)\le\frac{4}{3}\eta^M/\det L`$ and $\rho_s(v+L)\ge\frac{2}{3}s^M/\det L$, which gives the first bound. For the second, (a) also gives $\rho_s(v+L)\ge\rho_s(L)/2$. Let $L_0$ be the sublattice spanned by vectors that attain $\lambda_1,\ldots,\lambda_n$. Poisson summation and Hadamard's inequality give $`\rho_s(L)\ge\rho_s(L_0)\ge s^n/\det L_0\ge\prod_{i\le n}s/\lambda_i`$.

(e) By (c), an LLL basis has Gram–Schmidt norms $\beta_i\le 2^{(M+1)/2}\eta\sqrt{M}$, so $s/\beta_i\ge\sqrt{M}$. The randomized nearest-plane sampler of [Gentry, Peikert and Vaikuntanathan](https://eprint.iacr.org/2007/432) outputs $x$ with probability $`\rho_s(x)/\prod_i\rho_{s/\beta_i}(\mathbb{Z}-\xi_i)`$, for some reals $\xi_i$. Each factor of the denominator is at most

```math
\frac{s}{\beta_i}\Big(1+\frac{2e^{-\pi M}}{1-e^{-\pi M}}\Big)\le\frac{s}{\beta_i}\Big(1+\frac{1}{10M}\Big),
```

and $\prod_i\beta_i=\det L$. With (a), the ratio of the sampler's probability to $`D_{v+L,s}(x)`$ is at least $\frac{2}{3}e^{-0.1}>\frac{1}{2}$. ∎

A map from one lattice into another cannot shrink volumes at will. For an integer matrix, the nonzero singular values multiply to at least 1. So if their squares have a small sum, there can be only a few of them.

**Lemma 2 (rank).**

- (a) Let $L\subset\mathbb{R}^M$ have full rank, and let $Y$ map it into a lattice $L'$. If $`\mathrm{rank}\,Y\ge n`$, then $`\sigma_1(Y)\cdots\sigma_n(Y)\,(2\eta(L)M)^n\ge\prod_{i\le n}\lambda_i(L')`$.
- (b) Let $Y$ be an integer matrix with $|Y|\le\Xi$, where $\Xi\ge 1$. If the squares of all but at most $j$ of its singular values sum to at most $\Phi$, then $`\mathrm{rank}\,Y\le j+\max(4\Phi,j\log\Xi)`$.

*Proof.* (a) By Lemma 1(c), $L$ has $M$ independent vectors of norm at most $2\eta\sqrt{M}$, and $n$ of them have independent images. These images span a sublattice of $L'$ of determinant at most $\sigma_1\cdots\sigma_n(2\eta\sqrt{M})^n$, whose minima are at least those of $L'$. Apply Minkowski's inequality and $n\le M$.

(b) By Cauchy–Binet, the product of the nonzero $\sigma_i^2$ is a sum of squares of integer minors, so it is at least 1. Let $n$ be the number of nonzero singular values other than the exceptions. The inequality of arithmetic and geometric means gives $1\le\Xi^j(\Phi/n)^{n/2}$. If $n>4\Phi$, this implies $`2^n<\Xi^j`$. ∎

The next lemma says that a map which often sends a Gaussian vector into a small ball must be small in all but a few directions. Each direction in which it is large costs a constant factor in probability.

**Lemma 3 (spectrum).** Let $`T\sim D_{v+L,s}`$, with $L$ of full rank and $s\ge\sqrt{2}\eta(L)$. Suppose that $\Pr[|YT+z|\le R]\ge e^{-w}$, where $R>0$ and $w\ge 1$. Then the squares of all but at most $14w$ singular values of $Y$ sum to at most $14R^2/s^2$. If also $s/\eta(L)>2e^{4.2w}$, then $|Y|^2\le 4e^{8.3w}R^2/s^2$.

*Proof.* Let $t_0$ minimize $|Yt+z|$ over real $t$. By orthogonality, the event implies $|Y(T-t_0)|\le R$. We bound its probability by a Gaussian sum, capping the singular values so that the sum stays above smoothing. Let $u_i$ be the right singular vectors of $Y$, put $x_i=ws^2\sigma_i^2/R^2$, fix a cap $`0<\chi\le s^2/\eta^2-1`$, and put

```math
P=\sum_i\min(x_i,\chi)\,u_iu_i^t/s^2\preceq wY^tY/R^2.
```

The event implies $(T-t_0)^tP(T-t_0)\le w$, so $`e^{-w}\le e^{\pi w}\,\mathbb{E}\,e^{-\pi(T-t_0)^tP(T-t_0)}`$. After completing the square, the numerator of this mean is at most a shifted Gaussian sum with $\Pi=s^{-2}I+P\preceq\eta^{-2}I$. Applying Lemma 1(a) to the numerator and the denominator gives

```math
\prod_i\big(1+\min(x_i,\chi)\big)\le 4e^{2(\pi+1)w}.
```

For the first claim take $\chi=1$. Since $\ln(1+x)\ge x\ln 2$ on $[0,1]$, we get $`\sum_i\min(x_i,1)\le 2(\pi+1+\ln 2)w/\ln 2<14w`$. So at most $14w$ indices have $x_i\ge 1$, and the others have $\sum x_i\le 14w$. For the second claim take $\chi=s^2/\eta^2-1$. Then $1+\chi>4e^{8.4w}$, so no $x_i$ reaches the cap, and $x_1\le 4e^{8.3w}$. ∎

### B.3 Two inputs with the same randomness

Now we make the observer's test precise. The observer does not know $X$, and so does not know along which line to look. But there are at most $2^F$ candidates, and the observer tries them all. The lemma needs neither lattices nor linear maps, only that the output has light tails in every direction.

**Lemma 4 (shared randomness).** Let $c\sim\pi$ and $T\sim\mu_c$ be any discrete distributions. Let the randomness $r=(c',\Psi,y)$ have distribution $a_T\nu_c$ with $0\le a_T\le W$, where $\nu_c$ need not be samplable. Here $\Psi$ is any map into a Euclidean space that is a real multiple of one of $2^F$ maps fixed by $(c,c')$, and the output is $(c',\Psi(T)+y)$. Let $t\ge 0$, and let $Q$ be a distribution of pairs $(c',T')$ with two properties.

- The pair of input and output is $\varepsilon$-close to an input paired with an independent sample of $Q$.
- There are centers $m=m(c')$ such that, under $Q$, $\Pr[|\langle T'-m,u\rangle|>t\mid c']\le\delta$ for every $c'$ and every unit vector $u$.

For $d>0$, call $(c,r)$ *shared* if some $T_0$ has

```math
\mu_c\{T:a_T(r)>0,\ |\Psi(T)-\Psi(T_0)|\le 2t\}\ge\frac{d}{2W}.
```

Then in a real hop $(c,r)$ is shared except with probability $d+(4W/d)(\varepsilon+2^F\delta)$. This is at most $2d$ if $\varepsilon$ and $2^F\delta$ are both at most $d^2/(8W)$.

*Proof.* First we define the test. For two inputs $T$ and $T_0$, let $B(c,T,T_0)$ be the set of outputs $(c',T')$ that lie far out along one of the candidate lines: some map $\Psi$ of the family for $(c,c')$ has $|\langle T'-m,\Delta\rangle|>t|\Delta|$, where $\Delta=\Psi(T)-\Psi(T_0)$. Scaling $\Psi$ by a nonzero factor does not change this condition, and $Q(B)\le 2^F\delta$ by a union bound. Run a real hop on $T$, and draw $T_0\sim\mu_c$ independently of $(T,r)$ given $c$. Then

```math
Z=\Pr[\text{output}\in B(c,T,T_0)]\le\varepsilon+2^F\delta.
```

Next we set aside randomness that few inputs use. Put $\bar{a}(r)=\sum_T\mu_c(T)a_T(r)$. Given $c$, the real randomness has distribution $\bar{a}\nu_c$, so the values with $`\bar{a}<d`$ have probability at most $d$.

It remains to show that any other unshared pair $(c,r)$ often triggers the test. Given such a pair, the input has distribution $p(T)=\mu_c(T)a_T(r)/\bar{a}\le(W/d)\mu_c(T)$. For each $T_0$, the set in the definition of "shared" has $p$-mass below $1/2$. So two independent draws $T,T_0\sim p$ have $|\Delta|>2t$ with probability above $1/2$. Their outputs $T',T''$ under $r$ satisfy $T'-T''=\Delta$, so

```math
|\Delta|^2=\langle T'-m,\Delta\rangle-\langle T''-m,\Delta\rangle.
```

If $|\Delta|>2t$, one of the two terms exceeds $t|\Delta|$ in absolute value. That puts $(c',T')$ in $B(c,T,T_0)$ or $(c',T'')$ in $B(c,T_0,T)$. By symmetry the first has probability above $1/4$ under $p\times p$, and hence above $d/(4W)$ under $p\times\mu_c$. Weighting by $\pi(c)\bar{a}(r)\nu_c(r)$ and summing, we find that such pairs $(c,r)$ have probability at most $(4W/d)Z$. ∎

For an affine hop, shared randomness is just the event that Lemma 3 asks for.

**Lemma 5 (accepted maps are small).** In the model of B.1, let $`0<d\le 1/8`$ and $\varepsilon\le d^2/(8W)$, and put

```math
w=\ln(2CW/d),\qquad\Phi=18(F+2w+2),\qquad g=g_h.
```

For a hop on $`o\sim\mathcal{D}_h`$, the following holds except with probability $2d$. The squares of all but at most $14w$ singular values of $X$ sum to at most $g^2\Phi$, and if $\Gamma_h>2e^{4.2w}$ then $|X|\le e^{4.2w}g\sqrt{\Phi}$. The proof does not need $\nu_c$ or $\pi_h$ to be samplable, or the map to take one coset into the other.

*Proof.* Apply Lemma 4 with $`Q=\mathcal{D}_{h+1}`$ and $m=0$, and write $`s'=s_{h+1}`$. By Lemma 1(b) we can take $\delta=4Ce^{-\pi t^2/s^{\prime 2}}$. Choose $t$ with $\pi t^2/s^{\prime 2}=F\ln 2+\ln(32CW/d^2)$, so that $2^F\delta=d^2/(8W)$. As $CW\ge 2$, we have $\pi t^2/s^{\prime 2}\le F+2w+2$.

For a shared pair, the event $|XT-XT_0|\le 2t$ has Gaussian mass at least $d/(2CW)=e^{-w}$. Lemma 3 with $R=2t$ bounds the sum of squares by $56t^2/s_h^2\le(56/\pi)g^2(F+2w+2)$, and $`56/\pi<18`$. Its second claim gives $|X|^2\le 16e^{8.3w}t^2/s_h^2\le e^{8.4w}g^2\Phi$. ∎

### B.4 Growth

Security now forces the rank up, and the rank forces the growth up. For integer matrices one hop is enough, and $r_0$ below is a rank that the forger can afford to search. A rational matrix can shrink a vector without losing rank, by mapping it into a finer lattice. But a finer lattice takes more bits, so for rational matrices we follow the slack rather than the width, over a window of $J$ hops.

**Theorem 1 (growth).** Let the scheme be $\lambda$-secure in the model of B.1. For the value of $d$ given in each part, let $w$ and $\Phi$ be as in Lemma 5, and let $\varepsilon\le d^2/(8W)$. Write $|o_k|$ for the number of bits in an object of level $k$.

(a) *Integer matrices.* Let level $h$ be open, let every $X$ be integral, and let $d=1/8$. Let $r_0\ge 0$ be an integer with $`2W\tau_1(r_0)<2^{\lambda}`$. Then

```math
14w+\max(4g_h^2\Phi,\ 14w\log\Xi)>r_0.
```

The growth is bounded below in each of three cases.

- If $r_0\ge 14w(1+\log\Xi)$, then $g_h^2>(r_0-14w)/(4\Phi)$.
- If every nonzero $X$ has rank at least $M'$, where $M'\ge 28w(1+\log\Xi)$, then $g_h^2\ge M'/(8\Phi)$.
- If every nonzero $X$ is *non-contracting*, meaning that $`\sigma_{M_h}(X)\ge 1`$, then $g_h^2\ge(M_h-14w)/\Phi$. This covers $X=zI$.

(b) *Rational matrices.* Let level $h$ be open, and let $J\ge 1$, $d=1/(8J)$, $`0<\theta\le 1/2`$ and $h_1=14w+\Phi/\theta^2$. Let $n$ be an integer with $`2W^J\tau_J(n-1)<2^{\lambda}`$ and with $n\ge\max\big(1,2h_1\log^{+}(\Xi/(g_i\theta))\big)$ for $`h\le i<h+J`$. Then

```math
J\log(1/\theta)\le 2\log\big(2M\kappa_{h+J}\Gamma_{h+J}/\Gamma_h\big).
```

At levels with $\Gamma_i>2e^{4.2w}$, the ratio $\Xi/g_i$ in the condition on $n$ may be replaced by $e^{4.2w}\sqrt{\Phi}$.

(c) *Size from slack.* Let level $k$ be open, with $M_k\ge 7$. Let $`2C\cdot\mathrm{poly}<2^{\lambda}`$, where $\mathrm{poly}$ is the time to draw a header and run the sampler of Lemma 1(e). Then $|o_k|\ge\log^2\Gamma_k-\log 2C$. Suppose moreover that all levels are open, that all $\kappa_h\le\kappa$ with $\kappa\ge 1$, and that (b) applies in every window with $\theta=1/2$ and $J=\lceil 4\log(2M\kappa)\rceil\le k$. Then

```math
\log\Gamma_k\ge\frac{k-J}{4}\qquad\text{and}\qquad|o_k|\ge\frac{(k-J)^2}{16}-\log 2C.
```

(d) *Any skew.* If (b) applies with $h=0$, $J=k$ and $\theta=1/2$, then $|o_k|\ge n(k/2-\log 2M)-\log 2C$.

*Proof.* (a) Put $\bar{r}=14w+\max(4g_h^2\Phi,14w\log\Xi)$. With probability at least $1-1/4-\varepsilon\ge 1/2$, the real hop meets the conclusion of Lemma 5 and has a valid output. Then $`\mathrm{rank}\,X\le\bar{r}`$ by Lemma 2(b), and the output lies in $y+X(v_c+L_c)$. The real distribution of the header and randomness has density at most $W$ against the blind one. So if $\bar{r}\le r_0$, the blind search succeeds with probability at least $1/(2W)$ in time $\tau_1(r_0)$, which contradicts security. This proves the displayed inequality and the first case.

In the second case, $`\bar{r}<M'`$ would force $X=0$ on the same event, and the search would succeed at rank 0. So $\bar{r}\ge M'\ge 2\cdot 14w(1+\log\Xi)$, and hence $4g_h^2\Phi\ge M'-14w\ge M'/2$. In the third case, for the same reason, some randomness on the event has $X\ne 0$. All its singular values are at least 1, so Lemma 5 gives $M_h-14w\le g_h^2\Phi$.

(b) Number the levels of the window $0,\ldots,J$, and run the real chain of hops from $`\mathcal{D}_0`$. Its $i$-th object is $i\varepsilon$-close to $`\mathcal{D}_i`$. Call the chain *good* if every hop meets the conclusion of Lemma 5 and the last object lies in the support of $`\mathcal{D}_J`$. It is good with probability at least $1-2dJ-J(J+1)\varepsilon/2\ge 1/2$. The real distribution of $(c_0,r_1,\ldots,r_J)$ has density at most $W^J$ against the blind one. If the composed map $Y$ had rank below $n$ on all good chains, the blind search would succeed with probability at least $W^{-J}/2$. So some good chain has $`\mathrm{rank}\,Y\ge n`$.

At each hop of that chain, at most $h_1$ singular values exceed $g_i\theta$. So the top $n$ singular values of $X/g_i$ multiply to at most $2^{h_1\log^{+}(\Xi/(g_i\theta))}\theta^n\le\theta^{n/2}$. The product of the top $n$ singular values is submultiplicative, being the operator norm of the $n$-th exterior power. Hence $\sigma_1(Y)\cdots\sigma_n(Y)\le\theta^{nJ/2}(s_J/s_0)^n$, and Lemma 2(a) gives

```math
\prod_{i\le n}\frac{s_J}{\lambda_i(L_{c_J})}\ge\Big(\frac{\theta^{-J/2}\,\Gamma_0}{2M}\Big)^n.
```

Each factor on the left is at most $s_J/l_J=\kappa_J\Gamma_J$, which proves the claim. For the last sentence of (b), use the bound on $|X|$ from Lemma 5 in place of $\Xi$.

(c) Given $c$, each $T$ has mass at most $`2C\,\Gamma_k^{-M_k}`$ by Lemma 1(d), so $|o_k|\ge M_k\log\Gamma_k-\log 2C$. It remains to show that the dimension must keep up with the slack. The valid points have Gaussian mass at least $1/C$. If $\Gamma_k\ge M_k2^{(M_k+1)/2}$, the sampler of Lemma 1(e) would output one with probability at least $1/(2C)$, which contradicts security. So $`2\log\Gamma_k<M_k+1+2\log M_k\le 2M_k`$.

For the second claim, each window gives $`\Gamma_{h+J}/\Gamma_h\ge 2^{J/2}/(2M\kappa)\ge 2^{J/4}`$. Multiply over $\lfloor k/J\rfloor$ consecutive windows ending at $k$, and use $\Gamma\ge 1$.

(d) Apply the second bound of Lemma 1(d) at the header $c_k$ found in (b), together with the last display and $\Gamma_0\ge 1$. ∎

Part (a) also holds for a computational form of unlinkability. Give the observer a second vector $T_0\sim\mu_c$ for the same header, independent of the first given $c$, and let the $2^F$ matrices be easy to list from $(c,c')$. At level 0, a prover that can prove twice under one header is such an observer. The test of Lemma 4 then runs in time $`2^F\,\mathrm{poly}`$. Let $\varepsilon$ bound the advantage, at that time, in telling $(o,T_0,\mathsf{Hop}(o))$ from $(o,T_0,o')$ with $`o'\sim\mathcal{D}_{h+1}`$ independent. The proofs of Lemmas 4 and 5 use $\varepsilon$ only in the bound on $Z$. The proof of (a) also uses it for the validity of the output, which is an efficient test too. Part (b) follows a chain of hops through events that depend on the secret $X$, so we claim it, and what rests on it, only for statistical unlinkability.

A hop that expands its randomness from a short seed is no escape if the same hop with true randomness is statistically unlinkable. The two have the same levels and check, and the theorem applies to the second.

At concrete sizes, the useful case of (a) is that of non-contracting matrices. It needs only $r_0=0$, and Section G.2 turns it into the hop counts quoted in the opening. For general integer matrices the constants are too large. Even at $F=0$, $W=1$ and $C=2$, the first case forces $g_h>1$ only if $r_0\ge 692$, while enumeration reaches only $`r_0<\lambda`$.

Asymptotically, the general case does have force. We can take $r_0$ to be about $`(\lambda-\log(W\,\mathrm{poly}))/\log(2b+1)`$ for any check, and $\Omega((\lambda-\log W)/\log\lambda)$ for a convex one. At every open level, (a) then says that

```math
\max(1,g_h^2)\,(F+\log CW)\,\log 2\Xi\ge\Omega(r_0).
```

This bounds the width. It bounds the size, through (c), only if $\eta_h$ does not grow along with the width.

The square in (c) comes from paying twice over: the slack makes each coordinate longer, and more coordinates are then needed to keep LLL from forging. Take a $\lambda$-secure scheme with a convex check and all levels open. If $C$, $W$, $\Xi/g_h$, $\kappa$, $2^F$ and $M$ are quasi-polynomial in $\lambda$, and $\varepsilon\le d^2/(8W)$, then (c) gives $|o_k|=\Omega(k^2)$ for $k$ above a polylogarithm of $\lambda$.

Part (d) is useful at $W=1$, where a convex check allows $n=\lambda/O(\log\lambda)$. It covers schemes that keep the slack small by letting the skew grow.

### B.5 One column at a time

Theorem 1 says little when $F$ or $W$ is large, and in trapdoor resampling we expect both to be. In its output $P+TZ$, the secret $Z$ is one of a great many short matrices, and the randomness of each new column leans a little on each old column. These small dependencies multiply, so at the sampler's usual width $\log W$ should grow like the square of the number of columns.

The remedy is to look at less. Fix all of the input except one column, and watch one column of the output. What remains of the resampling multiplies by a scalar and adds noise, and for this smaller hop $F$ is zero and $W$ can be small. Carrying the trapdoor along a shift may also add a secret multiple of some coordinates to the others, so the proposition below lets us watch only one block of them and fix the rest.

**Proposition 2 (one input column, one output column).** Let an output column be $x=y+\sum_jz_jt_j$, with integers $z_j$ and input columns $t_j$, and let $c'$ be the output header. Fix $j$, a block $\mathcal{B}$ of $`M_{\mathcal{B}}`$ coordinates, and $d>0$. Write $`t=t_{j,\mathcal{B}}`$ for that block of column $j$, and $\hat{c}$ for all the rest of the input. Suppose that the following hold.

- Given $\hat{c}$, the distribution of $t$ is at most $`C\cdot D_{v+L,s}`$, with $C\ge 2$, $L$ of full rank and $s\ge\sqrt{2}\eta(L)$.
- Given $(\hat{c},t)$, the triple $`(c',z_j,x_{\mathcal{B}}-z_jt)`$ has density at most $W$ against some distribution that depends only on $\hat{c}$.
- The input and $`(c',x_{\mathcal{B}})`$ are jointly $d^2/(8W)$-close to a product distribution. Under its second factor, given any $c'$, there is a center $m(c')$ with $`\Pr[|\langle x_{\mathcal{B}}-m(c'),u\rangle|>\zeta]\le 4Ce^{-\pi\zeta^2/s^{\prime 2}}`$ for all unit vectors $u$ and all $\zeta\ge 0$.
- $\Pr[z_j\ne 0]>2d$.

Then, with $w=\ln(2CW/d)$,

```math
\Big(\frac{s'}{s}\Big)^2\ge\frac{M_{\mathcal{B}}-14w}{18(2w+2)}.
```

*Proof.* Run the proof of Lemma 5 with header $\hat{c}$, $X=z_jI$ and $F=0$. Its conclusion fails with probability at most $2d$, so it holds for some randomness with $|z_j|\ge 1$. ∎

Unlike Theorem 1, this needs no hypothesis about security.

We now show that Micciancio and Peikert's sampler meets the density condition with $W$ close to $\sqrt{2}$, however many columns the trapdoor has. To find a short preimage of $u$, their sampler draws a perturbation $p$, corrects its image with a short vector $z$, and outputs $p+Tz$. The covariance of $p$ is chosen to complement that of $Tz$, so that the sum has a covariance $\Sigma$ that does not depend on $T$. In the lemma, $\phi$ plays the part of the public matrix.

**Lemma 6 (the trapdoor sampler has pair density about $\sqrt{2}$).** Let $\Lambda$ be a full-rank lattice and let $`\phi:\Lambda\to\mathbb{Z}_q^t`$ be additive. Let $T$ be a matrix of $N$ columns $t_j\in\Lambda$ with $\phi(T)=G$, where $G$ is fixed and onto. Let $\Sigma\succ 0$ satisfy $\Sigma\succeq 2\sigma^2TT^t$ and not depend on $T$. Write $`\rho_{\Sigma}(x)=e^{-\pi x^t\Sigma^{-1}x}`$ and $\Sigma_p=\Sigma-\sigma^2TT^t$. The sampler draws $p$ from $\Lambda$ in proportion to $`\rho_{\Sigma_p}`$, then draws $z$ from $`\{z\in\mathbb{Z}^N:Gz=u-\phi(p)\}`$ in proportion to $`\rho_{\sigma}`$, and outputs $x=p+Tz$.

Suppose that these Gaussian sums are smooth, each within a factor $1\pm\epsilon$ of the Gaussian's integral divided by the lattice's determinant:

- over $\Lambda$ at $\Sigma_p$, and over cosets of $\ker\phi$ at $\Sigma$;
- over $\mathbb{Z}$ and over cosets of $\ker G$, both at $\sigma$;
- over shifts of $\mathbb{Z}^{N-1}$, at every covariance $\succeq\sigma^2I/2$.

Then $(z_j,x-z_jt_j)$ has density at most $W=\sqrt{2}(1+\epsilon)^3/(1-\epsilon)^2$ against a distribution that does not depend on $T$, and $\Pr[z_j=0]\le W/\sigma$.

*Proof.* Let $T'$ and $z'$ be $T$ and $z$ without column or entry $j$, so that $y=x-z_jt_j$ equals $p+T'z'$. We sum over $z'$. Put $\Sigma'=\Sigma-\sigma^2t_jt_j^t$ and $S^{-1}=T^{\prime t}\Sigma_p^{-1}T'+\sigma^{-2}I$. Since $\Sigma_p\succeq\sigma^2T'T^{\prime t}$, we have $S^{-1}\preceq 2\sigma^{-2}I$. For $y\in\Lambda$ with $\phi(y)=u-z_jG_j$, every $z'\in\mathbb{Z}^{N-1}$ can occur, with $p=y-T'z'$. Completing the square gives, for some $\xi$,

```math
\rho_{\Sigma_p}(y-T'z')\,\rho_{\sigma}(z')=\rho_{\Sigma'}(y)\,\rho_S(z'-\xi),\qquad\det S=\sigma^{2(N-1)}\det\Sigma_p/\det\Sigma'.
```

The normalizing constants of the sampler's two draws are at least $(1-\epsilon)\sqrt{\det\Sigma_p}/\det\Lambda$ and $(1-\epsilon)\sigma^N/q^t$. So the probability of $(z_j,y)$ is at most

```math
\frac{1+\epsilon}{(1-\epsilon)^2}\cdot\rho_{\sigma}(z_j)\,\rho_{\Sigma'}(y)\cdot\frac{q^t\det\Lambda}{\sigma\sqrt{\det\Sigma'}}.
```

The reference distribution draws $`z_j\sim D_{\mathbb{Z},\sigma}`$, and then draws $y$ from its coset in proportion to $`\rho_{\Sigma}`$. It gives the same pair a probability of at least

```math
\frac{1}{(1+\epsilon)^2}\cdot\rho_{\sigma}(z_j)\,\rho_{\Sigma}(y)\cdot\frac{q^t\det\Lambda}{\sigma\sqrt{\det\Sigma}}.
```

The ratio of these is at most $W$, because $`\rho_{\Sigma'}\le\rho_{\Sigma}`$ and $\det\Sigma'/\det\Sigma=1-\sigma^2t_j^t\Sigma^{-1}t_j\ge 1/2$. The bound on $\Pr[z_j=0]$ follows from $`\rho_{\sigma}(\mathbb{Z})\ge\sigma`$. ∎

Projecting $y$ to a block does not raise the density. So for large enough $\sigma$, Lemma 6 supplies the second and fourth conditions of Proposition 2 for the sampler. We therefore expect trapdoor resampling to widen its columns by a factor of at least order $`\sqrt{M_{\mathcal{B}}}`$ per hop. We do not prove this for the template as a whole, since the proposition's conditions depend on how it is filled in.

## C. Two learning lemmas and the mode test

Sections D and E treat *dual-mode* schemes, of which Groth–Sahai proofs are an example. The public string is drawn from one of two distributions that are meant to be indistinguishable. In *hiding mode* an object should reveal nothing about the message that it commits to. In *binding mode* a secret key can read the message, and that is where soundness is defined.

We take two messages, $0$ and $\Delta$, and one public algorithm that samples honest objects for them in both modes. Then $`\varepsilon_{\mathrm{mode}}`$ bounds the advantage in telling the modes apart. Likewise $`\varepsilon_{\mathrm{hid}}`$ bounds the advantage, in hiding mode and given the string, in telling one honest object for $0$ from one for $\Delta$. Both are taken at the running time that each theorem states. Bounds on honest objects are assumed to hold always; if they can fail, add their failure probability times the number of samples.

Such a scheme cannot afford to let its messages be *learned*. Anyone can make objects for messages of their choice, and train a predictor on them. Suppose that the predictor works in binding mode. If it also works in hiding mode, that mode does not hide. If it does not, we have told the modes apart.

The learning arguments come from two papers on homomorphic encryption. [Brakerski](https://eprint.iacr.org/2012/225) shows that a scheme that can evaluate majority cannot have a learnable decryption function. [Armknecht, Gagliardoni, Katzenbeisser and Peter](https://eprint.iacr.org/2014/029) learn enough of a subgroup from samples of an unknown distribution to rule out abelian group-homomorphic encryption against quantum attackers. Related obstacles to lattice constructions appear in the work of [Brakerski et al.](https://eprint.iacr.org/2015/845) on quadratic zero tests, of [Benhamouda, Blazy, Ducas and Quach](https://eprint.iacr.org/2017/997) on hash proof systems, and of [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) on quantum money.

We need two learners, and both work for any distribution of samples. The first finds a separating hyperplane, by solving a convex quadratic program. Only a few of the samples hold that hyperplane in place, so a fresh one is unlikely to move it.

**Lemma 7 (halfspaces).** Let labeled samples $`(\xi,\ell)\in\mathbb{Q}^n\times\{\pm 1\}`$ be independent and identically distributed. Each gives a constraint $\ell(\langle\Theta,\xi\rangle-\vartheta)\ge 1$ on $(\Theta,\vartheta)$. Suppose that some $(\Theta,\vartheta)$ meets the constraints of the whole support. Then the least-norm $(\Theta,\vartheta)$ that meets the constraints of $m$ samples violates that of a fresh sample with probability at most $(n+1)/(m+1)$. The same holds if some samples carry no constraint, provided that this can be told from each sample alone.

*Proof.* Take $m+1$ samples and their least-norm point. By the optimality conditions it is a nonnegative combination of the normals of tight constraints, and by Carathéodory's theorem at most $n+1$ of these suffice. It stays optimal for every subset of the constraints that contains them. If the optimum of the other samples violates sample $i$, then removing sample $i$ changes the optimum, so it is one of those $n+1$. By symmetry, this happens for the last sample with probability at most $(n+1)/(m+1)$. ∎

The second learner keeps a set, such as the subgroup that the samples generate, and enlarges it whenever a sample falls outside. If the set can grow only a few times, then most samples must fall inside.

**Lemma 8 (chains).** Let $z_1,z_2,\ldots$ be independent and identically distributed. Let $U_0\subseteq U_1\subseteq\ldots$ be sets, with $U_i$ a function of the first $i$ samples, such that $`z_i\notin U_{i-1}`$ for at most $K$ indices $i$. Then $`\Pr[z_{m+1}\notin U_m]\le K/(m+1)`$.

*Proof.* The probabilities $`\Pr[z_{i+1}\notin U_i]`$ do not increase with $i$, and the first $m+1$ of them sum to at most $K$. ∎

The *mode test* turns a learner into a distinguisher. It accepts a list of predictors, so that the learner may guess.

**Lemma 9 (mode test).** Let $N$ predictors be computed from the string and from training samples. Draw $n'$ fresh uniform messages with honest objects for them, and output 1 if some predictor is right on all of them. If one of the predictors errs on a fresh sample with probability at most $1/(2n')$, then the output is 1 with probability at least $1/2$. In hiding mode it is 1 with probability at most $`N2^{-n'}+n'\varepsilon_{\mathrm{hid}}`$.

*Proof.* The first claim is a union bound. For the second, replace the test objects one at a time by objects for message $0$. The messages are then independent of all the predictions. ∎

## D. Short polynomial moves allow a forgery or a leak

Suppose that one part of an object holds $x$ and another holds the cross term $x^2$. To shift $x$ by 1, we add $2x+1$ to the second part. A Groth–Sahai proof follows its commitments in a similar way. So we consider hops made of short public *moves*, each of which adds to every block of the object a polynomial in the earlier blocks.

Here is a small case, with blocks $(x_1,x_2)$ and $z$, and two moves:

```math
g_1(x_1,x_2,z)=(x_1+1,\ x_2,\ z),\qquad g_2(x_1,x_2,z)=(x_1,\ x_2+1,\ z+x_1).
```

The order of the two moves changes $z$ by 1, and nothing else. So their commutator is a third short move, which acts on $z$ alone. Now apply $g_2$ a total of $t$ times. The result is $(x_1,x_2+t,z+tx_1)$, which makes sense for every real $t$. Moreover, any product of real powers can be rounded to a product of whole ones. At most half a step each of $g_1$ and $g_2$ makes the shifts of $x_1$ and $x_2$ whole, and at most half a step of the commutator does the same for $z$.

This is bad for the scheme. In binding mode the secret reads a *value* modulo $q$ from an object, and each move adds a little noise to that value. Fix a public object for the message $0$, and call a product of real powers a *loop* if it returns that object to itself.

A loop's *total noise* is a real number: the sum of each exponent times the noise of its move. It need not be zero, since it gives the change of value only for whole moves, and then only modulo $q$. Take an object with one coordinate $x$ and value $91x\bmod 101$, so that the moves $+10$ and $+9$ have noises 1 and 11. Ten steps of $+9$ and nine steps back of $+10$ form a loop with total noise 101. Halving both exponents gives another loop, with total noise $101/2$. Rounding it to five steps forward and four back moves $x$ by only 5, but moves the value by 51.

Loops can be computed from the public string, and there are two possibilities.

- Some loop adds a nonzero total of noise. Then we go around it a random real number of times, and round the result to whole moves. The object has moved by only the half steps of the rounding, so it is still short, but its value can be anywhere modulo $q$. If the check leaves room for those half steps, and the value is one that soundness forbids, we have a forgery.
- Every loop adds a total of zero. Then all routes from the public object to a given one add the same noise, and anyone can compute a route if there is one. That noise is a linear function of how often the route uses each move, with no reduction modulo $q$, and whether it is small can be learned from samples. That is a leak.

### D.1 Model

**Objects and moves.** An object is a vector $o=(o_1,\ldots,o_p)\in\mathbb{Z}^L$, cut into $p$ blocks. It carries the commitment $c=Go_1\bmod q$, with $G$ public. There are $h$ public moves $g_1,\ldots,g_h$, and $g_j$ acts by

```math
o_i\mapsto o_i+P_{j,i}(o_1,\ldots,o_{i-1}),
```

where the $`P_{j,i}`$ are integer polynomials of degree at most $\delta$, with $\delta\ge 1$. On block 1, move $g_j$ adds a constant, which is column $j$ of a matrix $H$.

To keep track of how often each move is used, adjoin *counters* $a\in\mathbb{Z}^h$ to block 1, and let $g_j$ add the unit vector $e_j$ to them. Let $\mathcal{G}$ be the group that the moves generate on $\mathbb{Z}^{L+h}$. For $g\in\mathcal{G}$, write $a(g)$ for the vector that it adds to the counters.

Put $D_1=1$, $`D_i=\delta D_{i-1}+1`$ and $D=D_p$. We will see that commutators of more than $D$ moves are trivial. For affine moves $D=p$, and for quadratic ones $D=2^p-1$.

**Honest objects and values.** There are public base objects $o^0$ and $o^{\Delta}$, and an honest object for the message $\mu$ is $`g\,o^{\mu}`$ with $g\in\mathcal{G}$. In binding mode there are a secret $s$ and a vector $\beta\in\mathbb{Z}^h$ with $`|\beta|_{\infty}\le q/2`$ and $s^tGH\equiv\beta\pmod q$. The value of an object is $v(o)=s^tGo_1\bmod q$, so move $g_j$ adds the noise $\beta_j$ to it. We require that $v(o^{\mu})=\mu$, that honest $g$ have $|\beta\cdot a(g)|\le B$, and that $`2B<\Delta\le q/2`$. The value of an honest object thus determines its message.

**The check** has two parts, and an object must pass both. The first is any $\mathcal{G}$-invariant predicate that $o^0$ satisfies, such as an equation that the moves preserve. The second is a set of bounds, about which we make the *box assumption*: they accept every integer point of $\mathrm{Box}\cdot o^0$. Here $\mathrm{Box}$ is the set of rounding corrections. It consists of products of real powers, with exponents $|t|\le 1/2$, of the moves and of the basis of their iterated commutators that Lemma 10 computes.

**Soundness.** Lattice proofs often guarantee less than the honest statement, so we fix a set $`\mathrm{Tol}\subseteq\mathbb{Z}_q`$ of *tolerated* values. Then $\varepsilon_s$ bounds the probability, in binding mode, of producing a valid $o$ with $v(o)\notin\mathrm{Tol}$. A share $\varphi$ of the values must be far from every tolerated one. Precisely, the points of the circle $\mathbb{R}/q\mathbb{Z}$ within $`|\beta|_1/2+1`$ of $\mathrm{Tol}$ have measure at most $(1-\varphi)q$.

### D.2 The real group

To define real powers in general, we take logarithms. A move $g$ acts on polynomials by substitution, through its *pull-back* $`g^{*}`$. Give the variables of block $i$ the weight $D_i$. Then $`g_j^{*}-1`$ lowers the weighted degree, so its powers eventually kill any polynomial. The move is then called *unipotent*, and the series for $`\log g_j^{*}`$ is finite on every polynomial. The logarithm turns out to be a derivation, that is, a polynomial vector field, and a real power of the move is the flow along that field.

Call a derivation $\sigma$ of the polynomial ring *triangular* if it sends each variable of block $i$ to a polynomial of weighted degree below $D_i$ in $`o_1,\ldots,o_{i-1}`$, not involving the counters. Write $\sigma_i(o)$ for the vector of these polynomials. A bracket or commutator is *left-normed* if it has the form $[\cdots[[x_1,x_2],x_3],\cdots,x_k]$.

In the next lemma, parts (a) and (b) build the real group. Part (c) reduces the search for loops and routes to linear algebra, one block at a time, and part (d) is the rounding.

**Lemma 10 (real powers and rounding).**

- (a) Each $`\ell_j=\log g_j^{*}`$ is a triangular derivation, and so is every element of the real Lie algebra $\mathfrak{n}$ that the $\ell_j$ generate. Let $`\mathfrak{n}_k`$ be the span of the left-normed brackets of $k$ or more of the $\ell_j$. Then $`\mathfrak{n}_{D+1}=0`$.
- (b) Each $\sigma\in\mathfrak{n}$ defines a map $e^{\sigma}$ of $\mathbb{R}^{L+h}$ whose pull-back is $\exp\sigma$. The sets $`N_k=e^{\mathfrak{n}_k}`$ are groups, and $\mathcal{G}\subset N=N_1$. The map $e^{\sigma}$ translates the counters by a vector $a(\sigma)$, and $o_1$ by $Ha(\sigma)$. Here $a$ is linear on $\mathfrak{n}$, zero on $`\mathfrak{n}_2`$, and additive on $N$.
- (c) Ignore the counters, and put $`\mathfrak{s}_i=\{\sigma\in\mathfrak{n}:\sigma_1(o^0)=\ldots=\sigma_{i-1}(o^0)=0\}`$ for $1\le i\le p+1$. Then $e^{\sigma}$ fixes blocks $1,\ldots,i-1$ of $o^0$ if and only if $`\sigma\in\mathfrak{s}_i`$. In that case, for $i\le p$, it adds $\sigma_i(o^0)$ to block $i$ of every point that agrees with $o^0$ below $i$.
- (d) For each $k$ there are left-normed group commutators $`u_{k,1},u_{k,2},\ldots\in\mathcal{G}`$ of $k$ moves whose logarithms form a basis of $`\mathfrak{n}_k/\mathfrak{n}_{k+1}`$, with $`u_{1,j}=g_j`$. Let $\mathrm{Box}$ be the set of products $f_D\cdots f_1$, where $`f_k=\prod_iu_{k,i}^{t_{k,i}}`$ and $`|t_{k,i}|\le 1/2`$. For every $x\in N$ there is an $f\in\mathrm{Box}$ with $fx\in\mathcal{G}$, and $`|a(f)|_{\infty}\le 1/2`$.
- (e) For rational inputs, all of this can be computed in time $(h+L+D)^{O(D)}$ times a polynomial in the input length.

*Proof.* (a) The polynomial $`P_{j,i}`$ has weighted degree at most $`\delta D_{i-1}<D_i`$. So $`g_j^{*}-1`$ lowers the weighted degree, and the logarithm series is finite on every polynomial. The identity $\exp(t\ell_j)(xy)=\exp(t\ell_j)x\cdot\exp(t\ell_j)y$ is polynomial in $t$ and holds for all positive integers, so it holds for all $t$. Its derivative at $0$ is the Leibniz rule, so $\ell_j$ is a derivation. It is triangular because $`g_j^{*}-1`$ sends a variable of block $i$ to a polynomial in the lower blocks, and sends such polynomials to others of the same kind. Brackets of triangular derivations are triangular. A bracket of $k$ of the $\ell_j$ lowers the degree by at least $k$, so one of $D+1$ kills every variable.

(b) Since $\exp\sigma$ is a ring automorphism, it is the pull-back of the map whose coordinates are the images of the variables. The Baker–Campbell–Hausdorff series is finite. For $`\sigma\in\mathfrak{n}_j`$ and $`\sigma'\in\mathfrak{n}_k`$, it gives $e^{\sigma}e^{\sigma'}=e^{\sigma+\sigma'+\zeta}$ with $`\zeta\in\mathfrak{n}_{j+k}`$, and it gives the group commutator as $e^{\pm[\sigma,\sigma']+\zeta'}$ with $`\zeta'\in\mathfrak{n}_{j+k+1}`$. On the variables of weight 1, $\sigma$ gives constants, which are linear in $\sigma$ and zero on brackets. For $\ell_j$ they are $(He_j,e_j)$.

(c) The curve $x(t)=e^{t\sigma}o$ satisfies $`\dot{x}_i=\sigma_i(x(t))`$, and the right side reads only the blocks below $i$. Use induction on $i$. If $`\sigma\in\mathfrak{s}_i`$ and $o$ agrees with $o^0$ below $i$, then those blocks stay constant and block $i$ moves by $t\sigma_i(o^0)$. So $e^{\sigma}$ also fixes block $i$ exactly if $`\sigma\in\mathfrak{s}_{i+1}`$.

(d) The $\ell_j$ span $`\mathfrak{n}/\mathfrak{n}_2`$, and they are independent there because $a(\ell_j)=e_j$. The quotient $`\mathfrak{n}_k/\mathfrak{n}_{k+1}`$ is spanned by the brackets of the basis for $k-1$ with the $\ell_j$. By (b) these are, up to sign, the logarithms of the group commutators $`[u_{k-1,i},g_j]`$, so we can choose a basis among those.

We round one layer at a time. Start with $x_1=x$, and suppose that $`x_k=f_{k-1}\cdots f_1\,x\,\gamma_k^{-1}`$ lies in $N_k$, with $\gamma_k\in\mathcal{G}$. Write $`\log x_k\equiv\sum_i\xi_i\log u_{k,i}`$ modulo $`\mathfrak{n}_{k+1}`$. Let $m_i$ be the integer nearest to $\xi_i$, and put $`t_{k,i}=m_i-\xi_i`$ and $`\gamma_{k+1}=(\prod_iu_{k,i}^{m_i})\gamma_k`$. By (b), $`x_{k+1}=f_kx_k(\prod_iu_{k,i}^{m_i})^{-1}`$ lies in $`N_{k+1}`$. Since $`N_{D+1}`$ is trivial, we end with $`fx=\gamma_{D+1}`$, and $`a(f)=(t_{1,j})_j`$.

(e) All the operators act faithfully on the polynomials of weighted degree at most $D$. These form a space of dimension $E\le(L+h+1)^D$, and $\dim\mathfrak{n}\le(L+h)E$. A product of more than $D$ degree-lowering operators vanishes there, so each entry of a product, exponential or logarithm is a polynomial of degree at most $D$ in the entries of the factors. With common denominators, each of the at most $D$ rounds multiplies bit lengths by $D^{O(1)}$ and adds $E^{O(1)}$. ∎

### D.3 Forge or leak

We can now build the forger and the learner. Together they show that, if $D$ is fixed and $\varphi$ is noticeable, the three errors cannot all be negligible.

**Theorem 3 (forge or leak).** In the model of D.1, let $\varphi>2^{-\lambda}$. Take all errors against attackers that run in time $(h+L+D)^{O(D)}\mathrm{poly}(\lambda,\log q)$ and draw $O(\lambda h^2)$ honest samples. Then

```math
1\le\frac{\varepsilon_s}{\varphi-2^{-\lambda}}+2\big(\varepsilon_{\mathrm{mode}}+\lambda\varepsilon_{\mathrm{hid}}+2^{-\lambda}\big).
```

*Proof.* Put $`\mathfrak{s}=\mathfrak{s}_{p+1}`$. By Lemma 10(c) the loops are the maps $e^{\sigma}$ with $\sigma\in\mathfrak{s}$, and such a loop has total noise $\beta\cdot a(\sigma)$. Their counters form a rational subspace $V=a(\mathfrak{s})$, which can be computed from the string and has $HV=0$. Let $`p_{\perp}`$ be the probability in binding mode that $\beta\perp V$. Neither algorithm below uses $s$ or $\beta$.

*The forger, for $\beta\not\perp V$.* Take a rational basis of $\mathfrak{s}$, scaled so that $a$ is integral on it, and let $\sigma$ be a combination with uniform integer coefficients in $[1,2^{\lambda}]$. Its total noise $\kappa=\beta\cdot a(\sigma)$ is an integer, nonzero except with probability $2^{-\lambda}$, and $`|\kappa|\le K=1+q|a(\sigma)|_1`$. Let $\theta'$ be uniform on $[0,q)$, and let $\theta$ be its rounding down to $K^{-1}\mathbb{Z}$, which the forger can sample. It goes around the loop $\theta$ times and rounds: Lemma 10(d) gives $f\in\mathrm{Box}$ with $\gamma=fe^{\theta\sigma}\in\mathcal{G}$.

The forgery is $`o^{*}=\gamma o^0=fo^0`$. The first expression shows that it is integral and satisfies the invariant predicate, and the second that it passes the bounds. As $a(\gamma)$ is integral, its value is

```math
v(o^{*})\equiv\beta\cdot a(\gamma)=\theta\kappa+\beta\cdot a(f).
```

This is within $`|\beta|_1/2+1`$ of $\theta'\kappa$, which is uniform on the circle if $\kappa\ne 0$. So $`(1-p_{\perp})(\varphi-2^{-\lambda})\le\varepsilon_s`$.

*The learner, for $\beta\perp V$.* Given $o$, it looks for a route from $o^0$, one block at a time. Put $x^{(1)}=o$. For $i=1,\ldots,p$, solve $\sigma_i(o^0)=x_i^{(i)}-o_i^0$ for a rational $`\sigma=\sigma^{(i)}\in\mathfrak{s}_i`$, and put $x^{(i+1)}=e^{-\sigma}x^{(i)}$. This succeeds whenever $o\in No^0$. For then $x^{(i)}=e^{\sigma'}o^0$ agrees with $o^0$ below block $i$, so $\sigma'$ is a real solution by Lemma 10(c), and a rational one exists too. If all steps succeed, then $o=go^0$ for some $g\in N$ with $a(g)=\bar{a}=\sum_ia(\sigma^{(i)})$. Two routes differ by a loop, so every route gives the same $\bar{a}$ modulo $V$.

Let the rows of $O$ be a basis of $V^{\perp}\cap\mathbb{Z}^h$. Write $\beta=O^t\beta'$ and put $\xi=O\bar{a}$, so that every route has total noise $\beta'\cdot\xi$. The lattice $V^{\perp}\cap\mathbb{Z}^h$ is primitive, so $\xi$ is integral exactly if $\bar{a}\in\mathbb{Z}^h+V$. The learner predicts $\Delta$ if a step fails or $\xi$ is not integral.

For the message $0$ neither happens, and $|\beta'\cdot\xi|\le B$. For the message $\Delta$ with $\bar{a}\in z+V$ and $z\in\mathbb{Z}^h$, we have $o_1-o_1^0=Hz$. Then $\beta'\cdot\xi=\beta\cdot z\equiv v(o)$, so $|\beta'\cdot\xi|\ge\Delta-B>B$. The remaining samples are therefore separated, with a margin, by $(\beta'\cdot\xi)^2$, which is a linear function of the at most $h^2$ entries of $\xi\xi^t$.

Train the predictor of Lemma 7 on $m=2\lambda(h^2+1)$ samples, and let it answer arbitrarily if no halfspace fits them. The mode test with this one predictor and $n'=\lambda$ gives $`p_{\perp}/2\le\varepsilon_{\mathrm{mode}}+\lambda\varepsilon_{\mathrm{hid}}+2^{-\lambda}`$. Adding the bounds on $`1-p_{\perp}`$ and $`p_{\perp}`$ proves the theorem. ∎

The forger relies on two of the model's assumptions. The first is the box assumption, which we take in addition to completeness. To see how much room it asks for, let $\alpha$ bound $`|(\ell_{j_1}\cdots\ell_{j_m}x)(o^0)|`$ over all coordinates $x$ and all words of $m\ge 1$ logarithms. This is about what one move, or one of its cross terms, adds to a coordinate. For $f\in\mathrm{Box}$, expand the pull-back $`f^{*}`$ in such words. Those longer than $D$ kill every variable. Each term of $`\log u_{k,i}^{*}`$ contains all the moves of the commutator, so a given word receives contributions only from commutators of its own letters, and its coefficient is bounded in terms of $D$ alone. Hence $fo^0$ is within $O_D(h^D)\,\alpha$ of $o^0$ in every coordinate.

At $D=2$ the constant is below 1. The moves contribute at most $h\alpha/2$ through single letters and $h^2\alpha/8$ through pairs. The commutators, of which there are at most $h(h-1)/2$, contribute at most $\alpha$ each. So room for $h^2\alpha$ is enough, which is $2^{26}\alpha$ at $h=2^{13}$. The order $h^2$ can be needed: if all the moves send $(x,z)$ to $(x+1,z+x)$ and $h$ is even, then half a step back of each adds more than $h^2/8$ to $z$ at $x=0$.

The second is that many values lie far from every tolerated one. Return to the example modulo 101. Every integer point of $\mathrm{Box}\cdot 0$ has $|x|\le 9$, and its value $v$ satisfies $10v\equiv x$. These values are spread all around the circle, but a relaxed extractor that guarantees only that $10v$ is small tolerates them all. For such an extractor our object of value 51 is no forgery.

## E. An equation that follows public shifts must be wide

In trapdoor resampling, the verifier checks a linear equation whose matrix depends on a commitment, and a holder carries the solution along when the commitment shifts. How might we prove such a check sound? A familiar argument multiplies the equation by a *dual vector*, chosen so that the matrix for a false commitment becomes small while the right side stays large. Then that commitment has no short solution, and we say that the dual vector *excludes* it.

Think of the commitment key, in binding mode, as an LWE instance with a short *error vector*. Its secret reads a value modulo $q$ from each commitment. A shift adds a little noise to that value, namely the inner product of its randomness with the error vector.

We would like one dual vector to exclude every value that is far from the two messages, but the public shifts stand in the way. Watch one entry of the matrix, after multiplying by the dual vector, while the committed value $v$ runs from $0$ to $q$. The entry is a point on a circle, since the equation is taken modulo some $Q$. A short shift can add 1 to $v$, and it moves the point only a little. So the point walks in small steps and returns to its start, having gone around the circle a whole number of times, $\alpha$. Three things follow.

1. *The walk is steady.* Anyone can add up the public updates along a path of shifts. If the walk ran well ahead of a constant pace or behind it, the difference would show in these sums, and values could be learned from them. So some entry must have $\alpha\ne 0$, or a matrix that is small at a false value would be small at the message $0$ too, and honest commitments would be excluded. But a steady walk with $\alpha\ne 0$ spends little time near zero. Say that $\alpha=2$ and the walk starts at $Q/2$. It is near $Q/2$ at both messages $0$ and $\Delta\approx q/2$, and it passes zero only around $v=q/4$ and $v=3q/4$. Only values near those two can be excluded.
2. *Loops narrow down the key's error.* Repeating one small shift $q$ times brings the commitment back to itself, but the updates along this loop need not cancel. The dual vector turns their sum into exactly $Q\alpha$ times the noise of that shift. This places the short error vector of the commitment key in a public space, whose dimension is at most the number of unknowns in the equation. If that number is small, ordinary lattice reduction finds the error vector, and tells the modes apart.
3. *The number of turns gives away the message.* With a few times more unknowns, an attacker can still afford to guess $\alpha$ for all the entries. If the excluded value lies between the two messages, that is enough to learn the message from honest proofs.

All three steps need the updates that the scheme itself makes public. They say nothing about a commitment key on its own.

### E.1 Model

**Commitments.** Let $q\ge 3$ be prime. The key is an onto matrix $`A\in\mathbb{Z}_q^{n\times m}`$ and a vector $`g\in\mathbb{Z}_q^n`$. A commitment to $\mu$ is $c=Ar+\mu g$, where anyone can sample $r$. A shift replaces $c$ by $c+Ar'$ with $r'\in S$. The set $S\subset\mathbb{Z}^m$ is symmetric, contains the unit vectors $`\mathbf{e}_i`$, and has norms at most $\rho$. Fix integers $B\ge 1$ and $\Delta$ with $`4B<\Delta\le q/2`$.

In hiding mode $`AS=\mathbb{Z}_q^n`$, and an honest $Ar$ is uniform. In binding mode there is one secret $s$, with $s\cdot g=1$, and the key has a short *error vector* $\epsilon=\mathrm{cm}(A^ts)$. The value of a commitment is $v(c)=s\cdot c\equiv\mu+\epsilon\cdot r$. We require $`|\epsilon|_{\infty}\le B`$ and $`|\epsilon|<q/(4\rho)`$, and $|\epsilon\cdot r|\le B$ for honest $r$. We also require *covering*: if $`|\mathrm{cm}\,v(c)|\le B`$, then $c\in AS$. So two commitments whose values are within $B$ are one shift apart.

**Lattice reduction.** The error vector lies in the public lattice $\Lambda=A^t\mathbb{Z}^n+q\mathbb{Z}^m$. Lemma 11 will show that it is the unique shortest vector there, up to sign, with a gap of at least $q/(4\rho|\epsilon|)$. An ordinary reduction algorithm such as BKZ finds such a vector in a sublattice of low enough rank. We take that rank $n_0$ and the time $T_0$ as parameters: in time $T_0$, the algorithm finds $\pm\epsilon$ in every sublattice of $\mathbb{Z}^m$ of rank below $n_0$ that contains $\epsilon$ and whose vectors shorter than $q/(4\rho)$ are integer multiples of $\epsilon$.

**The check.** A *column* for $c$ is a short vector $(y,e)\in\mathbb{Z}^L\times\mathbb{Z}^t$ with

```math
M_yy+M_e(c)\,e\equiv u\pmod Q.
```

In trapdoor resampling this is one column of the trapdoor, whence the name. We call $L$ the *width of the check*. The matrix $M_e(c)$ may be any efficient function of $c$. If the check involves other commitments, they are sampled once and count as part of the string. An honest object for $`\mu\in\{0,\Delta\}`$ is a commitment to $\mu$ with a column.

**Public shifts.** There is an efficiently computable *update* $X(c,r')\in\mathbb{Z}^{L\times t}$ such that in binding mode, for all $c$ and all $r'\in S$,

```math
M_e(c+Ar')-M_e(c)\equiv M_yX(c,r').
```

So a holder who shifts $c$ keeps the equation true by replacing $y$ with $y-X(c,r')e$.

**Dual vectors.** For a row vector $s'$ over $`\mathbb{Z}_Q`$, put $\epsilon'=\mathrm{cm}(s'M_y)$ and $\phi(c)=s'M_e(c)$. Every column for $c$ then has $\epsilon'y+\phi(c)\cdot e\equiv s'u$. Fix $`0<\tau<1/4`$, and call $s'$ *$`\tau`$-short* if $`|\epsilon'X(c,r')|_{\infty}\le\tau Q`$ for all $c$ and all $r'\in S$. A $\tau$-short vector *excludes* $`c^{*}`$, with *margin* $\gamma>12$, if three conditions hold.

- The matrix becomes small: $`|\mathrm{cm}\,\phi(c^{*})|_{\infty}\le\omega Q`$, for a fixed $\omega$.
- The right side stays large: $s'u$ has a representative $\sigma\in[Q/6,5Q/6]$.
- There is room to spare: $`|\epsilon'y|/Q+(\omega+20\tau)|e|_1\le 1/\gamma`$ on all honest columns.

Then $`c^{*}`$ has no column that obeys the last bound. This is the kind of soundness argument that we study. A sound scheme need not have such a vector.

**Sums of updates.** For $r\in\mathbb{Z}^m$, fix a path of steps $`\pm\mathbf{e}_i`$ from $0$ to $r$, and let $P(r)$ be the sum of the updates along it. Then $M_e(Ar)-M_e(0)\equiv M_yP(r)$. For each $c$, fix $r(c)\in[0,q)^m$ with $Ar(c)=c$ and at most $n$ nonzero entries, taking $r(0)=0$. The attacker works with

```math
K_i=P(q\mathbf{e}_i)\qquad\text{and}\qquad R(c)=P(r(c))-\sum_ir(c)_iK_i/q.
```

The first is the sum around a loop, and the second is the sum on the way to $c$ with the steady part removed. Each takes time $q\cdot\mathrm{poly}$. Let $\mathcal{V}\subseteq\mathbb{Q}^{m\times t}$ be the space of matrices with rows $yK_1,\ldots,yK_m$, for row vectors $y\in\mathbb{Q}^L$. It is public, and $\dim\mathcal{V}\le L$.

Two constants will bound the attacker's guesses. Put $a_0=\lfloor\tau\lceil q/B\rceil\rfloor$ and $\bar{A}=\lfloor a_0\beta_e\rfloor$, where $\beta_e\le 1/(240\tau)$ bounds $`|e|_1`$ on honest columns. Then $\bar{A}\le q/B$.

### E.2 The walk and its winding vector

First we show that one short vector of $\Lambda$ is enough to tell the modes apart.

**Lemma 11 (unique vector).** Let $y\in\Lambda$ with $`|y|<q/(4\rho)`$. In binding mode $\epsilon\ne 0$, and $y$ is an integer multiple of $\epsilon$. In hiding mode $y=0$.

*Proof.* Let $y\equiv A^ta$. For $c=Ar'$ with $r'\in S$ we have $a\cdot c\equiv y\cdot r'$, so $`|\mathrm{cm}(a\cdot c)|<q/4`$ on all of $AS$. In hiding mode $AS$ is everything, which forces $a=0$. So $y\in q\mathbb{Z}^m$, and $y=0$.

In binding mode, if $a$ were not a multiple of $s$, some $c$ would have $s\cdot c=0$ and $a\cdot c=(q-1)/2$, and it would lie in $AS$ by covering. So $a=ks$, where we take $k$ centered. The points $jg$ with $0\le j\le B$ lie in $AS$, so $`|\mathrm{cm}(kj)|<q/4`$, and by induction on $j$ we get $`|kj|<q/4`$. Thus $y$ and $k\epsilon$ are congruent and have entries below $q/4$, so they are equal. Finally, $\epsilon\ne 0$ because $A^t$ is injective. ∎

Next we split the walk of $\phi$ into a steady part and a periodic deviation $\psi$. The *winding vector* $\alpha$ counts the turns that each of the $t$ entries makes. What matters is that (a) to (c) are equalities of rational vectors, with no reduction modulo $Q$.

**Lemma 12 (linearization).** In binding mode, let $s'$ be $\tau$-short. There are a vector $\alpha\in\mathbb{Z}^t$ with $`|\alpha|_{\infty}\le a_0`$, a $q$-periodic function $\psi:\mathbb{Z}\to\mathbb{Q}^t$ with $\psi(0)=0$, and remainders with $`|\mathrm{err}(c)|_{\infty}\le\tau Q`$ and $\mathrm{err}(vg)=0$, such that the following hold for $c=Ar$.

- (a) $\epsilon'P(r)=(Q/q)(\epsilon\cdot r)\alpha+\psi(v(c))+\mathrm{err}(c)$.
- (b) $\epsilon'K_i=Q\epsilon_i\alpha$, and so $\epsilon\alpha^t\in\mathcal{V}$.
- (c) $\epsilon'R(c)=\psi(v(c))+\mathrm{err}(c)$.
- (d) The walk $f(v)=(Q/q)v\alpha+\psi(v)$ satisfies $\phi(vg)\equiv\phi(0)+f(v)$. For $|\nu|\le B$ we have $`|f(v+\nu)-f(v)|_{\infty}\le\tau Q`$ and $`|\psi(v+\nu)-\psi(v)|_{\infty}\le 3\tau Q`$.

*Proof.* Commitments $c$ and $c'$ whose values are within $B$ are one shift apart, so $`|\mathrm{cm}(\phi(c')-\phi(c))|_{\infty}\le\tau Q`$. Unroll the walk by putting $f(0)=0$ and $f(v+1)-f(v)=\mathrm{cm}(\phi((v+1)g)-\phi(vg))$. By induction on $0\le\nu\le B$, the difference $f(v+\nu)-f(v)$ has size at most $2\tau Q$. It is congruent to a vector of size at most $\tau Q$, and as $`3\tau<1`$ the two are equal.

The steps are $q$-periodic and $f(q)\equiv 0$. So $f(v+q)-f(v)=Q\alpha$ for an integer vector $\alpha$, with $`|\alpha|_{\infty}\le\tau\lceil q/B\rceil`$. Put $\psi(v)=f(v)-(Q/q)v\alpha$ and $\mathrm{err}(c)=\mathrm{cm}(\phi(c)-\phi(v(c)g))$. Then (d) follows from $(B/q)\lceil q/B\rceil\le 2$.

The function $F(r)=f(\epsilon\cdot r)+\mathrm{err}(Ar)$ is congruent to $\phi(Ar)-\phi(0)$. A unit step changes it by at most $3\tau Q$, and the change is congruent to $\epsilon'X$, which has size at most $\tau Q$. As $`4\tau<1`$, the two are equal. Summing along the path gives (a). Taking $`r=q\mathbf{e}_i`$ gives (b), and subtracting gives (c). ∎

Call a value $v$ *flat* if $`|\psi(v)|_{\infty}\le 8\tau Q`$, so that the walk is on pace there. A value that is not flat can be learned. On honest commitments to $v$, parts (c) and (d) put $\epsilon'R(c)$ within $4\tau Q$ of $\psi(v)$. So if $|\psi_j(v)|>8\tau Q$, a halfspace of $\mathbb{Q}^L$ separates commitments to $0$ from commitments to $v$, with a margin, by column $j$ of $R(c)$.

If the values are flat, we turn from the commitments to the proofs. Carry an honest column $(y,e)$ back to the commitment $0$, and count how often its equation wraps around modulo $Q$ after multiplying by the dual vector. Modulo $\alpha\cdot e$, this count reveals the message.

**Lemma 13 (the winding vector separates the messages).** Let $s'$ exclude $`c^{*}`$, and let the integer $v_0$ be flat, with $`|\mathrm{cm}(v_0-v(c^{*}))|\le B`$. Then $\phi(0)$ has an integer representative $f_0=-(Q/q)v_0\alpha+E'$ with $`|E'|_{\infty}\le(\omega+9\tau)Q`$. For an honest object for $\mu$, put

```math
Y=y+P(r(c))e,\qquad z=(Y,e),\qquad a=\alpha\cdot e,\qquad\chi(z)=(\epsilon'Y+f_0\cdot e-\sigma)/Q.
```

- (a) If $\mu=0$, then $a\ne 0$. Hence $\alpha\ne 0$ and $\omega+20\tau\le 1/\gamma$.
- (b) Let $\Delta$ be flat and $0\le v_0\le\Delta$. Then $a\ne 0$ for both messages, and $`\chi(z)\equiv k_{\mu}(a)\pmod a`$ for an integer $`k_{\mu}(a)`$ that depends only on $\mu$ and $a$. If the same $a$ occurs for both messages, then $`k_0(a)\not\equiv k_{\Delta}(a)\pmod a`$.
- (c) In case (b) there is a predictor, computed from $\alpha$, the string and $m'$ samples for the message $0$, that never errs on $\Delta$. It errs on $0$ with probability at most $2\bar{A}(1+(L+t)\log(\bar{A}Q))/(m'+1)$.

*Proof.* We have $`|\mathrm{cm}\,\phi(v_0g)|_{\infty}\le(\omega+\tau)Q`$, so take $`f_0=\mathrm{cm}\,\phi(v_0g)-f(v_0)`$. Since $M_yY+M_e(0)e\equiv u$, the count $\chi(z)$ is an integer. Write $\epsilon\cdot r(c)=\mu+\nu+qj$ with $|\nu|\le B$. If $\mu$ is flat, parts (a) and (d) of Lemma 12 give $\epsilon'P(r(c))=Qj\alpha+(Q/q)\mu\alpha+E$ with $`|E|_{\infty}\le 10\tau Q`$. So the integer $k=\chi(z)-aj$ satisfies

```math
\Big|k-\frac{a(\mu-v_0)}{q}+\frac{\sigma}{Q}\Big|\le\frac{|\epsilon'y|}{Q}+(\omega+19\tau)|e|_1\le\frac{1}{\gamma}<\frac{1}{12}.
```

This determines $`k=k_{\mu}(a)`$. It also rules out $a=0$, because $\sigma/Q$ is at least $1/6$ from the integers. The value $0$ is flat, and $a\ne 0$ implies $`|e|_1\ge 1`$, which gives (a).

(b) Let $a$ occur for both messages. For $a>0$, the display gives $`k_0<0`$, $`k_{\Delta}>-1`$ and $`k_{\Delta}-k_0<a/2+1/6`$. So $`1\le k_{\Delta}-k_0<a`$. For $`a<0`$ the same holds with the messages exchanged and $|a|$ in place of $a$.

(c) Sort the samples into classes by $a$, where $`0<|a|\le\bar{A}`$. For each class, let $U$ be its first sample $z$ plus the group generated by $aQ\mathbb{Z}^{L+t}$ and the differences of its samples. Predict $0$ exactly if $z$ lies in the set $U$ of its class. The linear part of $\chi$ is a multiple of $a$ on all the generators. So $\chi\equiv k_0(a)$ on $U$, and no sample for $\Delta$ lies in it. Each class gets its first sample once, and after that its group can grow at most $(L+t)\log(|a|Q)$ times, since its index at least halves each time. Apply Lemma 8. ∎

The public space $\mathcal{V}$ contains $\epsilon\alpha^t$ for every winding vector $\alpha$. Looking at one column of its matrices gives a subspace of $\mathbb{Q}^m$. Either that subspace is thin enough for lattice reduction, or it is so fat that setting the column to zero removes much of $\mathcal{V}$.

**Lemma 14 (thin or fat).** Let $`b=\dim\{x\in\mathbb{Q}^t:\epsilon x^t\in\mathcal{V}\}`$. From $\mathcal{V}$ alone one can compute $t$ subspaces of $\mathbb{Q}^m$, each of dimension below $n_0$, such that one of them contains $\epsilon$ if $`L<bn_0`$.

*Proof.* Start with $\mathcal{V}'=\mathcal{V}$. While some $`\mathcal{V}'\mathbf{e}_j`$ has dimension at least $n_0$, pass to $`\{Z\in\mathcal{V}':Z\mathbf{e}_j=0\}`$. Each step lowers $\dim\mathcal{V}'$ by at least $n_0$, so there are at most $b-1$ steps. Each lowers the dimension of the set of $x$ by at most 1, so some $x\ne 0$ survives. If $x_j\ne 0$, the final $`\mathcal{V}'\mathbf{e}_j`$ contains $\epsilon$. ∎

### E.3 The bound on the width

In a scheme that withstands the attacks below, one dual vector excludes at most about a share $2/\gamma$ of the values. Several dual vectors cost $n_0$ in width for each linearly independent winding vector. And even one, if it excludes a value between the messages, needs a check so wide that its winding vector cannot be guessed.

**Theorem 4 (width of the check).** In the model of E.1, let $p$ denote a probability over the string in binding mode. Put $N=t(2a_0+1)^{L/n_0+1}$ and $n'=\lambda+\lceil\log(N+tq)\rceil$. The following hold with a factor $c_1$ that is polynomial in $\lambda,n',L,t,m,\log qQ$ and the costs of $X$ and the prover.

(a) *One dual vector.* One $\tau$-short vector excludes commitments at no more than $2(\omega+9\tau)q+1\le 2q/\gamma+1$ flat values. If with probability $p$ some value in a public set $I$ is not flat for some $\tau$-short vector, then $`p/2\le\varepsilon_{\mathrm{mode}}+2^{-\lambda}`$ at time $c_1q|I|$.

(b) *Independent winding vectors.* If with probability $p$ the winding vectors of the $\tau$-short vectors span more than $L/n_0$ dimensions, then $`p\le\varepsilon_{\mathrm{mode}}`$ at time $c_1(T_0+q)$. If $`L<n_0`$, and with probability $p$ some vector excludes some $`c^{*}`$, then $`p/2\le\varepsilon_{\mathrm{mode}}+2^{-\lambda}`$ at time $c_1(T_0+q^2/B)$.

(c) *A value between the messages.* If with probability $p$ some vector excludes a $`c^{*}`$ with $`0\le v(c^{*})\le\Delta`$, then

```math
p/2\le\varepsilon_{\mathrm{mode}}+n'\varepsilon_{\mathrm{hid}}+2^{-\lambda}\qquad\text{at time}\qquad c_1(2a_0+1)^{L/n_0+2}(T_0+\bar{A})+c_1q^2/B.
```

So suppose that the errors are too small for this inequality even at time $2^{\lambda}$, where $2^{\lambda}\ge 2c_1\max(T_0,q^2/B)$. Then, with $\lambda'=\lambda-1-\log(c_1(T_0+\bar{A}))$,

```math
L\ge n_0\max\Big(1,\ \frac{\lambda'}{\log(2a_0+1)}-2\Big).
```

*Proof.* Each distinguisher runs several tests, and outputs 1 if any of them passes. Two kinds recur.

- A *vector test* takes a subspace of dimension below $n_0$, and runs lattice reduction for time $T_0$ on its intersection with $\Lambda$. It passes if it finds a nonzero vector of $\Lambda$ shorter than $q/(4\rho)$. By Lemma 11, it passes in binding mode if the subspace contains $\epsilon$, and never in hiding mode.
- A *flatness test* at $v$ runs the mode test on bare commitments to $0$ and $v$, once for each $j$. Its predictor is that of Lemma 7 on column $j$ of $R(c)$, trained on $2n'(L+1)$ samples. It passes with probability at least $1/2$ if $v$ is not flat. In hiding mode commitments are uniform, so each of the $t$ runs passes with probability at most $2^{-n'}$.

(a) If a flat value is excluded, Lemma 13(a) gives a $j$ with $`0<|\alpha_j|<q`$. For each flat excluded value $v$, Lemma 13 with $v_0=v$ puts $\alpha_jv/q$ within $\omega+9\tau$ of $-\phi_j(0)/Q$, modulo 1. The count follows because $v\mapsto\alpha_jv$ permutes $`\mathbb{Z}_q`$. For the second claim, run the flatness tests on $I$.

(b) By Lemma 12(b), every winding vector is one of the vectors $x$ of Lemma 14. Run vector tests on that lemma's $t$ subspaces. For the second claim, add flatness tests at the multiples of $B$ in $[0,q)$. If all these values are flat, Lemma 13(a) gives $\alpha\ne 0$, so $b\ge 1$.

(c) Run flatness tests at $\Delta$ and at the multiples of $B$ in $[0,\Delta]$. If all these values are flat, Lemma 13(b) applies with one of them as $v_0$, and it remains to find $\alpha$. Trying every vector would cost $(2a_0+1)^t$, so we use $\mathcal{V}$ to prune the search.

Guess the index of a nonzero entry, say 1, and its value $\alpha_1$. Start with $\mathcal{V}'=\mathcal{V}$, and take each $j\ne 1$ in turn. For $|a|\le a_0$, the vector $`x_a=\alpha_1\mathbf{e}_j-a\mathbf{e}_1`$ is orthogonal to $\alpha$ exactly if $a=\alpha_j$. There are two cases.

- Some $\mathcal{V}'x_a$ has dimension below $n_0$. Run a vector test on it, and take $a$ as the guess for $\alpha_j$, without branching.
- Otherwise, branch over all guesses $a$, and pass to $`\{Z\in\mathcal{V}':Zx_a=0\}`$. This lowers the dimension by at least $n_0$.

A path branches at most $L/n_0$ times, so the tree has at most $N$ leaves. While the guesses are right, $\epsilon\alpha^t$ stays in $\mathcal{V}'$, and $\mathcal{V}'x_a$ contains $\alpha_1(\alpha_j-a)\epsilon$. So a first wrong guess made without branching makes a vector test pass. If there is none, some leaf holds the true $\alpha$.

Each leaf gives a predictor by Lemma 13(c). They all train on one pool of $4n'\bar{A}(1+(L+t)\log(\bar{A}Q))$ samples, which costs $c_1q^2/B$ once. The mode test with these $N$ predictors proves the inequality. The bound on $L$ follows by comparing the times, with (b) giving $L\ge n_0$. ∎

## F. Ideal proofs must nest

Suppose that we had proofs that could be rerandomized a few times. Could some clever use of them give many hops, without recursion? To ask this cleanly, we make the proofs ideal. An oracle issues a random string, a *label*, to anyone who shows it a witness, and tells anyone whether a label is valid. It will also rerandomize or otherwise alter a label, but at most $H$ times in succession. The statement to be proved concerns a random function $f$: one of two given values has a preimage.

Take $H=2$. The prover gets a label, and two hops rerandomize it. The third hop cannot, so it asks for a new label, for the statement "I know a valid label". That nests one proof inside another, and buys two more rerandomizations. After $k$ hops the proofs are nested $\lceil(k+1)/3\rceil$ deep. Theorem 5 says that no sound, witness-indistinguishable and unlinkable scheme in this model does better.

The proof follows the dependence on the witness, which we call *taint*. Evaluating $f$ on the witness is tainted, and so is every label issued on the strength of something tainted. The final check must touch something tainted, or a forger could run the whole chain with a made-up witness and fake the tainted calls. But a hop cannot use a tainted label from further back than the previous hop, or the holder who made that label would recognize it. So the taint is handed on through a new label at every hop. At most $H$ of these steps in a row can be alterations, and the others must nest.

The model comes from [Brakerski, Katz, Segev and Yerukhimovich](https://doi.org/10.1007/978-3-642-19571-6_34) (TCC 2011), who add a proof oracle to black-box separations; [Yamashita, Tibouchi and Abe](https://eprint.iacr.org/2019/859) simplify their framework. We borrow steps from two impossibility results, those of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) for incrementally verifiable computation and of [Backes, Meiser and Schröder](https://eprint.iacr.org/2013/408) for delegatable functional signatures. The scheme that meets the bound follows the tiered proofs of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506). In related work, [Chakraborty et al.](https://eprint.iacr.org/2025/311) build malleable SNARKs by unbounded recursion, [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study how soundness depends on depth, and [Bauer, Fuchsbauer and Qian](https://eprint.iacr.org/2020/1400) build e-cash that passes anonymously from hand to hand. Chaum and Pedersen (EUROCRYPT 1992) show that such coins grow linearly in the number of transfers, a result that [Fuchsbauer, Pointcheval and Vergnaud](https://eprint.iacr.org/2009/146) recall and avoid by changing the model. Part (c) of Theorem 5 has the same rate in the number of hops, in a different model.

### F.1 Model

**Tables.** Let $\lambda\ge 3$. There are four kinds of table, all fixed once sampled.

- $`f:\{0,1\}^{\lambda}\to\{0,1\}^{3\lambda}`$ is a random injection.
- $\Gamma$ is any stateless oracle that is independent of the other tables. It could be a random oracle, or an obfuscator for circuits without the gates defined below.
- $\rho$ is a random function to $\lambda$ bits.
- For each *name* $C$, which stands for a kind of proof, $L_C$ is a random injection from $`\{0,\ldots,H\}\times\Omega_C\times\{0,1\}^{\lambda}`$ to $n_C$-bit strings, whose image has density at most $2^{-\lambda}$.

The values of $L_C$ are the labels. Each encodes a *level*, which counts its alterations, and a hidden *payload* in $\Omega_C$. A *lookup* $(C,\pi)$ inverts $L_C$ at $\pi$. The name also fixes a *key name* $\kappa_C$, which says whose key opens the payloads.

**Procedures.** Labels are made according to *rules*, from any fixed set that is decidable without oracles. A rule $R$ lists $m\ge 0$ input names $C_1,\ldots,C_m$ and an output name $C'$, all with one key name. It also has an oracle-free payload function $\zeta$, and a *side program* $S$ with a time bound in unary. Parties reach the labels through three procedures.

- $\mathsf{make}(p)$ takes a *point* $p=(R,\pi_1,\ldots,\pi_m,u,r)$. It evaluates $S(u)$, and then looks up each $(C_i,\pi_i)$ to get a level $\ell_i$ and a payload $\omega_i$. The new level $\ell'$ is $0$ if $m=0$, and $1+\max\ell_i$ otherwise. If $S(u)=1$, all lookups succeed and $\ell'\le H$, it *issues* $`L_{C'}(\ell',\zeta(\omega_1,\ldots,\omega_m,u),\rho(p))`$. Otherwise it returns $\perp$.
- $\mathsf{ver}(C,\pi)$ looks up the label, and returns its level or $\perp$.
- $\mathsf{ext}(u,C,\pi)$ looks up the label, and returns its payload if a fixed predicate $K^{\Gamma}(\kappa_C,u)$ accepts $u$ as the key.

Proving is a rule with $m=0$, whose side program checks a witness $u$. Simulating with a key is the same, with a side program that checks the key through $\Gamma$. Rules with $m\ge 1$ rerandomize, alter or merge proofs.

A side program may call $f$, $\Gamma$ and the three procedures. These calls are its *gates*, and they are how one proof speaks about another. Writing a gate's input counts as time, so nested calls are strictly shorter. Gates are evaluated on the caller's input $u$, and never on a payload.

**The chain.** Setup runs first, with secret randomness, and makes the string. Stage $-1$ draws $w_0$ and $w_1$, and sets the statement $x=(f(w_0),f(w_1))$. A witness is a preimage of either value. Stage 0 is the prover on $w_0$, stage $i$ is hop $i$ on the object $`o_{i-1}`$, and stage $k+1$ is the check of $o_k$.

The *calls* of a stage include nested ones, which whoever runs it can see by evaluating the side programs. Let $q\ge 8$ bound, for all oracle answers, the total number of $f$-calls, make calls and lookups in Setup and two chains with their checks. Put $\nu_1=q^22^{-\lambda}$.

**Errors.** These are taken against attackers that make $O(q^2)$ calls, in experiments with at most $q$ distinct calls. We do not assume an extractor.

- $\gamma$ is the probability that an honest chain is rejected.
- $\varepsilon_s$ bounds the probability that an attacker, given the string and a uniform $`x^{*}\in\{0,1\}^{6\lambda}`$, outputs a valid object for $`x^{*}`$.
- $\varepsilon_U$ bounds the advantage in each of the games $i=0,\ldots,k$. Two independent chains are run, chain 0 from $w_0$ and chain 1 from $w_1$. The attacker knows both witnesses and the randomness of the stages below $i$ in both chains. It gets the output of stage $i$ of chain $b$, and must guess $b$. Game 0 is witness indistinguishability.

**Taint.** Within an execution, we mark some calls as tainted and give each a *depth*, which counts nested proofs.

- A call $f(w_0)$ is tainted, with depth 0.
- A lookup is tainted if its label was issued earlier, under that name, by a tainted make call. It has that call's depth, and so does a $\mathsf{ver}$ or $\mathsf{ext}$ call that makes the lookup.
- A make call is tainted if one of its gate calls or input lookups is. Its depth is the maximum of the depths of its tainted input lookups, and of one plus the depths of its tainted gate calls.

A point is *born* in the stage of its first call, and $f(w_0)$ counts as a point born in stage $-1$. A lookup is *on* the point that issued its label.

We will reason as if the oracle made up its answers as it went along.

**Lemma 15 (ideal semantics).** Answer each new $f$-call and each new issuing point by a fresh uniform string, store the level and payload, and let lookups succeed only on issued labels. A process with at most $q$ distinct $f$-calls, make calls and lookups can be coupled with this ideal counterpart so that, except with probability $\nu_1$, the two runs are equal and *clean*: no fresh label equals a string that was issued or looked up earlier under its name. In a clean run every label has one issuing point, and all calls at one point have the same answers, taint and depth.

*Proof.* Sample the tables lazily. The values of $\rho$ collide with probability at most $q^22^{-\lambda-1}$. A new value of $f$ or $L_C$ is uniform outside at most $q$ of at least $2^{2\lambda}$ strings, so replacing all of them by fresh strings costs $q^22^{-2\lambda}$. Each lookup of an unissued string succeeds with probability at most $2\cdot 2^{-\lambda}$. The total is at most $(\frac{1}{2}+\frac{1}{8}+\frac{1}{4})\nu_1$. In a clean run a failed lookup never succeeds later, so the last claim follows by induction on the time at which calls complete. ∎

### F.2 Nesting

An earlier holder has a simple way to link objects. It runs the rest of the chain on the object in question, and watches for anything tainted that it has seen before. Unlinkability says that this must rarely work.

**Lemma 16 (old taint is not touched).** In game $i$, let the attacker run the stages below $i$ of chain 0, and optionally continue them with randomness of its own. Let $\mathcal{P}$ hold $f(w_0)$ and the tainted points and labels of this execution. The attacker then runs the stages above $i$ on the object that it was given, and outputs 1 if they call a point of $\mathcal{P}$, or issue or look up a label of $\mathcal{P}$. For $b=0$, it outputs 1 with probability at most $\nu=\varepsilon_U+2\nu_1$.

*Proof.* It suffices to bound the probability by $2\nu_1$ for $b=1$. The tables are fixed functions, so we may choose the order of execution. In the ideal semantics, first run Setup, stage $-1$ and all of chain 1, and then the attacker's run of chain 0. The first part sees $w_0$ only through a fresh string. So the probability that it calls $f(w_0)$ outside stage $-1$, or that $w_0=w_1$, is at most $(q+1)2^{-\lambda}\le\nu_1$. Otherwise no call of Setup or chain 1 is tainted. In a clean run, a make point that is tainted in the second part was then not called in the first. Its label is fresh, so it was neither issued nor looked up there. ∎

**Theorem 5 (nesting).** In the model of F.1, put $\delta=\gamma+\varepsilon_s+(k+1)\varepsilon_U+(2k+5)\nu_1$.

(a) *Depth.* Except with probability $\delta$, an honest chain has tainted points $p_0,\ldots,p_k$, with $p_i$ born in stage $i$ and its label looked up in stage $i+1$, and the check makes a tainted call of depth at least $\lceil(k+1)/(H+1)\rceil$. If game 0 is not assumed, the depth is still at least $\lceil k/(H+1)\rceil$.

(b) *Tiers.* Let each name carry a tier from $1,\ldots,d$. Let each rule use names of one tier, and let its gates reach only $f$, $\Gamma$ and lower tiers. If $`\delta<1`$, then $k+1\le d(H+1)$. Equality is attained with $\delta=O(k\nu_1)$.

(c) *Size.* Let every rule be of one of three kinds:

- a proof that carries its witness, with $m=0$ and payload $(R,u)$;
- a plain rerandomization, with $m=1$, $C'=C_1$, no gates and the payload kept;
- a rule such as simulation, with $m=0$, gates to $\Gamma$ only, and a payload that is not a pair $(R,u)$.

Put $m_0=\lfloor(k+1)/(H+2)\rfloor$, or $m_0=k+1$ if $H=0$. If $`\delta<1`$ then, with $\nu$ as in Lemma 16, the number of bits in the last object is

```math
|o_k|\ge m_0\big((1-\delta)\log(1/\nu)-\log(q+1)-1\big).
```

*Proof.* (a) Let $\mathcal{E}$ be the event that the honest run is coupled and clean, $w_0\ne w_1$, Setup does not call $f(w_0)$, and only stage $-1$ calls $f(w_1)$. It fails with probability at most $\nu_1+(2q+1)2^{-\lambda}\le 2\nu_1$.

*The check makes a tainted call.* Given $`x^{*}=(y_0,y_1)`$, a forger draws $w_0$ and runs stages $0,\ldots,k$, pretending that $f(w_0)=y_0$. It evaluates side programs itself, and handles their calls in the same way. It forwards an untainted make call to the real oracle, whose gates then only repeat calls already forwarded. A tainted issuing point instead gets a fresh label in a private table, with its level and a record of its inputs.

Lookups go to the private table, and then to the real $\mathsf{ver}$. If $\mathsf{ext}$ is called on a private label with an accepted key, the forger computes the payload from its records. For real input labels it calls the real $\mathsf{ext}$ with the same key. They share the key name, and were looked up before.

Couple the ideal forms of the honest and forged runs, with $`x^{*}=x`$ and the same randomness, $\Gamma$ and fresh strings. On $\mathcal{E}$, Setup calls no tainted point. So by induction on calls all answers agree, and the honest table is the disjoint union of the real table, which holds the untainted points, and the private one. A check that makes no tainted call, nested or not, touches only the real table and runs identically. Hence $\Pr[\mathcal{E},\text{ accept, no tainted call}]\le\varepsilon_s+\nu_1$.

*Taint skips no stage.* For $0\le i\le k$, let $B_i$ be the event that a stage above $i$ makes a tainted call at or on a point born before stage $i$. On $\mathcal{E}$, this makes the attacker of Lemma 16 output 1, so $\Pr[\mathcal{E},B_i]\le\nu$.

*Following the taint back.* Except with probability $\delta$, then, $\mathcal{E}$ holds, the check makes a tainted call, and no $B_i$ occurs. So a tainted call of stage $j\ge 1$ is not $f(w_0)$, and is at or on a point born in stage $j$ or $j-1$. No tainted make point is born before stage 0.

Trace a path from the check's call. From a make call, move to a tainted input lookup or a tainted gate call, and call the latter a *gate step*. From a lookup, move to the first call of its point. That call ended before the lookup, as calls at one point do not nest. Completion times fall along the path, so it ends, and it can end only at $f(w_0)$ in stage 0. The stage changes only at a lookup, and by one, which defines $p_k,\ldots,p_0$.

The part of the path in stage $i\le k$ starts at $p_i$. If it has no gate step, then $`p_{i-1}`$ has a lower level than $p_i$. So at most $H$ consecutive parts lack a gate step, and the last of the $k+1$ parts has one. Depth never rises along the path, and falls at each gate step, which gives the bound. Without game 0, the path ends in stage 1 or 0 and has at least $k$ parts.

(b) By induction on the tier and then on time, a tainted call in tier $t$ has depth at most $t$, so (a) gives the bound. For equality, take the scheme that opened this section, with names $(t,x)$, empty payloads and $\lambda$-bit $r$. Tier 1 proves that $f(u)\in x$, and tier $t+1$ proves that $\mathsf{ver}((t,x),u)$ succeeds. A hop rerandomizes a label below level $H$ and otherwise proves one tier up, and the check is $\mathsf{ver}$. In the ideal semantics, unless its $r$ is guessed, each stage outputs a fresh string whose tier and level depend only on the stage. And a label for $`x^{*}`$ is issued only after a call with $`f(u)\in x^{*}`$.

(c) We unpack the last object, witness within witness, and find in it a label from each of $m_0$ blocks of stages. Each of these labels tells us about $\log(1/\nu)$ bits about its block's randomness, and costs only $\log(q+1)$ bits to point to.

Let $Z$ consist of the tables, $w_0$, $w_1$ and the randomness of Setup. From $(Z,o_k)$ form a list, as follows. Run the check, and for each successful lookup with a payload $(R,u)$, evaluate the side program of $R$ on $u$, recursively. List the distinct labels looked up, nested calls included, stopping at $q$. On $\mathcal{E}$, each listed label with such a payload descends by rerandomizations from a point that evaluated the same program in the honest run. So by induction all of them were looked up in that run, and the list is not cut short.

The first lookup on the path of (a) is listed. After a listed lookup, the path goes through at most $H$ rerandomizations to a proof and takes a gate step, and the next lookup is listed too. Let $b_1\ge b_2\ge\ldots$ be the birth stages of the points of these lookups. Then $b_1\ge k$ and $`b_{i+1}\ge b_i-H-1`$, and the last is at most $H$. So for a block of stages $j,\ldots,j+H+1\le k$, the last $b_i$ above $j$ lies inside the block.

Take $m_0$ disjoint blocks. Let $`a_j\in\{1,\ldots,q\}`$ be the position of that label in the list, or $\perp$ if the event of (a) fails. For $H=0$ every lookup on the path is listed, so we take blocks of one stage and the label of $p_j$. In both cases a stage above $j$ issues or looks up the chosen label. Put $`U=(o_k,(a_j)_j)`$.

Let $R_j$ be the randomness of the block, and $`R_{<j}`$ that of the earlier stages. Say that $r'$ *passes* if $a_j\ne\perp$ and a tainted call issues the chosen label when the stages below $j$ are followed by the block, run on $r'$. This depends only on $Z$, $`R_{<j}`$, $U$ and $r'$. The actual $R_j$ passes except with probability $\delta$, while an independent copy passes with probability at most $\nu$, by Lemma 16 for game $j$. As $R_j$ is independent of $`(Z,R_{<j})`$, the data processing inequality bounds the mutual information:

```math
I(U;R_j\mid Z,R_{<j})\ge(1-\delta)\log(1/\nu)-1.
```

By the chain rule, the sum over the blocks is at most the entropy of $U$, which is at most $|o_k|+m_0\log(q+1)$. ∎

Nesting need not cost size if labels forget their witnesses. Take $H=0$, one name $x$, labels of $3\lambda$ bits with empty payloads, and the side program "$`f(u)\in x`$ or $\mathsf{ver}(x,u)$ succeeds". This gives any number of hops at constant size and depth $k+1$, although no proof is shorter than its witness. So escaping (c) does not take succinctness. Each of these labels forgets its witness, and is merely no longer than the label that it proves.

Two other restrictions matter as well. In (b), a rule that turned a tier-2 label back into a tier-1 label would give any number of hops at $d=2$ and $H=1$. And if a procedure could release a function of a hidden payload after a gate call to $f$, there would be proofs fixed by the statement, which need no nesting at all.

The nesting that the theorem finds is one lookup of one label per hop. It does not show that a hop proves the whole check of its input.

## G. Examples, numbers and ways around

### G.1 Which schemes the models cover

This section is a sketch: it says where we expect schemes to fall, without proving that they meet each model's conditions.

Trapdoor resampling lies outside Theorem 1 but inside Proposition 2 (Section B.5). Its moves are too long for Theorem 3. Theorem 4 covers it if its soundness is argued from a short dual vector, as in E.1. Its relation uses no oracle, so Theorem 5 misses it. Other schemes fall as follows.

- **Theorem 1** covers a variant of trapdoor resampling that has open levels, checks the norms of columns, and applies rejection sampling to the whole object, in the style of [Lyubashevsky and Wichs](https://eprint.iacr.org/2014/1027). Rejection gives $W=O(1)$. For $F=0$ the headers must fix the hop's matrix up to a scalar, so the variant publishes the $Z$ of its output $P+TZ$ as part of the new header. It must also carry the trapdoor along a shift without multiplying it by anything secret, as the update of E.1 does if we count the part $e$ of each column as header.
- **Proposition 2** misses samplers that multiply by ring elements, as in [Devevey, Passelègue and Stehlé](https://eprint.iacr.org/2023/1477), that recenter plane by plane, as in [Gentry, Peikert and Vaikuntanathan](https://eprint.iacr.org/2007/432), or that choose signs step by step, as in [Gärtner](https://eprint.iacr.org/2024/2052).
- **Theorem 3** covers proofs over lattice commitments whose later blocks hold cross terms of the earlier ones, if the box assumption holds.
- **Theorem 4** misses soundness that comes from the hardness of inhomogeneous SIS, and commitments with chained secrets or a matrix of secrets.
- **Theorem 5** covers nested proofs about an oracle. It misses every oracle-free relation, so even our recursive lattice schemes, [self-incriminating recursion](../recursion/self-incriminating-recursion.md) and [ranked records](../systems/ranked-records-ledger.md), have depth 0 in its sense.

### G.2 Numbers

[One script](../../code/zero-knowledge/lattice-rerandomisation-growth) computes the figures of this section.

**How many affine hops fit in 1 MB?** We use the non-contracting case of Theorem 1(a), and let each hop have the least growth that it allows, $g^2=(M-14w)/\Phi$. Take $C=2$, $d=1/8$, one column of $M$ coordinates, and a smoothing bound $\eta_h$ that is the same at every level. At $F=0$ and $W=1$ we have $w=3.47$ and $\Phi=161$. After $k$ hops the slack is at least $g^k$, so by the proof of Theorem 1(c) the object has about $Mk\log g$ bits or more.

That proof also used LLL to show that the dimension must keep up with the slack. For a concrete estimate we assume the corresponding condition for BKZ: $g^k\le\delta_0^M$, with $M\ge 638$. Here 638 is the SIS block size of ML-DSA-65 ([conventions](../../conventions.md#lattices)), and $\delta_0\approx 1.00286$ is its root Hermite factor.

A small $M$ thus runs out of slack, and a large one runs out of bits. With $8\cdot 10^6$ bits, the two limits meet at $M=\sqrt{8\cdot 10^6/\log\delta_0}$, about 44,000, where they allow $k\log g$ to reach about 181. This is the best fixed dimension for the three cases below, and $g$ is then between 9 and 17.

The theorem asks only for $\varepsilon\le 2^{-9}/W$, and its bound does not improve as $\varepsilon$ falls. So the counts below can be far from what a small error allows. The hop $T+y$ with independent Gaussian $y$ has $\varepsilon\approx\sqrt{M/2\pi}/g$, so at this $M$ it adds $\log(1/\varepsilon)+6.4$ bits per coordinate. The same two limits allow it 11 hops at $\varepsilon=2^{-9}$, 3 at $2^{-40}$ and 1 at $2^{-128}$. Rejection sampling pays less for a small error: at $\varepsilon=2^{-128}$ and $W\approx e$ it needs $g\approx 13.3\sqrt{M}$, which allows 15 hops.

A scheme can do better by starting small. The bound on growth depends only on the input's dimension, and $zI$ padded with zero rows is still non-contracting, with $F=0$. As the bound increases with the dimension, the best choice at each level is the least dimension that the slack allows.

| Matrices | $F$ | $W$ | Most hops, fixed dimension | Most hops, growing dimension |
|-|-:|-:|-:|-:|
| Scalar | 0 | 1 | 44 | 59 |
| Scalar, by Proposition 2 | 0 | $\sqrt{2}$ | 45 | 60 |
| Non-contracting | 20 | 1 | 56 | 114 |

As $F$ or $W$ grows, the estimates for a fixed dimension change slowly at first, and then give way. Scalars with $W=2^{10}$ allow 53 hops. But from $F=22$, with $W=1$, the least dimension $M=638$ is the better choice, and it allows about 63 hops, or about 143 at $F=23$. The bound is vacuous once $14w+\Phi$ exceeds 638, which happens from $F=24$ or $W=2^{13}$.

All of this depends on the block size, and 638 stands for about $2^{186}$ classical operations. At 423, that of ML-DSA-44, scalars allow 53 and 72 hops, and the bound is vacuous from $F=12$, so the last row of the table is lost. At 909, that of ML-DSA-87, the first row becomes 38 and 49, the last 48 and 75, and the bound is vacuous from $F=39$.

**The time of Theorem 3** grows quickly with the number of blocks. With $h=2^{14}$ quadratic moves and $p=4$ blocks we have $D=15$, and the time, read as $h^D$, is already $2^{210}$.

**The width in Theorem 4.** We compute the factor $\lambda'/\log(2a_0+1)-2$ to be 2.9, 0.56 and 3.1 at $(\lambda',\log a_0)=(64,12)$, $(64,24)$ and $(128,24)$. In the second case only $L\ge n_0$ remains, so these lower bounds run from $n_0$ to about $3n_0$.

The factor and $n_0$ share one budget, since $\lambda=\lambda'+1+\log(c_1(T_0+\bar{A}))$. At $\lambda=128$, taking $\lambda'=64$ leaves $c_1T_0\le 2^{63}$, so the factor multiplies an $n_0$ that BKZ reaches with block sizes below 216 by the core-SVP estimate. The plain bound $L\ge n_0$ allows $c_1T_0$ up to $2^{127}$. The case $\lambda'=128$ needs $\lambda>129+\log(c_1T_0)$. Exclusion forces $`\tau<1/240`$ by Lemma 13(a), so $a_0=2^{24}$ needs $q/B$ of about $2^{32}$ or more, and $q^2/B$ of about $2^{64}B$ or more.

Asymptotically, let $q$ be polynomial, let the modes and hiding resist time $2^{\lambda}$, and let lattice reduction reach $n_0=\tilde{\Omega}(\lambda)$ in time $T_0\le 2^{\lambda/2}$. Then $L=\tilde{\Omega}(\lambda^2)$.

**The size in Theorem 5(c).** Take $k=2^{10}$ hops, $q=2^{40}$ calls, $\nu=2^{-128}$ and negligible $\delta$, which calls for $\lambda\ge 210$. Each block of stages then costs 87 bits. The lower bound is 11.1 kB at $H=0$, 3.7 kB at $H=1$ and 0.26 kB at $H=40$. Since $\nu\ge 2\nu_1$, the bound per block never exceeds $\lambda-3\log q-2$ bits. At $\lambda=128$ this is 6 bits for $q=2^{40}$, or 0.77 kB at $H=0$, and nothing from $q=2^{42}$. For $q=2^{20}$ it is 66 bits, or 8.5 kB.

For comparison, let the proofs of the tiered scheme in (b) carry their witnesses, so that it meets the rules of (c). At $H=0$ each label is then $2\lambda$ bits longer than the one in its payload, and at $\lambda=210$ the last object has about 54 kB.

### G.3 Where to look for a way around

A scheme can escape a theorem by leaving its model. The steps of the proofs show where to try.

**Affine hops (Section B).**

- The observer of Lemma 4 needs a second vector for the input's header, a list of the $2^F$ matrices and time $2^F\,\mathrm{poly}$. Computational unlinkability is covered only by Theorem 1(a), and only against an observer who has these (Section B.4). The lemma's union bound also makes the first case of Theorem 1(a) vacuous once $F\ge r_0$.
- Lemma 3 needs a linear map and a vector close to a smooth Gaussian. It misses nonlinear maps, widths below smoothing, and checks of an exact norm or shape, for which $\log C$ is large.
- Lemma 2 needs a map that respects the whole lattice, and not just a sublattice.
- The blind search cannot run if headers need a trapdoor, or if the new header is computed from $T$, as in folding. Its guarantee is too weak once $\log W\ge\lambda$, as when the input steers the randomness or each column has its own rejection step. With $W>1$ the same happens at large skew, which needs a long window of hops.
- No growth is forced in dimensions below $14w+\Phi$.

**Polynomial moves (Section D).** Long moves violate the box assumption, and dense tolerated sets leave nothing to forge. A large $D$ makes the attacks too slow. Lemma 10 needs unipotent moves, so it misses semisimple ones, and ring automorphisms that change the secret $s$. We expect that adding sign flips or ring rotations does not help, provided that they preserve the blocks and the box assumption at each base object, and that the moves conjugated by them still add small noise under the same $s$.

**Public shifts (Section E).** Lemma 12 fails if the update $X$ may read the column, or if shifts are defined only at some commitments. Several secrets, or correlated ones, escape the covering condition. Soundness may be argued with no short dual vector, or with a margin of at most 12. Dual vectors with parallel winding vectors may exclude different values, and Theorem 4(b) charges no more for many of them than for one. And the attacks that take time $q^2/B$ are too slow once this reaches $2^{\lambda}$, unless the sums $P$ have a closed form.

**Ideal proofs (Section F).** The model needs a bounded $H$, sparse labels, and classical stages whose randomness no earlier holder knows. It leaves out oracle-free relations, even if the string is hashed from the statement and programmed, and it has no homomorphic or witness encryption for programs with gates. It also leaves out proofs that are fixed by the statement, as in the witness maps of [Chakraborty, Prabhakaran and Wichs](https://eprint.iacr.org/2023/343), the arguments of [Mathialagan, Peters and Vaikuntanathan](https://eprint.iacr.org/2024/227), and constructions from obfuscation.

It is tempting to read $H$ as the number of hops that Section B allows a lattice proof. But the models are separate, and no theorem here joins them.
