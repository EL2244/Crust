# Exact witnesses from unreduced lattice folds, and two reductions against quantum attackers

Tachyon, the proposed next protocol for Zcash, merges proofs by *folding*: a random linear combination of commitments replaces them all ([Chapter 7](../../07-recursion.md)). Its commitments come from curves. Lattice commitments are linear too, but folding them makes the security proof harder, because rewinding the prover gives a fraction where we wanted a witness. A quantum prover adds a second difficulty. If it makes $Q$ oracle queries, the generic reduction for Fiat–Shamir, by [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282), loses a factor of about $Q^2$ for each round.

This page explores both difficulties. Our main finding is that folding can give an exact integer witness, if the prover's response is never reduced modulo the polynomial that defines the ring. From this we build a three-move proof for Boolean circuits, and a merge for claims over the integers. We then give two reductions against quantum attackers, one for a hash function and one for a lattice fold.

## The idea

A lattice commitment to a short vector $w$ of polynomials is $t=Aw$, computed modulo an integer $q$ and a polynomial $f$. Consider a fold of just one commitment. The verifier sends a short polynomial $c$, and the prover must respond with a short $z$ such that $Az=ct$. An honest prover sends $z=cw$.

An extractor who rewinds the prover gets two responses, whose differences $v=z-z'$ and $\bar{c}=c-c'$ satisfy $Av=\bar{c}t$. It would like to output $v/\bar{c}$, which we call the *view*. But nothing says that the view is short. The prover could commit to $1/2$ modulo $q$, a huge number, and still respond whenever all the coefficients of $c$ are even.

Now leave room in the ring. Give $w$ and $c$ each about a third of the degree of $f$, and have the verifier check the degree of $z$. Then neither the response nor its product with another challenge wraps around, and the view is a vector of ordinary rational functions in $\mathbb{Q}(X)$. Two different views of one commitment would give a Module-SIS solution, so the prover is tied to a single view $W$, and any two of its responses satisfy

```math
z-z'=(c-c')W.
```

The left side has integer coefficients. So if an entry of $W$ has denominator $g$ in lowest terms, then $g$ divides $c-c'$. A prover who committed to a fraction can respond only to challenges in one residue class modulo $g$.

How likely is one class? Here are three denominators, for a challenge with 336 small Gaussian coefficients.

| Denominator $g$ | $c$ is a multiple of $g$ when | Probability |
| --- | --- | --- |
| $2$ | all its coefficients are even | below $2^{-295}$ |
| $X-2$ | $c(2)=0$ | below $2^{-295}$ |
| $X-1$ | $c(1)=0$ | about $1/37$ |

The last two look alike, but $c(2)$ is spread over an enormous range, while $c(1)$ is only a sum of small numbers. The pattern is general. An irreducible denominator leaves the prover a negligible share of the challenges, unless it is $\pm X$ or has a root on the unit circle (Corollary B.3).

The remaining denominators fall to a test that we need anyway, the test that the witness consists of bits. Let $x$ be a polynomial with $L$ coefficients $x_a$, and let $J=1+X+\cdots+X^{L-1}$. The constant term of $`x(1/X)\,(x(X)-J(X))`$ is $\sum_a x_a(x_a-1)$, which for integers is zero exactly when they are all bits. We symmetrize this product and sum it over the entries of the view. The prover must show that the sum is a polynomial in $X$ and $1/X$ with no constant term.

On the unit circle, $`x(1/X)\,x(X)`$ is $|x|^2$. So if an entry has a pole there, the sum has one too, because positive terms cannot cancel. And a power of $X$ in the denominator only puts coefficients at negative exponents, whose squares add to the constant term. One test thus removes the last denominators and shows that what is left consists of bits.

The ingredients have close relatives. [Lyubashevsky](https://eprint.iacr.org/2016/796) poses SIS over polynomials of bounded degree with no reduction modulo $f$, and builds signatures on it. The test for bits is that of [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284). [Attema, Lyubashevsky and Seiler](https://eprint.iacr.org/2020/517) give the outline of our argument, modulo $(q,f)$. Module-SIS ties their prover to one view and one mask, a quadratic equation in the challenge tests what is committed, and Fourier analysis bounds the probability of a class of challenges modulo a factor of $f$. [Bünz and Fisch](https://eprint.iacr.org/2022/458) extract rational openings under integer challenges, an analysis that [height extraction for lattice folds](lattice-fold-height-extraction.md) carries to trees of folds of bounded depth. [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) analyze lattice folding over number rings by bounding the probability that challenges satisfy a congruence modulo an ideal.

## The four theorems

The theorems are independent, and none involves recursion. The first two cover classical provers, and the last two cover quantum attackers.

**A three-move proof for Boolean circuits** (Theorem 1, section C). The witness is cut into $k$ columns, which are committed separately and folded. In $k+5$ expected runs of the prover, an extractor finds an exact witness or a Module-SIS solution, with knowledge error $2^{-135}$. Under Module-LWE, the transcripts that an honest prover and verifier complete can be simulated. One variant proves $N$ gates in $`O(n_{\ast}\sqrt{N}\log^2N)`$ bits, where $`n_{\ast}`$ bounds the number of ring elements of randomness in a commitment. The variant that we size grows as $N^{2/3}$, and its proofs are large. We compute 7.2 MB for a chain of 256 BLAKE3 calls and 11.4 MB for 2,052 calls, where [our hash-based proof](../short-proofs/standalone-leaf-proof.md) of a payment, without its signature and exclusion proofs, takes 15 kB. The interest lies in getting an exact witness from so few moves.

**An exact merge over the integers** (Theorem 2, section D). Here 1,024 committed columns, subject to diagonal quadratic equations over $\mathbb{Z}$, fold into one short vector that need only satisfy linear equations. The verifier catches fractions in another way, by reading the view modulo a random prime. In 1,027 expected runs, an extractor finds integer views that satisfy the equations or a Module-SIS solution, with error $2^{-130.6}$. Since integer equations can express any congruence, one merge serves claims over any moduli. It hides nothing, and we leave open a short proof for the folded vector.

**A collapsing hash from LPN** (Theorem 3, section E). A hash is *collapsing* if an attacker who prepares a superposition of preimages of one digest cannot tell whether it has been measured. Quantum rewinding uses this in place of collision resistance. Take the plain syndrome hash, which encodes its input as a word of low weight and multiplies it by a binary matrix. We turn any collapsing attacker into a quantum distinguisher for learning parity with noise (LPN), whose advantage is smaller by an exactly known factor. That factor grows exponentially with the weight, so the result is asymptotic, and we draw no concrete parameters from it.

**One lattice fold against quantum provers** (Theorem 4, section F). We extract from a class of three-round proofs that end in one fold, in the quantum random-oracle model. We assume a collapsing hash, Module-LWE, and a weak form of collapsing for the maps that shorten the messages, which lattice maps have under LWE. As in [our theorem for four rounds](../quantum-proofs/quantum-lattice-fold-extraction.md), all the rounds together lose one factor of $Q^2$. But for a prover of time $T$, the hash now need only resist time about $QT$ in place of $Q^2T$, which allows shorter digests.

Let the bound for a random function stand in for the hash, and require 24 bits of *grinding*, a proof of work before each challenge. Then 32-byte digests serve at $Q=T=2^{64}$, from a hash with a wider inner state, such as a sponge with a capacity of 512 bits. The four-round theorem uses 55 bytes for $2^{63}$ queries, with 12 bits of grinding. Both figures are for a knowledge error of about $1/2$, and smaller errors need longer digests. Only the hash gains, since our extractor still takes about $2^{210}$ steps at this size. So the theorem says nothing about a relation whose witnesses can be found faster than that, unless the proof also carries the witness in encrypted form (Corollary F.8). These figures price the theorem's hypotheses, and not an instance of the class.

Each theorem has a paper proof. For the first three, [Lean files](../../lean/recursion/unreduced-lattice-folds/) check algebraic and counting steps, and we point these out after each proof. The protocols, extractors and probability bounds have no Lean counterpart. [The code](../../code/recursion/unreduced-lattice-folds/) computes the figures.

## A. Conventions and two retry lemmas

Symbols introduced in sections C to F are local to their section. For a vector $v$ of polynomials, $|v|$ is the Euclidean norm of all its coefficients.

Fix a monic $f\in\mathbb{Z}[X]$, a modulus $q$ and a bound $`\beta<q`$. Let $A$ be a matrix over $`\mathbb{Z}_q[X]/(f)`$ that is uniform or, where we say so, uniform next to an identity block. The Module-SIS problem $\mathrm{MSIS}(A,\beta)$ asks for a nonzero vector $x$ of integer polynomials of degree below $\deg f$, with $Ax=0$ modulo $(q,f)$ and $|x|\le\beta$. The extractors of sections C and D work for every $A$, and output either a witness or such an $x$. So the problem must be hard for algorithms with their expected running time.

An extractor *has error $\kappa_0$ in $\mathsf{t}$ runs* if, for every randomized prover that is accepted with probability $\mathrm{acc}$, it runs the prover at most $\mathsf{t}$ times in expectation and succeeds with probability at least $\mathrm{acc}-\kappa_0$.

The *mass* of a set of challenges is its probability. We assume that all samplers are exact. A sampler whose distribution is pointwise at most $1+\delta$ times the ideal one would multiply every bound on a mass by $1+\delta$. A statistical distance of $\delta$ would add $\delta$ to each bound, so it would have to be smaller than the bounds themselves.

Our extractors use a familiar piece of accounting. If a prover succeeds with probability $\mathsf{p}$, finding a second success takes $1/\mathsf{p}$ tries. But we look for one only after a first success, which has probability $\mathsf{p}$, so the search costs one try on average.

To state this generally, call a *line* any randomized map from a challenge, drawn from a fixed distribution, to an answer or a failure. Typically it is the prover with all but one part of the challenge held fixed. A *trial* draws a challenge and evaluates the line with fresh randomness, and $\mathsf{p}$ is its probability of success. *Retry* repeats trials until one succeeds. The *history* is everything that happened before, and it decides whether Retry is entered.

**Lemma A.1 (retrying).** (a) Suppose that the history is independent of Retry's trials, and enters Retry with probability at most $\mathsf{p}$. Then Retry makes at most one trial in expectation. Let $\varphi\ge 0$ be a function of the history and the returned trial, such as the indicator of an event, or the expected cost or failure probability of what follows. If a single trial has $\mathbb{E}[\varphi;\text{the trial succeeds}]\le\Phi$ for every history, then $\mathbb{E}[\varphi;\text{Retry is entered}]\le\Phi$.

(b) Give each successful trial a *label*, by a function that is fixed with the line, and suppose that each label has mass at most $\epsilon'$ among all trials. Make a first trial, and enter Retry if it succeeds. The probability of getting two successes with the same label is at most $\epsilon'$.

*Proof.* If $\mathsf{p}=0$, Retry is never entered. Otherwise, once entered, it makes $1/\mathsf{p}$ trials in expectation and returns a trial conditioned on success, for which $\varphi$ has mean at most $\Phi/\mathsf{p}$. Multiplying by the probability of entry gives (a). For (b), let $`m_{\ell}`$ be the mass of label $\ell$. The probability is $`\sum_{\ell}m_{\ell}^2/\mathsf{p}\le\epsilon'\sum_{\ell}m_{\ell}/\mathsf{p}=\epsilon'`$. ∎

Under Fiat–Shamir the prover chooses which of its $Q$ queries supplies the challenge, and the next lemma shows that this costs a factor of $Q+1$.

Think of the random oracle as a table $O$ of independent entries, where an entry's name fixes the distribution of its content. The prover $\mathsf{P}^O$ makes at most $Q$ queries, and we take it to be deterministic by averaging over its randomness. The extractor will redraw one *block* of the table at a time. Blocks are disjoint, independent parts of the table such that each entry meets at most one. They might be whole entries, one fixed coordinate of each entry, or all the entries under one prefix from a prefix-free set. The prover's output names one block, $\mathrm{ix}$.

Let $\mathsf{E}(O)$ be an algorithm that starts by running $\mathsf{P}^O$, makes $\mathsf{t}$ expected runs in all, and either answers or fails. A block $\mathsf{a}$ and the rest of the table, $`O_{-\mathsf{a}}`$, define a line $`\mathsf{F}_{\mathsf{a}}`$. It puts its challenge into $\mathsf{a}$ and runs $\mathsf{P}$, fails if $\mathrm{ix}\ne\mathsf{a}$, and otherwise continues as $\mathsf{E}$ does. Call $\mathsf{a}$ *possible* if some content of $\mathsf{a}$ gives $\mathrm{ix}=\mathsf{a}$, a property that depends only on $`O_{-\mathsf{a}}`$.

**Lemma A.2 (retrying with a random oracle).** We have $`\sum_{\mathsf{a}}\Pr[\mathsf{a}\text{ is possible}]\le Q+1`$. Suppose that Retry on $`\mathsf{F}_{\mathrm{ix}}`$ is entered only after $\mathsf{E}(O)$ has answered. Then it makes at most $Q+1+\mathsf{t}$ expected runs, and every probability bound $\epsilon'$ that Lemma A.1 gives for each $`(\mathsf{a},O_{-\mathsf{a}})`$ holds overall as $(Q+1)\epsilon'$.

*Proof.* If $\mathsf{P}^O$ does not read $\mathsf{a}$, it runs in the same way for all contents of $\mathsf{a}$, so $\mathsf{a}$ is possible only if it is $\mathrm{ix}(O)$. Hence each table has at most $Q+1$ possible blocks.

Given $`O_{-\mathsf{a}}`$, the content of $\mathsf{a}$ is fresh. So the event that $\mathrm{ix}=\mathsf{a}$ and $\mathsf{E}(O)$ answers is the success of a first trial of $`\mathsf{F}_{\mathsf{a}}`$, and it occurs only if $\mathsf{a}$ is possible. Apply Lemma A.1 and sum over $\mathsf{a}$. Whether a trial is made depends only on earlier trials, so each possible block costs at most as much as one trial in expectation. That is one run, plus the rest of $\mathsf{E}$ if $\mathrm{ix}=\mathsf{a}$. Summed over the blocks, these two costs are at most $Q+1$ and $\mathsf{t}$. ∎

## B. Challenges in $\mathbb{Z}[X]$

Theorem 1 rests on three facts about integer polynomials. A challenge rarely falls in a given residue class, it rarely satisfies a given quadratic equation, and a positive form rules out the denominators that the first fact misses.

A challenge is a polynomial with $\kappa$ discrete Gaussian coefficients. Let $\varrho_s(x)=e^{-\pi x^2/s^2}$ and $r_s=\varrho_s(\mathbb{Z})$. We write $\chi_0$ for the distribution of $`c=\sum_{a<\kappa}c_aX^a`$, where the $c_a$ are independent and have mass $\varrho_s(c_a)/r_s$. The sum $r_s$ increases with $s$, and $r_s\ge 1$ and $r_2>2$. Poisson summation gives the two properties of Gaussians that we need: the characteristic function is positive, as $\sum_j\varrho_s(j)e^{2\pi ijt}>0$, and shifting cannot raise the sum, as $\varrho_s(\mathbb{Z}+x)\le r_s$.

A star denotes the map $X\mapsto 1/X$ on $\mathbb{Q}(X)$, and $\mathrm{ct}$ is the constant term of a Laurent polynomial. *The circle* is the unit circle $|\zeta|=1$, on which the star is complex conjugation.

### The mass of a residue class

Let $\mu_0(g)$ be the largest $\chi_0$-mass of a residue class modulo $g\mathbb{Z}[X]$. What separates $X-2$ from $X-1$ is the *Mahler measure*, which for $g=g_n\prod_j(X-\alpha_j)$ is

```math
M(g)=|g_n|\prod_j\max(1,|\alpha_j|).
```

It is 2 for the denominators $2$ and $X-2$, and 1 for $X-1$. The measure is multiplicative, and is at least $|g_n|$ and $|g(0)|$. By Jensen's formula it is the geometric mean of $|g(\zeta)|$ on the circle, so it is at most the norm $|g|$.

The multiples of $g$ form a lattice, and the larger $M(g)$ is, the sparser the lattice. Since $r_t$ is close to $t$ for $t\ge 1$, part (a) of the next lemma says roughly that each further coefficient of the challenge divides the mass of a class by $M(g)$, as long as $M(g)\le s$. Part (b) serves large degrees, whatever the measure.

**Lemma B.1 (class mass).** Let $g\ne 0$ have degree $`n<\kappa`$.

(a) $`\mu_0(g)\le r_{s/M(g)}^{\kappa-n}/r_s^{\kappa}`$. This bound decreases as $n$ or $M(g)$ grows.

(b) If $g$ is monic, $n\ge 1$ and $g(0)\ne 0$, then $\mu_0(g)\le p_B^n$. Here $B=\lfloor\kappa/n\rfloor$, and $p_B\le 1/r_s$ is the probability that $B$ coefficients sum to 0.

*Proof.* (a) The challenges in a class form a coset $x_0+\sum_ij_ib_i$ of the lattice with basis $b_i=X^ig$, for $`0\le i<\kappa-n`$. The $i$-th Gram–Schmidt norm is the minimum of $|ug|$ over real monic $u$ of degree $i$, and $|ug|\ge M(u)M(g)\ge M(g)$. A point's coordinate along the $i$-th Gram–Schmidt vector is that norm times $j_i+\theta_i$, where $\theta_i$ depends only on $x_0$ and the $j_l$ with $l>i$. Drop the part of the point that is orthogonal to the lattice, and sum the Gaussian weight over $j_0$, then over $j_1$, and so on. Each sum is at most $`r_{s/M(g)}`$.

(b) Identify $\mathbb{Z}[X]/(g)$ with $\mathbb{Z}^n$. Multiplication by $X^n$ is an integer matrix $V$ of determinant $\pm g(0)^n\ne 0$. Fix the coefficients of index at least $Bn$, and cut the others into pieces $c^{(0)},\ldots,c^{(B-1)}\in\mathbb{Z}^n$. The class of $c$ is then given by $\sum_bV^bc^{(b)}$. Let $\varphi\ge 0$ be the characteristic function of one piece, on the torus $(\mathbb{R}/\mathbb{Z})^n$. By Fourier inversion and Hölder's inequality, each value of the sum has mass at most

```math
\int\prod_b\varphi\big((V^{\top})^bt\big)\,dt\le\prod_b\Big(\int\varphi\big((V^{\top})^bt\big)^B\,dt\Big)^{1/B}.
```

The map $V^{\top}$ is a surjective endomorphism of the torus, so it preserves the uniform measure. Each integral on the right therefore equals $\int\varphi^B=p_B^n$. ∎

In [Lean](../../lean/recursion/unreduced-lattice-folds/LaurentPositivity.lean), `landau_step` is the bound $|ug|\ge M(g)$ of part (a). The rest of Lemma B.1, and Lemmas B.2, B.4 and B.6, are proved only here.

The hard case is a polynomial of moderate degree whose measure is close to 1. Call $g$ *reciprocal* if $X^ng(1/X)=\pm g$. A theorem of [Smyth](https://doi.org/10.1112/blms/3.2.169) (1971) disposes of all others: an irreducible $g\ne\pm X$ that is not reciprocal has $M(g)\ge 1.3247$.

For a reciprocal polynomial we use the hypothesis that no root is on the circle. Its roots then come in pairs $\alpha$ and $1/\bar{\alpha}$, mirror images in the circle. If the measure is close to 1, the two roots of every pair are close together, and the discriminant is small. But a number field cannot have a small discriminant.

**Lemma B.2 (discriminant).** Let $g$ be monic, irreducible and reciprocal of degree $n$, with no root on the circle. Then $n$ is even, and $n/2$ of the roots have moduli $\exp(\eta_j)>1$, where $\sum_j\eta_j=\ln M(g)$. Moreover $`\ln|\mathrm{disc}\,g|\le\sum_j\psi(\eta_j)`$, for the increasing function

```math
\psi(\eta)=\ln\big(S(\eta)^2-n^2\big),\qquad S(\eta)=\frac{\sinh n\eta}{\sinh\eta}.
```

Hence $\ln M(g)>m$ if every number field of degree $n$ has root discriminant at least $\mathrm{rd}$ and, for some $l\ge 0$,

```math
\frac{n}{2}\sup_{0<\eta\le m}\big(\psi(\eta)-l\eta\big)+lm<n\ln\mathrm{rd}.
```

*Proof.* The map $\alpha\mapsto 1/\bar{\alpha}$ permutes the roots with no fixed point, and swaps the inside of the circle with the outside. Scale each Vandermonde row $`(\alpha^i)_{i<n}`$ by $|\alpha|^{-(n-1)/2}$. These factors multiply to 1, so the Gram determinant of the rows is still $`|\mathrm{disc}\,g|`$. The rows of $\alpha$ and $1/\bar{\alpha}$ both have squared norm $\sum_i\exp(\eta(2i-n+1))=S(\eta)$, which is a sum of hyperbolic cosines and so increases. Their inner product is $\sum_i\alpha^i\alpha^{-i}=n$. Fischer's inequality bounds the Gram determinant by the product of the determinants of these $2\times 2$ blocks.

If $\ln M(g)\le m$, then every $\eta_j\le m$, and $\sum_j\psi(\eta_j)=\sum_j(\psi(\eta_j)-l\eta_j)+l\ln M(g)$ is below $n\ln\mathrm{rd}$. That is impossible, since the discriminant of the field divides $`\mathrm{disc}\,g`$. ∎

With $1\times 1$ blocks, the same argument gives Mahler's discriminant inequality of 1964.

The root discriminant is the $n$-th root of the discriminant's absolute value. We bound it by the unconditional inequality of Odlyzko and Poitou, with Tartar's function. For every $a>0$, a field of degree $n$ has

```math
\ln\mathrm{rd}\ge\gamma_E+\ln 4\pi-\int_0^{\infty}\frac{1-\mathsf{f}(x)}{\sinh x}\,dx-\frac{12\pi}{5an},
```

where $\gamma_E$ is Euler's constant and $\mathsf{f}(x)=(3(\sin u-u\cos u)/u^3)^2$ with $u=ax$. Real places would only add a nonnegative term. [A script](../../code/recursion/unreduced-lattice-folds/class_mass.py) evaluates this bound and Lemma B.2 for every even $n\le 66$. It checks these values, and the bounds on masses below, in interval arithmetic.

| $n$ | 2 | 10 | 20 | 30 | 40 | 54 | 66 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $\mathrm{rd}$ is at least | 1.72 | 6.60 | 9.80 | 11.70 | 12.99 | 14.25 | 15.03 |
| $M(g)$ is at least | 2.18 | 1.703 | 1.501 | 1.388 | 1.317 | 1.252 | 1.215 |

### The challenge distribution

Take $s=2$, $\kappa=336$, $T=46$ and $f=X^{1024}+1$. We want multiplication by a challenge to stretch no vector by much, so we filter. The distribution $\chi$ is $\chi_0$ conditioned, by an exact test, on $|c_a|\le 12$ for all $a$ and $|c(\zeta)|\le T$ at all roots $\zeta$ of $f$. Parseval's identity at those roots then gives $|cv\bmod f|\le T|v|$ for every real $v$ of degree below 1024, and no reduction occurs if $`\deg cv<1024`$.

Let $`\pi_{\chi}`$ be the probability of passing the filter, so that filtering multiplies a mass by at most $`1/\pi_{\chi}`$. Lemma B.6 shows that $`\pi_{\chi}\ge 0.69`$.

**Corollary B.3 (denominators off the circle).** Let $g\ne\pm X$ be irreducible in $\mathbb{Z}[X]$ with no root on the circle; it may be a prime of $\mathbb{Z}$. Every class modulo $g$ has $\chi$-mass at most $\varepsilon=2^{-135.3}$. A single challenge has $\chi$-mass at most $\nu=2^{-335}$.

Asymptotically, $\kappa=O(\lambda\log^3\lambda)$ coefficients give $\mu_0(g)\le 2^{-\lambda}$ for all such $g$. A filter at $d$ roots passes with probability at least $1/2$ for some $T=O(\sqrt{\kappa\log d})$ and some bound $O(\sqrt{\log\kappa})$ on the coefficients.

*Proof.* Let $n$ be the degree of $g$. The table goes through the cases at $\kappa=336$, where (a) and (b) are the parts of Lemma B.1. After its first two rows we may take $g$ to be monic with $g(0)=\pm 1$. Then $n\ge 2$, since $X\pm 1$ has a root on the circle.

| Case | Bound used | $-\log_2\mu_0(g)$ is at least |
| --- | --- | --- |
| $n\ge\kappa$ | A class holds at most one challenge | 336 |
| $\vert g_n\vert\ge 2$ or $\vert g(0)\vert\ge 2$, any $`n<\kappa`$ | (a), with $M(g)\ge 2$, at its largest for $n=0$ | 295.8 |
| Not reciprocal, $n=2$ | (a), with $M(g)\ge 1.618$, since $g=X^2+aX-1$ and $a\ne 0$ | 226 |
| Not reciprocal, $n\ge 3$ | (a), with Smyth's theorem | 137.3 |
| Reciprocal, even $n\le 66$ | (a), with Lemma B.2 | 141.8 |
| Reciprocal, even $n\ge 68$ | (b) | 135.93 |

The filter costs $`\log_2(1/0.69)<0.54`$ bits, which gives $\varepsilon$ from the last row and $\nu$ from the first.

For the asymptotic claim, a class again holds at most one challenge if $n\ge\kappa$, and a monic $g$ with $`\lambda\le n<\kappa`$ has $p_B^n\le 2^{-\lambda}$. Otherwise either $M(g)\ge 2$, or $`n<\lambda`$ and $g$ is not cyclotomic. In the latter case [Dobrowolski](https://doi.org/10.4064/aa-34-4-391-401)'s bound says that $M(g)\ge 1+\Omega(1/\ln^3n)$. So $M'=\min(M(g),4/3)$ is at least $1+\Omega(1/\ln^3\lambda)$. The identity $r_t=t\sum_je^{-\pi t^2j^2}$ shows that $d\ln r_t/d\ln t\ge 0.9$ on $[1.5,2]$, so (a) gives $\mu_0(g)\le(M')^{-0.9\kappa}$. As for the filter, completing the square gives $`\mathbb{E}\,e^{\theta c_a}\le e^{\theta^2/\pi}`$. So the $c_a$ and the real and imaginary parts of each $c(\zeta)$ have Gaussian tails, and a union bound finishes the proof. ∎

### Quadratic equations and positivity

The verifier's main check will be quadratic in the challenge, and will involve both $c$ and $c^\ast$. Such an equation can have many solutions: $cc^\ast$ is unchanged, for example, when $c$ is negated, shifted or reversed. So the Schwartz–Zippel lemma does not apply directly. We show instead that the solutions fall into at most $\kappa+1$ families, and that within a family about half of the coefficients are determined by the rest.

**Lemma B.4 (sesquilinear zeros).** Let $\delta,b,b',a\in\mathbb{Q}(X)$ with $\delta\ne 0$. The set of challenges $c$ with $\delta cc^\ast+bc+b'c^\ast+a=0$ has $\chi_0$-mass at most $(\kappa+1)r_s^{-\lfloor\kappa/2\rfloor}$, and $\chi$-mass at most $\varepsilon_S=2^{-159}$.

*Proof.* Dividing through, we may take $\delta=1$. The equation then reads $PR=K$, with $P=c+b'$, $R=c^\ast+b$ and $K=bb'-a$. If $K=0$ it has at most two solutions.

Otherwise, work in the field $\mathbb{Q}((X))$ of Laurent series, with valuation $\mathrm{val}$, and let $`v=\mathrm{val}\,P`$. At most one $c$ has $v\ge\kappa$, and $v$ takes at most $\kappa$ values below $\kappa$ (just one if $`\mathrm{val}\,b'<0`$). Fix $v$, and put $`v'=\mathrm{val}\,K-v`$ and $\sigma=v-v'$.

Since $R=K/P$, the coefficient of $R$ at $v'+n$ is a function of the coefficients of $P$ up to $v+n$, and is 0 for $`n<0`$. We can read $c_a$ at position $-a$ of $R$, so it is a function of the $c_l$ with $l\le\sigma-a$. In the same way, $P=K/R$ makes $c_a$ a function of the $c_l$ with $l\ge\sigma-a$. Thus the coefficients above $\sigma/2$ are determined by those below, and conversely. One side has at least $\lfloor\kappa/2\rfloor$ coefficients, and each takes a given value with probability at most $1/r_s$. ∎

Two kinds of denominator are left, and the linear checks of a fold do not exclude them. Under $\chi_0$, $c/X$ is a polynomial with probability $1/r_2\approx 1/2$, and $c/(1-X)$ is one with probability $`p_{336}\approx 2^{-5.2}`$. The test for bits removes both kinds. In this lemma and in the protocol, $g$ indexes the entries of a vector.

**Lemma B.5 (positivity).** Take finitely many $x_g\in\mathbb{Q}(X)$, $J_g\in\mathbb{Z}[X,1/X]$ and weights $\omega_g>0$, and put

```math
\Phi=\sum_g\omega_g\big(2x_g^\ast x_g-J_g^\ast x_g-x_g^\ast J_g\big).
```

(a) Suppose that $\Phi\in\mathbb{Q}[X,1/X]$. Write $x_g$ in lowest terms in $\mathbb{Z}[X]$. If every irreducible factor of its denominator is $\pm X$ or has a root on the circle, then $x_g\in\mathbb{Z}[X,1/X]$.

(b) Suppose that all $x_g\in\mathbb{Z}[X,1/X]$, and that all $J_g$ have coefficients 0 or 1. Then $`\mathrm{ct}\,\Phi\ge 0`$, with equality exactly if each coefficient of each $x_g$ is either 0 or the matching coefficient of $J_g$.

*Proof.* (a) On the circle, away from finitely many poles, $\Phi=\sum_g\omega_g(2|x_g-J_g/2|^2-|J_g|^2/2)$. Since $\Phi$ and the $J_g$ are bounded there, so is every $x_g$. Write $x_g=u/u'$ in lowest terms in $\mathbb{Z}[X]$, and suppose that an irreducible factor $h$ of $u'$ has a root $\zeta$ on the circle. As $h$ does not divide $u$, Gauss's lemma gives $u(\zeta)\ne 0$, so $\zeta$ is a pole, which is impossible. Hence $u'=\pm X^n$.

(b) We have $`\mathrm{ct}\,\Phi=2\sum_g\omega_g\sum_nx_{g,n}(x_{g,n}-J_{g,n})`$. For an integer $j$ and a bit $J$, the product $j(j-J)$ is nonnegative, and is zero only when $j$ is 0 or $J$. ∎

[Lean](../../lean/recursion/unreduced-lattice-folds/LaurentPositivity.lean) proves both parts for integer weights, which is the case that Theorem 1 uses. Part (a) is `laurent_integrality_rat`, stated for a common denominator whose irreducible factors all have a root on the circle; powers of $X$ are units of the ring in which it works. Part (b) is `ct_lemma`.

### How often the filter passes

A union bound over the roots shows that the filter passes often. The averaging over directions in the next lemma loses less than a bound on the real and imaginary parts separately. We write $I_0(x)=\frac{1}{2\pi}\int_0^{2\pi}e^{x\cos\alpha}d\alpha$ for the modified Bessel function, which increases with $|x|$.

**Lemma B.6 (filter).** Let $`c=\sum_{a<\kappa}c_aX^a`$ have independent real coefficients with $`\mathbb{E}\,e^{\theta c_a}\le e^{\mathsf{v}\theta^2/2}`$ for all real $\theta$. For $\zeta$ on the circle put $`\mathsf{s}=|\sum_{a<\kappa}\zeta^{2a}|`$. Then for all $T,\theta>0$,

```math
\Pr[|c(\zeta)|>T]\le\frac{e^{\mathsf{v}\kappa\theta^2/4}\,I_0(\mathsf{v}\mathsf{s}\theta^2/4)}{I_0(\theta T)}.
```

Hence $`\pi_{\chi}\ge 0.69`$, and the filter of section D passes with probability at least 0.78.

*Proof.* Let $\zeta=e^{i\phi}$. For a direction $\alpha$, the real part of $c(\zeta)e^{-i\alpha}$ is $\sum_ac_a\cos(a\phi-\alpha)$, and $`2\sum_a\cos^2(a\phi-\alpha)=\kappa+\mathsf{s}\cos(2\alpha-\alpha_0)`$ for some $\alpha_0$. Average $`\exp(\theta\,\mathrm{Re}(c(\zeta)e^{-i\alpha}))`$ over $\alpha$, which gives $I_0(\theta|c(\zeta)|)$. By the hypothesis, its mean over $c$ is at most the numerator. Apply Markov's inequality.

For $\chi_0$, completing the square gives $\mathsf{v}=2/\pi$. A coefficient that is 0 with probability $1/2$ and $\pm 1$ with probability $1/4$ each, as in section D, has $`\mathbb{E}\,e^{\theta c_a}=\cosh^2(\theta/2)\le e^{\theta^2/4}`$, so $\mathsf{v}=1/2$. Conjugate roots give the same $|c(\zeta)|$, so we sum over one root of each pair. For $\chi_0$ we add $`2\kappa e^{-169\pi/4}<2^{-180}`$ for a coefficient above 12. [A script](../../code/recursion/unreduced-lattice-folds/filter_rate.py) picks $\theta$ for each root and [evaluates the sums](../../code/recursion/unreduced-lattice-folds/filter_rate.out) in interval arithmetic. ∎

Both filters pass more often than this, about 98 times in 100 in the script's samples.

## C. A proof for Boolean circuits with one challenge (Theorem 1)

The witness is a table of bits, cut into $k$ columns $w_i$. The prover commits to each column, the verifier sends a polynomial $c_i$ for each, and the prover responds with the *polynomial fold* $z=y+\sum_ic_iw_i$, where $y$ is a random mask. So the proof holds $k$ commitments but only one response, and balancing the two is what makes it sublinear.

The verifier applies the form of Lemma B.5 to $z$. With two columns and no mask, it expands as

```math
c_1^\ast c_1\Phi_{11}+c_1^\ast c_2\Phi_{12}+c_2^\ast c_1\Phi_{21}+c_2^\ast c_2\Phi_{22},
```

where $`\Phi_{li}`$ pairs column $l$ with column $i$. All that we want to know is that $`\Phi_{11}`$ and $`\Phi_{22}`$ have no constant term. Their other coefficients and the two cross terms are, in the usual phrase, *garbage terms*. The prover commits to these in advance and folds them too, and the verifier checks that they cancel the whole sum. The garbage for $`\Phi_{11}`$ enters as $Xe+(Xe)^\ast$ for a polynomial $e$, so it can cancel every coefficient except the constant one.

This works only if $e$ really is a polynomial. For $e=1/(1-X)$ we have $Xe+(Xe)^\ast=-1$, so a prover who committed to such a fraction could cancel a constant term as well. We therefore fold the garbage a second time, with integers as challenges. Rewinding this *integer fold* divides only by an integer, which leaves a polynomial with rational coefficients, and that is enough.

The protocol needs two more things. A cross term can have a constant term even for an honest prover, and we give two ways to cancel it, variants F and S. And the columns have to be tied together, for which the prover sends *tags*, small commitments to the values that two columns share.

### The relation

Let $d=1024$ and $f=X^d+1$, and let $\kappa,T,\chi,\varepsilon,\varepsilon_S,\nu$ be as in section B. A polynomial of the witness has $L$ coefficients, where $256\le L\le 354$. The upper bound gives $L+2\kappa-2\le d$, which leaves room to multiply by two challenges. We write $`\mathcal{P}_n`$ for the integer polynomials of degree below $n$, and $\mathcal{S}=\mathbb{Z}[X,X^{-1}]$. In this section $\Vert\cdot\Vert$ is the Euclidean norm, or the spectral norm of a matrix, and $\zeta$ runs over the roots of $f$.

A *column* is a vector $`w_i\in\mathcal{P}_L^m`$. Its $m$ entries are its *rows*, and their coefficients are *cells*. The statement extends each column by affine combinations of its rows, to $x_i=Uw_i+u_i$, and says which cells of the result must be bits and which must be zero. That is enough to check gates: for bits $\alpha,\alpha',\alpha''$, the number $\alpha+\alpha'+2\alpha''-2$ is a bit exactly if $\alpha''$ is the NAND of the other two.

In full, a *statement* with $k$ columns and $m$ rows consists of:

- a matrix $U$ over $\mathcal{S}$, with exponents in $[-\ell,\ell]$ and $m'$ rows, of which the first $m$ form the identity;
- for each column, a vector $u_i\in\mathcal{S}^{m'}$ that is zero on the first $m$ rows, and a vector $`J_i\in\mathcal{P}_L^{m'}`$ with coefficients 0 or 1;
- a positive integer weight $\omega_g$ for each of the $m'$ rows;
- *selectors* $\pi_j$, each of which lists at most $`m_{\pi}`$ rows of a column, padded with zeros to that length;
- a set of disjoint *wires* $`\{(j,i),(j',i')\}`$.

A *witness* is a list of columns $w_1,\ldots,w_k$ with two properties. First, each column meets its *claim*: every coefficient of $x_i$, at every exponent, is either 0 or the matching coefficient of $J_i$. Second, $`\pi_jw_i=\pi_{j'}w_{i'}`$ for every wire. Thus a row with $J=0$ is a linear equation, and a row with $`J=\mathbf{1}=\sum_{a<L}X^a`$ is a row of bits.

### The garbage terms

The form that pairs two columns is

```math
\Phi(x,J;x',J')=\sum_g\omega_g\big(2x_g^\ast x'_g-J_g^\ast x'_g-x_g^\ast J'_g\big),\qquad\Phi_{li}=\Phi(x_l,J_l;x_i,J_i).
```

It is sesquilinear in the pairs $(x,J)$ and $(x',J')$, and $`\Phi_{il}=\Phi_{li}^\ast`$. In terms of the centered vectors $\tilde{x}=x-J/2$, we have $`\Phi_{li}=\sum_g\omega_g(2\tilde{x}_{lg}^\ast\tilde{x}_{ig}-\frac{1}{2}J_{lg}^\ast J_{ig})`$. For a witness, $\tilde{x}$ is $\pm\frac{1}{2}$ on the support of $J$ and 0 elsewhere. So $`\mathrm{ct}\,\Phi_{ii}=0`$, and each cell adds 0 or $-\omega_g$ to $`\mathrm{ct}\,\Phi_{li}`$.

The part that depends only on the $J_i$ is public, and we remove it to keep the garbage small. Let $`j_{li,a}`$ be the coefficient of $X^a$ in $`\sum_g\omega_gJ_{lg}^\ast J_{ig}`$. The public *offset* $`D_{li}=D_{il}^\ast`$ has coefficient $`\lfloor j_{li,a}/2\rfloor`$ at each $a\ne 0$. For a witness, that coefficient of $`\Phi_{li}+D_{li}`$ is then at most $`(j_{li,a}+1)/2`$ in absolute value. This only saves bits, since without it the bound would be $`j_{li,a}\le L\sum\omega_g`$. The offset's constant term is 0 if $l=i$, and otherwise a number $D$ that depends on the variant.

Some of the $m$ rows are *auxiliary rows*, which the prover fills for the protocol's own use. No other row of $U$ reads them, and any bits on the support of $J_i$ satisfy their claims.

**Variant F** (filler) uses auxiliary rows to top up the constant term of each cross term to a known value. Let $D=L\sum\omega_g$, summed over the rows that are not filler, and let $\Phi^{\circ}$ be the form on those rows. The filler is $\lceil k(k-1)/2L\rceil$ groups of $n_F=\lceil\log_2(D+1)\rceil$ rows, with weights $1,2,\ldots,2^{n_F-1}$. Each pair of columns $l>i$ owns one exponent in one group. In those cells $J_l=J_i=1$ and the other columns have $J=0$. Column $l$ holds zeros there, and column $i$ holds the binary digits of $`D+\mathrm{ct}\,\Phi_{li}^{\circ}`$, a number in $[0,D]$. These cells subtract that number from $`\mathrm{ct}\,\Phi_{li}`$ and change no other pair's constant term. So $`\mathrm{ct}(\Phi_{li}+D_{li})=0`$ for all $l$ and $i$.

**Variant S** (shifts) has no filler, and $D=0$. It uses $\theta=\lceil\log_2k\rceil$ extra families of garbage terms, where variant F has $\theta=0$. Let $a_t(i)$ be bit $t$ of $i-1$, for $1\le t\le\theta$, and let $a_0(i)=0$. In family $t$, the garbage for the pair $(l,i)$ is multiplied by $X^{1-a_t(l)+a_t(i)}$. Two different indices differ in some bit, and in that family the factor for either $(l,i)$ or $(i,l)$ is 1, so the garbage can reach the constant term. For $l=i$ the factor is always $X$, and it cannot.

We can now define the garbage terms $`e_{li}^t`$ of both variants. Let $`-Xe_{li}^0`$ be the part of $`\Phi_{li}+D_{li}`$ with positive exponents, so that $`e_{li}^0\in\mathcal{P}_{L-1}`$. In variant S, for $l\ne i$, let $t\ge 1$ be the first index at which $a_t(l)\ne a_t(i)$. If $a_t(l)=1$, put $`e_{li}^t=-\mathrm{ct}\,\Phi_{li}`$. Every other $`e_{li}^t`$ with $t\ge 1$ is 0. Then

```math
\Phi_{li}+D_{li}+\sum_{t=0}^{\theta}\Big(X^{1-a_t(l)+a_t(i)}e_{li}^t+\big(X^{1-a_t(i)+a_t(l)}e_{il}^t\big)^\ast\Big)=0.\qquad(1)
```

Indeed, the terms with $t=0$ cancel the positive and the negative exponents. A constant term is left only in variant S, for $l\ne i$, and there exactly one term with $t\ge 1$ is set to $`-\mathrm{ct}\,\Phi_{li}=-\mathrm{ct}\,\Phi_{il}`$.

We collect the garbage into vectors $`e_i^t=(e_{li}^t)_l`$. Its total squared norm $`\sum\Vert e_{li}^t\Vert^2`$ is at most $V_e^2$, which we define as $`\sum_{l,i}\sum_{0<a<L}(j_{li,a}+1)^2/4`$, plus $k^2(L\sum\omega_g)^2/2$ in variant S.

### The protocol

**Keys.** There are three independent commitment keys: $A$ for the columns, $A'$ for the garbage and $B$ for the tags. They are matrices over $\mathbb{Z}[X]/(f)$ with moduli $q$, $q'$ and $q''$, where $q''>24$ is a prime congruent to 5 modulo 8. Each has three parts, as in $A=[A_1\mid A_2\mid I]$, of which the first two are uniform, and Module-SIS is meant for matrices of this shape. The first part takes the message. The other two take the randomness that hides it, and together have $n_A$, $`n_{A'}`$ or $n_B$ columns. For $A$ and $A'$ we call that randomness a *blinder*, and its rows *blinder rows*. These are kept reduced modulo $f$. All other rows are *unreduced rows*.

Neither party may choose the keys, since binding protects the verifier and hiding protects the prover. Written out, $A$ takes [52 or 54 MB](../../code/recursion/unreduced-lattice-folds/sizes.out) at the two sizes below, so an implementation expands the keys from a public seed. Suppose that the seed is fixed in advance, and that the expansion is a random oracle separate from the one for challenges. Then a reduction can write its Module-SIS or Module-LWE instance into that oracle at the start, and no bound changes. Otherwise both problems have to be assumed hard for the expanded matrices.

Let $`\mathcal{D}_{\sigma}`$ be the discrete Gaussian with weight $e^{-x^2/2\sigma^2}$ on each integer coefficient; every width $\sigma$ is at least 4. We write $`\mathrm{Adv}_A`$ for the Module-LWE advantage in telling $[A_2\mid I]s$ from uniform, where $`s\sim\mathcal{D}_{\sigma_A}`$. We define $`\mathrm{Adv}_{A'}`$ likewise, and $`\mathrm{Adv}_B`$ for secrets whose coefficients are differences of two uniform bits.

**Tags.** The randomness of a tag lives in the column itself, where the test for bits covers it. Selector $j$ owns $8n_B$ auxiliary rows $`r_{h,e}`$ and $`r'_{h,e}`$, for $1\le h\le n_B$ and $`0\le e<4`$, with $`J=\sum_{a<256}X^a`$. This *tag randomness* consists of uniform bits, and is the same at the two ends of a wire. A tag is $`B\hat{\pi}_jw`$, where

```math
\hat{\pi}_jw=\Big(\pi_jw,\ \big(\textstyle\sum_eX^{256e}(r_{h,e}-r'_{h,e})\big)_h\Big).
```

**Digits.** The mask has its own cross term with each column. That term is too long, and its coefficients are too large, to be committed as it is, so we cut it into $n_0=\lceil(2L+\kappa-2+2\ell)/L\rceil$ pieces of $n_1$ digits in base $2^{\delta}$. With $o=L+\kappa-2+\ell$, the $\mathcal{S}$-linear map

```math
\mathsf{gad}(e)=\sum_{j<n_0,\ h<n_1}2^{\delta h}X^{jL-o}e_{j,h}
```

puts the digits back together. Say that $\Psi\in\mathcal{S}$ is *in range* if its exponents lie in $[-o,L-1+\ell]$ and its coefficients are at most $2^{\delta n_1-1}$ in absolute value. Repeated rounding writes every such $\Psi$ as $\mathsf{gad}(e)$, where $`e\in\mathcal{P}_L^{n_0n_1}`$ has coefficients of absolute value at most $2^{\delta-1}$. These *digit rows* are committed together with the column's own *data rows*.

**The challenge** is a pair $(c,n)$, all of whose parts are independent. For each column it holds a polynomial $c_i\sim\chi$ and a uniform integer vector $n_i\in[-2^{b-1},2^{b-1})^{\rho}$, where $b\rho\ge 138$. We regard $n$ as the $\rho\times k$ matrix $`(n_{ui})`$.

**One attempt** goes as follows. The prover hides its responses by rejection sampling, so an attempt may abort. The widths of the masks, the norm bounds and the *admissible* challenges are set in the next subsection.

Each fold has a mask. The mask $y=(y_1,y_2,y_3)$ hides the fold of the columns, and its three parts cover the data rows, the digit rows and the blinder rows. The masks $y^{\prime t}$ and $Y_u^t$, for $0\le t\le\theta$ and $1\le u\le\rho$, hide the polynomial and integer folds of the garbage. We write $y_l^{\prime t}$ for the $l$-th of the $k$ unreduced rows of $y^{\prime t}$, and likewise $z_l^{\prime t}$ for that row of the response $z^{\prime t}$.

1. Draw the tag randomness, and compute the filler and the garbage terms. For each column $i$, draw blinders $`s_i\sim\mathcal{D}_{\sigma_A}`$ and $`s_i^{\prime t}\sim\mathcal{D}_{\sigma_{A'}}`$. Draw Gaussian masks whose unreduced rows lie in three *windows*: $`\mathcal{P}_{L+\kappa-1}`$ for $y$, $`\mathcal{P}_{L+\kappa-2}`$ for the $y^{\prime t}$, and $`\mathcal{P}_{L-1}`$ for the $Y_u^t$. Treat the mask as column 0, with $x_0=Uy_1$ and $J_0=0$. Its cross term with column $i$ is $`\Psi_i=\Phi_{0i}+\sum_t(X^{1-a_t(i)}y_i^{\prime t})^\ast`$, whose exponents lie in $[-o,L-1+\ell]$. Abort if some $\Psi_i$ is out of range. Otherwise compute digits $`e_{0i}`$ with $`\mathsf{gad}(e_{0i})=-\Psi_i`$.

2. Send the first message $m_1$. It holds the commitments $`t_i=A(w_i,e_{0i};s_i)`$ and $t_i^{\prime t}=A'(e_i^t;s_i^{\prime t})$, and the tags $`\tau_{ji}=B\hat{\pi}_jw_i`$. It also holds the *mask images*, which are $t_0=Ay$, $t_0^{\prime t}=A'y^{\prime t}$, $t_u^{\prime\prime t}=A'Y_u^t$, $`\tau_{j0}=B\hat{\pi}_jy_1`$ and $`G=\Phi_{00}+\mathsf{gad}\,y_2+(\mathsf{gad}\,y_2)^\ast`$.

3. Receive $(c,n)$, and abort unless it is admissible. Compute the responses below and apply rejection sampling. Abort if it rejects, or if a response exceeds its norm bound. Otherwise send them.

The responses are the polynomial folds of the columns and of the garbage, and the integer fold of the garbage:

```math
z=(z_1,z_2,z_3)=y+\sum_ic_i(w_i,e_{0i};s_i),
```

```math
z^{\prime t}=y^{\prime t}+\sum_ic_iX^{a_t(i)}(e_i^t;s_i^{\prime t}),\qquad Z_u^t=Y_u^t+\sum_in_{ui}(e_i^t;s_i^{\prime t}).
```

**Check.** Let $J_i^I$ be the first $m$ rows of $J_i$, and center the data rows as $`\tilde{z}_1=z_1-\sum c_iJ_i^I/2`$. The verifier accepts if all of the following hold.

- The responses are integral, and their unreduced rows lie in the three windows of step 1.
- They are short: $`\Vert(\tilde{z}_1,z_2,z_3)\Vert\le\beta`$, $\Vert z^{\prime t}\Vert\le\beta'$ and $\Vert Z_u^t\Vert\le\beta''$.
- They open the folded commitments: $Az=t_0+\sum c_it_i$, $A'z^{\prime t}=t_0^{\prime t}+\sum c_iX^{a_t(i)}t_i^{\prime t}$ and $`A'Z_u^t=t_u^{\prime\prime t}+\sum n_{ui}t_i^{\prime t}`$.
- The tags satisfy $`B\hat{\pi}_jz_1=\tau_{j0}+\sum c_i\tau_{ji}`$, and the two tags of each wire are equal.
- With $x=Uz_1+\sum c_iu_i$, $J=\sum c_iJ_i$ and $`H=\mathsf{gad}\,z_2+\sum_{t,l}c_l^\ast X^{1-a_t(l)}z_l^{\prime t}`$, the garbage cancels the form:

```math
\Phi(x,J;x,J)+H+H^\ast+\sum_{l,i\ge 1}c_l^\ast c_iD_{li}=G.\qquad(2)
```

Equation (2) is checked in $\mathcal{S}$, with no reduction modulo $q$ or $f$.

**The non-interactive form** takes the challenge from a random oracle. It is the entry named by the parameters, the keys, the statement, all of $m_1$ and a fresh 256-bit salt, and its coordinates are independent. The prover redraws the salt until the challenge is admissible, and starts a new attempt after any other abort. The proof lists the salt and the challenge, and omits the mask images, since the equations of Check determine them.

### Widths and rejection sampling

A mask must be much wider than the sum that it hides. We divide the responses into five *blocks*. In block $j$, the number $V_j$ is our bound on the norm of that sum, and the mask has width $\sigma_j=11V_j$.

| Block $j$ | Responses | $V_j^2$ |
| --- | --- | --- |
| 1 | the data rows $z_1$ | $F\sum_i\Vert J_i^I\Vert^2/4$ |
| 2 | the digit rows $z_2$ | $Fkn_0n_1L4^{\delta-1}$ |
| 3 | the blinder rows $z_3$ | $h_1\sigma_A^2$ |
| 4 | all the $z^{\prime t}$ | $`FV_e^2+h_2\sigma_{A'}^2`$ |
| 5 | all the $Z_u^t$ | $`F_nV_e^2+h_3\sigma_{A'}^2`$ |

The public numbers $F$ and $F_n$ limit how far a challenge can stretch any vector, while $h_1,h_2,h_3$ are tail bounds for its effect on the Gaussian blinders. Put $\gamma(\zeta)=\sum_i|c_i(\zeta)|^2$ and, for a list $\lambda$ of numbers, $\mathsf{h}(\lambda)=\sum\lambda_j+2(92\sum\lambda_j^2)^{1/2}+184\max\lambda_j$. A challenge is *admissible* if:

- $`\max_{\zeta}\gamma(\zeta)\le F`$ and $\Vert nn^{\top}\Vert\le F_n$;
- $\mathsf{h}\le h_1$ for the list of the $\gamma(\zeta)$, each repeated $n_A$ times;
- $\mathsf{h}\le h_2$ for the same values, each repeated $`(\theta+1)n_{A'}`$ times;
- $\mathsf{h}\le h_3$ for the eigenvalues of $nn^{\top}$, each repeated $`(\theta+1)n_{A'}d`$ times.

We write $`p_{\mathrm{ad}}`$ for the probability that a challenge is admissible.

One rejection test serves all five blocks. Let $`\tilde{z}_j`$ be block $j$ of the responses, with block 1 centered as above, and let $v_j$ be $`\tilde{z}_j`$ minus its mask. The prover continues with probability $\min(1,e^{\Lambda}/16)$, where

```math
\Lambda=\sum_j\frac{\Vert\tilde{z}_j-v_j\Vert^2-\Vert\tilde{z}_j\Vert^2}{2\sigma_j^2}.
```

The square of each norm bound $\beta$, $\beta'$ and $\beta''$ is 1.1 times the sum of $\sigma_j^2$ over the coefficients of the vector that it bounds.

Last, there must be enough digits for the $\Psi_i$ to be in range almost always. We require $2^{\delta n_1-1}\ge 15(\sigma_1^2V_U^2+(\theta+1)\sigma_4^2)^{1/2}$. Here $V_U$ bounds $`\Vert(\sum_gU_{gr}^\ast\omega_g\xi_g)_r\Vert`$ for every $\xi$ that is $\pm 1$ on the support of one $J_i$ and 0 elsewhere. The largest spectral norm on the circle of the rows of $U$ where some $J_i$ is nonzero, times the largest $`\Vert(\omega_gJ_{ig})_g\Vert`$, will do.

### The theorem

**Theorem 1 (exact extraction in three moves).** Assume that the moduli satisfy

```math
\beta_A=8T\beta<q,\qquad\beta_{A'}=2^{b+1}\beta'+4T\beta''<q',\qquad\beta_B=(m_{\pi}L+4n_Bd)^{1/2}<q''.
```

Put $\eta=\varepsilon+2^{-b\rho}+k\nu$, which is at most $2^{-135}$ for any $k\le 2^{128}$.

(a) *Extraction.* Take any prover that is accepted with probability $p$. In $k+5$ expected runs, and with probability at least $p-\eta$, an extractor outputs either a witness or a solution of $\mathrm{MSIS}(A,\beta_A)$, $`\mathrm{MSIS}(A',\beta_{A'})`$ or $\mathrm{MSIS}(B,\beta_B)$.

(b) *Completeness and simulation.* Let the verifier be honest. Suppose that $kn_0L\le 2^{22}$ and $`(\theta+1)(\rho+1)<128`$, that each block and each vector whose norm is checked has at least 4,096 coefficients, and that together they have at most $2^{40}$. Then for every witness, an attempt that does not abort is always accepted. The probability of not aborting is within a factor $1\pm 2^{-130}$ of a number $`p_0\ge 0.98\,p_{\mathrm{ad}}/16`$ that does not depend on the witness. The transcript of such an attempt can be simulated from the statement, efficiently apart from a factor $`1/p_{\mathrm{ad}}`$ in the expected time, with distinguishing advantage at most

```math
2^{-129}+k\,\mathrm{Adv}_A+k(\theta+1)\,\mathrm{Adv}_{A'}+n_{\tau}\,\mathrm{Adv}_B,
```

where $`n_{\tau}`$ is the number of distinct tags. We do not simulate interactive attempts that abort.

(c) *Fiat–Shamir.* In the classical random-oracle model, let the prover make $Q$ queries and choose the statement, within a fixed shape. Then (a) holds with error $(Q+1)\eta$ and $1+(k+4)(Q+1)$ expected runs. One proof made with fresh randomness can be simulated by programming one entry of the oracle, within the bound of (b) plus $2(Q+p_0^{-1})p_0^{-1}2^{-255}$.

(d) *Circuits.* Let $`n_{\ast}=N^{O(1)}`$ bound $n_A$, $`n_{A'}`$ and $n_B$. The satisfiability of any circuit of $N$ NAND gates can be written as a statement for which variant S has proofs of $`O(n_{\ast}\sqrt{N}\log^2N)`$ bits, with moduli of $O(\log N)$ bits. Apart from the commitments, the tags and their randomness, the prover performs $\tilde{O}(N^{3/2})$ operations and the verifier $\tilde{O}(N)$.

In (c), every run repeats the prover's $Q$ queries, so Module-SIS must resist time about $(k+4)Q^2$. A small $\eta$ therefore does not by itself give security against $2^{128}$ queries. Suppose that $Q$ also bounds the time of one run, and that an algorithm solves one of the three Module-SIS instances with probability at most its expected time over $2^{186}$. That is the classical core-SVP cost at block size 638, which the keys below reach. Then the bound on extraction [reaches $1/2$](../../code/recursion/unreduced-lattice-folds/sizes.out) near $Q=2^{91}$ for $k=7$ and $Q=2^{90}$ for $k=42$, the two sizes below.

To simulate $n_p$ proofs under the same keys, replace them one at a time, and make the rest from their witnesses. This multiplies the bound on simulation by $n_p$. The entries that the other proofs name count in $Q$, and their time is charged to the Module-LWE attackers. So $2^{64}$ proofs turn the $2^{-129}$ into $2^{-65}$.

### Proof of (a) and of extraction in (c)

The extractor first finds a view of every column. If all the views meet their claims, it is nearly done. If one does not, we show that a prover who stays true to that view can answer only a negligible share of the challenges. So further rewinding catches the prover departing from the view, and that gives a Module-SIS solution.

Fix the first message $m_1$, over which we average at the end. Every trial uses fresh randomness for the prover after $m_1$.

**Stage 1: the views.** Run the prover once. If it is accepted, then for each $i$ apply Retry to the line that redraws only $c_i$, and fail if $c_i$ repeats. By Lemma A.1, with $c_i$ as the label, this takes $k$ further runs and has error $k\nu$. For column $i$, let $\bar{c}\ne 0$ be the difference of the two challenges and $v$ the difference of the two responses $z$, so that $Av=\bar{c}t_i$. The view $W_i$ is $v/\bar{c}$ on the unreduced rows, a vector over $\mathbb{Q}(X)$, and we write $W_i^1$ for its data rows.

Suppose that every $W_i^1$ lies in $`\mathcal{P}_L^m`$ and meets its claim. Only the wires remain to be checked. Since $q''\equiv 5\pmod 8$, its order modulo 2048 is 512, and so $f$ has two irreducible factors of degree 512 modulo $q''$. The polynomial $\bar{c}$ has degree below 336 and coefficients of absolute value at most $`24<q''`$, so it is a unit modulo $(q'',f)$. We can therefore cancel it from $`\bar{c}B\hat{\pi}_jW_i^1=B\hat{\pi}_jv=\bar{c}\tau_{ji}`$, and the views open the tags exactly. All their cells are bits. So if a wire fails, the difference of its two ends is a nonzero vector in the kernel of $B$, of norm at most $\beta_B$. If no wire fails, the views are a witness.

Otherwise, let $i$ be the first column for which $W_i^1$ lies outside $`\mathcal{P}_L^m`$ or fails its claim.

**Stage 2: the garbage of column $i$.** Run the prover on fresh challenges until it is accepted. Then apply Retry to the line that redraws only $n_i$, and fail if $n_i$ repeats. This stage is entered with probability at most $p$, and its first accepted run is a run conditioned on an event of probability $p$, independently of the past. The two factors cancel, so the bounds of Lemma A.1 hold unconditionally: the stage takes 2 runs and has error $2^{-b\rho}$.

The two values of $n_i$ differ in some coordinate $u$, by an integer $\bar{n}$ with $`0<|\bar{n}|<2^b`$. The differences $v^{\prime\prime t}$ of the responses $Z_u^t$ satisfy $A'v^{\prime\prime t}=\bar{n}t_i^{\prime t}$. Let $E^t$ be $v^{\prime\prime t}/\bar{n}$ on the unreduced rows. Its denominator is an integer, so it lies in $\mathbb{Q}[X]^k$.

**Stage 3: a departure from the views.** Do the same again, now redrawing only $c_i$. This takes 2 more runs, for $k+5$ in all. Label an accepted trial with $c_i=c$ by what is left of its unreduced rows after the share of column $i$ is removed:

```math
\lambda=\Big(z-cW_i,\ \big(z^{\prime t}-cX^{a_t(i)}E^t\big)_t\Big).
```

A prover who stays true to $W_i$ and the $E^t$ always gives the same label. Suppose that the two accepted trials, $(c,z,z')$ and $(\hat{c},\hat{z},\hat{z}')$, have different labels. Then one of the vectors

```math
\bar{c}(z-\hat{z})-(c-\hat{c})v,\qquad\bar{n}(z^{\prime t}-\hat{z}^{\prime t})-(c-\hat{c})X^{a_t(i)}v^{\prime\prime t}
```

is nonzero on the unreduced rows. Those rows have degree at most $`L+2\kappa-3<d`$, so it is still nonzero modulo $f$. The first vector lies in the kernel of $A$. Centering its two differences contributes $\bar{c}(c-\hat{c})J_i^I/2$ twice, with opposite signs, so its norm is at most $2\cdot 2T\cdot 2\beta=\beta_A$. The second lies in the kernel of $A'$, and has norm at most $`2^b\cdot 2\beta'+2T\cdot 2\beta''=\beta_{A'}`$. The extractor outputs whichever is nonzero.

**Equal labels are rare.** It remains to show that the accepted trials with any one label have mass at most $\varepsilon$. Lemma A.1 then bounds the probability of equal labels by $\varepsilon$, and the three errors add up to $\eta$.

Put $x_i=UW_i^1+u_i$, define $`\Phi_{ii}`$ from it, and let $E_i^t$ be entry $i$ of $E^t$. The amount by which the views fail equation (1) is

```math
\Delta=\Phi_{ii}+D_{ii}+\sum_t\big(XE_i^t+(XE_i^t)^\ast\big).
```

(i) Suppose that some entry of $W_i^1$, say in row $r$, is $\alpha/\alpha'$ in lowest terms in $\mathbb{Z}[X]$, where $\alpha'$ has an irreducible factor $g\ne\pm X$ with no root on the circle. Equal labels give $`\alpha'(z_r-\hat{z}_r)=(c-\hat{c})\alpha`$, so $g$ divides $c-\hat{c}$. The challenges with one label thus lie in one class modulo $g$, whose mass is at most $\varepsilon$ by Corollary B.3.

(ii) Suppose that $\Delta\ne 0$. Equation (2) reads only unreduced rows, and on these the label makes $z$ and the $z^{\prime t}$ affine functions of $c$. Substitute them. The pair $(x,J)$ is a fixed pair plus $c(x_i,J_i)$. In $H$, both $`\mathsf{gad}\,z_2`$ and the terms with $l\ne i$ are affine in $c$, while the term with $l=i$ in family $t$ is a fixed multiple of $c^\ast$ plus $cc^\ast XE_i^t$. So (2) takes the form $\Delta cc^\ast+\mathsf{b}c+\mathsf{b}^\ast c^\ast+\mathsf{a}=0$, where the line and the label fix $\mathsf{a}$ and $\mathsf{b}$. By Lemma B.4, its solutions have mass at most $`\varepsilon_S<\varepsilon`$.

(iii) Suppose that neither holds. Since $\Delta=0$ and the $E_i^t$ are polynomials, $`\Phi_{ii}`$ is a Laurent polynomial over $\mathbb{Q}$ with constant term 0. The entries of $W_i^1$ are the first $m$ rows of $x_i$, so Lemma B.5(a) puts them in $\mathcal{S}$, and with them all of $x_i$. Lemma B.5(b) then says that the claim of column $i$ holds, which on those first rows puts $W_i^1$ in $`\mathcal{P}_L^m`$. This contradicts the choice of $i$, and (a) is proved.

**With a random oracle.** Fix an entry $\mathsf{e}$ and the rest of the table. Let $`\mathsf{P}_{\mathsf{e}}`$ put its challenge into $\mathsf{e}$, run the prover, and fail unless the output is an accepted proof that names $\mathsf{e}$. The name fixes the statement and $m_1$, so $`\mathsf{P}_{\mathsf{e}}`$ is an interactive prover, and the content of $\mathsf{e}$ is a fresh challenge for it.

The extractor runs the prover once, and continues as above on $`\mathsf{P}_{\mathsf{e}}`$ for the entry that the proof names. Given the rest of the table, each $\mathsf{e}$ costs error $\eta$ and $k+4$ further runs, and it costs nothing if no challenge makes $`\mathsf{P}_{\mathsf{e}}`$ succeed. By Lemma A.2, at most $Q+1$ entries are possible. Summing over $\mathsf{e}$ gives the extraction in (c). ∎

[Lean](../../lean/recursion/unreduced-lattice-folds/LaurentPositivity.lean) checks three algebraic steps of this proof: that a short nonzero vector of low degree stays nonzero modulo $(q,f)$ (`cross_nonzero`), the congruence in case (i) (`one_class`), and case (iii), with the $E_i^t$ summed into one polynomial (`form_vanishing_integral_bits`).

### Proof of (b) and of simulation in (c)

This is the usual argument for Gaussian rejection sampling, with one twist. The sum hidden in block 2 is not fixed in advance, because the digits $`e_{0i}`$ are computed from the masks of blocks 1 and 4. That does no harm, since the dependence runs only one way. We need one tail bound, for a linear image of a vector with Gaussian tails.

**Lemma C.1 ([Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842)).** Let $x$ be a random real vector with $`\mathbb{E}\,e^{\langle\vartheta,x\rangle}\le Ce^{\Vert\vartheta\Vert^2/2}`$ for all $\vartheta$. For a real matrix $M$, let $MM^{\top}$ have eigenvalues $\lambda_j$, and put $\alpha^2=\sum\lambda_j^2$ and $\mu=\max\lambda_j$. Then for every $r>0$,

```math
\Pr\Big[\Vert Mx\Vert^2>\sum\lambda_j+2\alpha r+2\mu r^2\Big]\le Ce^{-r^2}.
```

*Proof.* Let $\mathsf{g}$ be a standard normal vector. For $`0<\iota<1/(2\mu)`$,

```math
\mathbb{E}\,e^{\iota\Vert Mx\Vert^2}=\mathbb{E}\,e^{\sqrt{2\iota}\langle M^{\top}\mathsf{g},x\rangle}\le C\prod(1-2\iota\lambda_j)^{-1/2}\le Ce^{\iota\sum\lambda_j+\iota^2\alpha^2/(1-2\iota\mu)}.
```

Markov's inequality at $\iota=r/(\alpha+2\mu r)$ gives the exponent $-r^2$. ∎

Our Gaussians meet the hypothesis, even on the shifted lattice where the centered block 1 lies. By Poisson summation, the sum of $e^{-x^2/2\sigma^2}$ over any shift of $\mathbb{Z}$ is $\sigma\sqrt{2\pi}(1\pm 3e^{-2\pi^2\sigma^2})$. So the normalizing sums over all shifts agree within a factor $C=1+2^{-400}$, and completing the square gives the hypothesis for $x/\sigma$.

**Completeness.** The windows and the linear checks hold by construction, and the prover has checked the norms. For equation (2), expand its left side in the $c_i$. The coefficient of $c_l^\ast c_i$ is zero by (1). That of $c_i$ is $`\Psi_i+\mathsf{gad}\,e_{0i}=0`$, and that of $c_i^\ast$ is its conjugate. What remains is $G$.

**Rejection sampling.** Fix the witness with its auxiliary rows, the blinders and an admissible challenge. For the analysis, set $`e_{0i}=0`$ when $\Psi_i$ is out of range. Then $v_1$, $v_3$, $v_4$ and $v_5$ are constants, while $`v_2=\sum c_ie_{0i}`$ is a function of $y_1$ and the $y^{\prime t}$, and hence of $`\tilde{z}_1`$ and $`\tilde{z}_4`$. So masks and responses are in bijection, and before the test a response has mass proportional to $`\prod_je^{-\Vert\tilde{z}_j-v_j\Vert^2/2\sigma_j^2}`$.

We would like the responses to be centered Gaussians instead. Let $\mathcal{I}$ be the ideal measure $`\prod_je^{-\Vert\tilde{z}_j\Vert^2/2\sigma_j^2}`$, with the same normalization, restricted to responses that pass the norm checks. The rejection test is designed so that each response is sent with probability at most $\mathcal{I}/16$, with equality unless $e^{\Lambda}>16$ or some $\Psi_i$ is out of range. The shortfall has three sources.

(i) *A hidden sum is too long.* By Cauchy–Schwarz at each root of $f$, an admissible polynomial fold multiplies the total squared norm of what it folds by at most $F$. The integer fold multiplies it by at most $F_n$. This bounds the unreduced rows of all the $v_j$, for every witness. The blinder rows are linear images of the blinders, and the three lists in the definition of admissibility are their eigenvalues $\lambda_j$. So by Lemma C.1 with $r^2=92$, all $\Vert v_j\Vert\le V_j$ except with probability $3Ce^{-92}$ over the blinders.

(ii) *The ratio exceeds 16.* If all $\Vert v_j\Vert\le V_j=\sigma_j/11$, then $`\Lambda\le\frac{5}{242}-\sum_j\langle\tilde{z}_j,v_j\rangle/\sigma_j^2`$. Under the centered Gaussians, integrate block 2 first, with the others held fixed so that $v_2$ is constant. This gives $`\mathbb{E}\,e^{-\iota\sum\langle\tilde{z}_j,v_j\rangle/\sigma_j^2}\le Ce^{5\iota^2/242}`$. So $\Lambda>\ln 16$ has mass at most $`Ce^{-12.1(\ln 16-5/242)^2}<2^{-132.1}`$ under $\mathcal{I}$.

(iii) *A cross term is out of range.* Since $`\Phi_{0i}=\sum_ry_{1r}^\ast\sum_gU_{gr}^\ast\omega_g(2x_{ig}-J_{ig})`$, each coefficient of $\Psi_i$ is a linear form in the masks, with the tails of a Gaussian of variance at most $\sigma_1^2V_U^2+(\theta+1)\sigma_4^2$. The range allows 15 standard deviations, and there are at most $2^{22}$ coefficients. So some $\Psi_i$ is out of range with probability at most $`2^{23}e^{-112.5}<2^{-139.2}`$ over the masks. This bounds the shortfall too, because $\mathcal{I}/16$ is at most the mass of the masks wherever $e^{\Lambda}\le 16$.

In all, the shortfall is below $`(3Ce^{-92}+2^{-132.1})/16+2^{-139.2}<2^{-130.4}/16`$. To compare this with the mass of $\mathcal{I}$, apply Lemma C.1 to each norm check, with $r=3$, $\mu\le\sum\lambda_j/4096$ and $\alpha^2\le\mu\sum\lambda_j$. Centered Gaussians fail it with probability at most $Ce^{-9}$, and there are at most 128 checks, so $\mathcal{I}$ has mass at least 0.98. That mass depends only on the challenge, and $p_0$ is $`p_{\mathrm{ad}}/16`$ times its mean over admissible challenges.

**Simulation.** The transcript of a completed attempt is therefore within statistical distance $2^{-129}$ of one made backward. First draw an admissible challenge and centered Gaussian responses, redrawing both until the norm checks hold. These are independent of the witness, the tag randomness and the blinders. Then compute the $`e_{0i}`$ from the witness and the unreduced rows of $z_1$ and the $z^{\prime t}$, compute the commitments and the tags, and solve the equations of Check for the mask images.

Each blinder is now used only in its own commitment. So a sequence of Module-LWE hybrids makes all the $t_i$ uniform, and then all the $t_i^{\prime t}$. After that, each tag's randomness is used only in that tag's value, and further hybrids make the tags uniform, subject to being equal across wires. Nothing of the witness remains, which proves (b).

**With a random oracle.** The honest prover names at most $2/p_0$ entries in expectation, each with a fresh salt. The extra term in (c) bounds the probability that a salt repeats, that it was queried before, or that an unpublished one is queried later. Otherwise all the challenges are fresh and nobody else reads the unpublished entries, so the simulator need only program the entry of the proof. ∎

### Proof of (d)

Gates are local, and easy to check. The difficulty is that a circuit connects arbitrary cells, whereas $U$ can only shift and add whole rows, in the same way for every column. So we route the connections through a Beneš network. Its shape is fixed and goes into $U$, and the settings of its switches go into the $J_i$.

**Gates.** Let $L=256$ and all $\omega_g=1$. Take $m_0$ rows of bits $V$, in four equal groups. Three of the groups hold the gates' first inputs, second inputs and outputs, and the fourth is unused. Let $k$ and $m_0$ be powers of two within a factor 2 of each other, so that there are $2^K=km_0L=O(N)$ cells. A cell has a $K$-bit address, made of its column, row and exponent.

For each triple of input and output rows, one further row of $x_i$ computes $\alpha+\alpha'+2\alpha''-2$, using $u_i=-2\cdot\mathbf{1}$. Giving it $J=\mathbf{1}$ checks the gates. A cell is fixed to 0 by setting its coefficient of $J$ to 0, and to 1 by fixing its negation. The circuit's connections then say that $V$ is unchanged by a certain permutation of the cells, which has one cycle for each set of cells that must be equal.

**Routing.** Every permutation of $`\{0,1\}^K`$ is a product of $2K-1$ stages on the address bits $1,\ldots,K,\ldots,1$, where a stage swaps some of the pairs that differ only in its bit. To see this for $K>1$, pair the addresses along bit 1, and join the source pair of each item to its target pair. This bipartite multigraph is 2-regular, so its edges have a proper coloring with two colors. The first stage sets bit 1 of each item to its color, induction routes the two halves side by side, and the last stage sets bit 1 to its target.

**Stages.** Let $`V_0=V_{2K-1}=V`$, with new rows of bits $V_s$ in between. Stage $s$ first splits $`V_{s-1}`$ into rows $g^0$, $g^+$ and $g^-$. Their $J$ are the indicators of the cells that stay, of the swapped cells whose address bit is 0, and of those whose bit is 1. These supports form a partition, so the linear equation $`V_{s-1}=g^0+g^++g^-`$ forces each piece to be a restriction of $`V_{s-1}`$. A second equation moves the pieces.

- For the bit of weight $2^e$ in the exponent, it is $V_s=g^0+X^{2^e}g^++X^{-2^e}g^-$. So $\ell=128$.
- For a bit of the row, each row of $V_s-g^0$ must equal the partner row of $g^++g^-$.
- For a bit of the column, we merge $g^+$ and $g^-$ into one piece $g^1$, add rows of bits $g'$, and require $V_s=g^0+g'$. One selector picks out $g^1$ and another $g'$, and a wire joins the $g^1$ of each column to the $g'$ of its partner.

The witnesses of this statement restrict to satisfying assignments, and every satisfying assignment extends to a witness.

**Size.** There are $O(\log k)$ selectors, and $m$ and $m'$ are $`O((m_0+n_{\ast})\log N)`$. Leave out the offsets, and take $F=kT^2$ and the other bounds at their worst case, so that $`p_{\mathrm{ad}}=1`$. All widths and norms are then polynomial in $N$, and $n_1=O(\log N)$. (Beyond the ranges in (b), the least width 4, the 15 standard deviations and the factor 1.1 in the norm bounds grow at most as $\sqrt{\log N}$.) The proof has $O(k\log k)$ commitments and tags of at most $`n_{\ast}d`$ residues each, and its responses have $`O(m+\theta\rho(k+n_{\ast}))`$ rows of at most $d$ coefficients. Every residue and coefficient takes $O(\log N)$ bits, and $k$ and $m_0$ are $O(\sqrt{N})$, which gives the size.

For the times, set aside the tag randomness. That leaves $O(m_0\log N)$ rows, for each of which the prover's $`\Phi_{li}`$ take $k^2$ products and the verifier's $J$ takes $k$. ∎

The error here is the fixed $\eta$. For error $2^{-\lambda}$, take $\kappa$ from Corollary B.3, and let $d$, $T$, $\rho$, $q''$ and the constants in the tail bounds be polynomial in $\lambda$. The proofs are unchanged.

### Sizes

We size variant F. Its filler adds $O(k^2\log N)$ cells to a column, so the best $k$ is about $N^{1/3}$ and proofs take $\tilde{O}(N^{2/3})$ bits.

**The statement.** Take chains of BLAKE3 calls, $`h_{n+1}=\mathrm{BLAKE3}(h_n\Vert s_n)`$, with $h_0=0$, secret 32-byte strings $s_n$ and a public last value. A chain of $L-1$ calls needs no general routing. Call $n$ sits at exponent $n$, so that a row holds one bit of every call, and each of the seven rounds is a column.

- An xor takes one cell, or two where its output goes on a wire. If $t$ and $\alpha+\alpha'-2t$ are bits, then $t=\alpha\alpha'$ and the second is the xor, which later rows of $U$ use as a linear form.
- A sum of two or three words takes 33 or 34 cells, for the result and the carry, and one row with $J=0$ whose coefficients go up to $2^{33}$. This is where exact extraction pays. The equation holds over the integers, so there is no chain of carries. A row with $J=0$ in every column adds nothing to $V_U$ or $V_e$, whatever its coefficients.
- A column also holds the round's input state and its 16 message words. Two selectors of $`m_{\pi}=1{,}024`$ rows pass the state and the permuted message to the next round. Two more pass the call's output, multiplied by $X$, from the last round to the message of the first. So $\ell=1$, and a chain has seven wires.
- The calls take the exponents $0,\ldots,L-2$. At exponent $L-1$ every $J_i$ is 0, except on the 256 rows that hold the shifted output. In the last round those are 0 there too, and $u_i$ supplies the public last value. In the first round the rows of the input state have $J=0$ at every exponent, and $u_i$ supplies the initial state.

[A script](../../code/recursion/unreduced-lattice-folds/blake3_layout.py) builds $U$, the $u_i$ and the $J_i$, and [tests them](../../code/recursion/unreduced-lattice-folds/blake3_layout.out) on a chain of 256 calls. A column has 3,888 rows before the auxiliary ones, which makes 27,216 cells per call. $U$ has 768 further rows that test bits and 544 that test zeros, and $\Vert U\Vert^2\le 30$ on the rows where $J$ can be 1.

**Dropping low bits.** One standard saving applies. The prover writes $t_i=t_i^{\mathrm{hi}}+t_i^{\mathrm{lo}}$, sends only the high bits, and subtracts $\sum c_it_i^{\mathrm{lo}}$ from the rows of $z$ that meet the identity block of $A$. It does the same for $A'$. Theorem 1(a) still holds, with the norm bounds checked on the new responses. The prover aborts if these checks fail, which lowers $p_0$ unless the bounds are slightly enlarged. The new transcript is a function of the old one, so simulation carries over, with its bound divided by the probability of passing the new checks. That probability is independent of the witness, up to the same Module-LWE terms.

**The sizes.** We choose $b=23$, $\rho=6$, $\sigma_A=16$ and the shapes of the keys in the second table. [Another script](../../code/recursion/unreduced-lattice-folds/sizes.py) then derives the moduli and [the sizes](../../code/recursion/unreduced-lattice-folds/sizes.out) from the protocol's formulas, with the responses coded at their entropy.

| | One chain of 256 calls | Six chains of 342 calls |
| --- | --- | --- |
| $k$; $m$; $L$ | 7; 3,973; 257 | 42; 4,015; 343 |
| Commitments and tags | 281 kB | 1,860 kB |
| Fold of the columns, $z$ | 6,486 kB | 8,334 kB |
| Polynomial fold of the garbage, $z'$ | 53 kB | 190 kB |
| Integer fold of the garbage, $Z$ | 378 kB | 976 kB |
| **Proof**, with its challenge and salt | **7,199 kB** | **11,364 kB** |
| The 3,888 rows of each column, at one bit per cell | 874 kB | 7,001 kB |

Eight times as many calls give a proof only 1.6 times as long, but at both sizes the proof is longer than the columns themselves. A statement of fewer calls saves nothing in this layout, since $L\ge 256$.

The next table gives the keys, with a figure for each statement. Its last two columns give [the block size](../../code/recursion/unreduced-lattice-folds/sizes.out) that BKZ lattice reduction needs to solve each problem, by the core-SVP estimate, against 638 for SIS and 624 for LWE in ML-DSA-65. The moduli $q$ and $q'$ have the fewest bits that exceed their norm bounds and reach 638, and $q''$ is the least prime congruent to 5 modulo 8 that exceeds $\beta_B$. The tags can use a tiny modulus because $\beta_B$ is tiny: by the time the extractor looks at them, it holds exact bits. Their noise is of the kind that [Lu et al.](https://eprint.iacr.org/2018/1009) use in the encryption scheme LAC.

| Key | Rows | Columns for randomness | Modulus | BKZ block size, Module-SIS | BKZ block size, Module-LWE |
| --- | --- | --- | --- | --- | --- |
| $A$ | 2 | 5 | $2^{51}$; $2^{52}$ | 641; 638 | 841; 817 |
| $A'$ | 4 | 7 | $2^{71}$; $2^{81}$ | 651; 640 | 924; 758 |
| $B$ | 1 | 2 | 541; 613 | 1,470; 1,424 | 1,017; 1,000 |

The blinders for the garbage have width $`\sigma_{A'}=2^{19}`$ or $2^{21}$, which is about the root mean square that $V_e$ allows a coefficient of the garbage. With $F=214(k+3.3\sqrt{k}+3)$ and the script's $F_n$, about four sampled challenges in five are admissible.

**Work.** An attempt of the non-interactive prover succeeds with probability about $1/16$, so it needs about 16 on average and 48 at the 95th percentile. Each attempt draws [2.5 or 3.4 million](../../code/recursion/unreduced-lattice-folds/sizes.out) Gaussian coefficients for its masks and blinders. A sampler within statistical distance $\delta_0$ on each coefficient therefore adds about $`2^{26}\delta_0`$ to the bound on simulation in (c), which matches the $2^{-129}$ at $\delta_0=2^{-155}$.

The $`\Phi_{li}`$ take $k(k+1)/2$ products of polynomials for each row on which $J$ can be 1. The rows of the witness are summed once, and only those of the tag randomness and the filler again in each attempt. Committing to the rows of the witness and computing their share of the tags takes under $3k$ products per row of a column, also once. Each attempt takes $k$ products per row for the $\Psi_i$, as many for the fold, and about four for the mask images.

The verifier recomputes the mask images at about the same cost as the prover. It also needs the offsets, which are rounded pair by pair, and so take $k(k+1)/2$ products for each distinct row of $(J_1,\ldots,J_k)$. This statement has four or seven such rows that are not zero, but a general circuit has about as many as it has rows.

### Seeded randomness and cloned provers

A mask must never meet two challenges. If it does, the data rows of the two responses differ by $`\sum(c_i-\hat{c}_i)w_i`$, which gives away exact linear equations in the witness. In the interactive form the verifier picks the challenge, so the prover needs fresh masks for every challenge that it answers.

In the non-interactive form, the danger is a prover that is cloned or rolled back after drawing its masks, since each copy may go on with a different salt. For that form, three rules prevent the leak.

1. One secret, the *root*, fixes all of the prover's randomness: the tag randomness, masks, blinders, salts and rejection tests. Either the root is drawn fresh once the input is fixed, or it is derived from a collision-resistant hash of the whole input, by a pseudorandom function keyed with the prover's seed. The whole input is every parameter (with the widths, bounds, moduli and variant), the keys, the statement, the witness, and identifiers of the encoding, the samplers and the build. Fresh randomness, where available, can be mixed into it.
2. The salt is the first one that gives an admissible challenge. This rule can be dropped if an inadmissible challenge instead starts a new attempt with new masks, which takes about $`16/p_{\mathrm{ad}}`$ attempts.
3. The samplers and the tests for admissibility, rejection and norms are exact, or reproducible bit for bit. Otherwise two runs on one root could disagree on the salt or on one block. Admissibility as defined above bounds real numbers, namely the values $\gamma(\zeta)$ at complex roots and the eigenvalues of $nn^{\top}$, so an implementation has to fix an exact or reproducible test for it.

With a derived root, equal inputs then give the identical proof, and distinct inputs give roots that look independent.

Theorem 1(c) is stated for fresh randomness. Expanding a root, fresh or derived, adds the advantage against the expansion. For a random oracle and a root of 256 bits this is $`Q\,2^{-256}`$ per proof, below the term for the salt. With 128 bits it would exceed the $2^{-129}$ of (b). Deriving the root also adds the advantages against the hash and the pseudorandom function, whose key must look uniform given the statement and the witness.

### Related proofs, and what is open

The closest relative of Theorem 1 is the argument of [Baum et al.](https://eprint.iacr.org/2018/560), which already has square-root size under SIS. It proves an arithmetic circuit in $O(\sqrt{N\lambda\log^3N})$ bits, with nine moves and a quasi-linear prover. Our integer fold is their amortized proof, with $b$-bit challenges in place of bits. If $`n_{\ast}=O(\log N)`$, variant S reaches the same exponent in three moves, with a slower prover. Could integer folds alone do this, using about $\lambda$ of them in place of one longer fold?

Other routes give much shorter proofs. [Kilian](https://doi.org/10.1145/129712.129782)'s argument also has one challenge, and has polylogarithmic size from any collision-resistant hash, though it answers with openings of a Merkle tree rather than a linear response; [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) analyze it against quantum provers. With many rounds under Module-SIS, the LaBRADOR proof of [Beullens and Seiler](https://eprint.iacr.org/2022/1341) takes 58 kB for $2^{20}$ constraints, and [Biasioli et al.](https://eprint.iacr.org/2026/1289) report about 110 kB with zero knowledge. As for the garbage, [Wang](https://eprint.iacr.org/2026/2011) cuts the cross terms of a fold from about $k^2$ to $k$, using correlated challenges in a field.

Theorem 1 gives extraction and simulation separately, and extraction from a prover who has seen simulated proofs is open. So is a shorter name for the challenge, which is now the whole first message. A ledger would rather keep only a 32-byte digest of it, and let a later proof check the rest. Theorem 1 of [the page on trees of lattice folds](release-then-fold-extraction.md) extracts in a setting of that kind, for another protocol.

## D. An exact merge over the integers (Theorem 2)

The garbage of section C grows with the square of the number of columns. Can one fold of a thousand columns give exact integers without it, if we allow more rounds and give up hiding? That is the position of an aggregator, which receives commitments together with their openings, and merges them into one.

The idea is to arrange that the denominator $\bar{c}$ of a view has coefficients in $`\{0,\pm 1\}`$. Its leading coefficient is then $\pm 1$, so long division by it stays within the integers. For example,

```math
\frac{X+5}{X-1}=1+\frac{6}{X-1}.
```

This view fails to be a polynomial because its remainder is 6 and not 0. Read modulo 2 or 3 it would pass for one, but modulo any other prime it is still a fraction. In general the remainder has at most a few hundred bits in each coefficient, so only a few large primes can divide it. A view that is not an integer polynomial is almost surely still a fraction modulo a random large prime $p$.

So once the commitments are fixed, the verifier picks $p$ and asks for a random linear combination of all the rows modulo $p$, written out as a polynomial. If some view is a fraction, the true combination is almost surely a fraction too, and the prover has to lie. Evaluating at a random point turns the lie into a false claim about one column, and the fold holds the prover to that claim. The same combination also finishes a sumcheck, which tests the columns' equations modulo $p$.

### Commitments and certificates

Let $L=232$, $\kappa=141$ and $T=26$. Let $f\in\mathbb{Z}[X]$ be monic of degree at least $L+2\kappa-2=512$, and take a bound $`\beta<2^{23}`$ and a modulus $q>8T\beta$. The key $A$ is a uniform matrix over $`\mathbb{Z}_q[X]/(f)`$ with $m$ columns. The reduction works for all such $f$ and $q$. Our instance is $f=X^{512}+1$, for which the problem is Module-SIS as [Langlois and Stehlé](https://eprint.iacr.org/2012/090) define it.

Write $`\mathbb{Z}[X]_{<n}`$ for the polynomials of degree below $n$, and $\mathrm{op}(c)$ for the largest $|c(\zeta)|$ over the roots $\zeta$ of $X^{512}+1$. If $`\deg cv<512`$, Parseval's identity gives $|cv|\le\mathrm{op}(c)|v|$. Call a polynomial *ternary* if it is nonzero, has degree at most 140, and has coefficients in $`\{0,\pm 1\}`$.

What rewinding yields for a commitment $C$ is a *certificate*: a ternary $\bar{c}$ with $\mathrm{op}(\bar{c})\le 2T$, and a vector $`v\in\mathbb{Z}[X]_{<372}^m`$ with $|v|\le 2\beta$, such that $Av=\bar{c}C$ modulo $(q,f)$. Its view is $W=v/\bar{c}\in\mathbb{Q}(X)^m$. An honest $C=Ax$ has the certificate $(1,x)$.

**Lemma D.1 (binding and long division).** (a) Two certificates for one commitment with different views give a solution of $\mathrm{MSIS}(A,8T\beta)$.

(b) In a certificate, each entry of $v$ is $\bar{c}h+\varrho$, where $h,\varrho\in\mathbb{Z}[X]$ have coefficients below $2^{395}$ in absolute value and $`\deg\varrho<\deg\bar{c}`$. Call the coefficients of $\varrho$, and those of $h$ at degree $L$ or more, the *residuals*. Over $\mathbb{Q}$ or $`\mathbb{F}_p`$, that entry of $W$ is a polynomial of degree below $L$ exactly if all its residuals vanish in that field, and it then equals $h$. If they vanish in $\mathbb{Z}$, the coefficients of $h$ are below $2^{255}$.

*Proof.* (a) The integer vector $\bar{c}'v-\bar{c}v'$ is nonzero and has degree at most 511, so it is already reduced modulo $f$. Its norm is at most $`2\cdot 2T\cdot 2\beta<q`$, and $A$ maps it to $\bar{c}'\bar{c}C-\bar{c}\bar{c}'C=0$.

(b) A step of long division subtracts the top coefficient times a shift of $\pm\bar{c}$. So it at most doubles the largest coefficient, which starts below $2^{24}$, and step $i$ gives a coefficient of $h$ below $2^{23+i}$. If $\deg\bar{c}=0$, then $h=\pm v$. Otherwise there are at most 371 steps, of which at most $L$ are nontrivial if $`\deg h<L`$. Since $\bar{c}$ keeps its degree modulo $p$, the uniqueness of division in $\mathbb{Q}[X]$ or $`\mathbb{F}_p[X]`$ gives the equivalence. ∎

[Lean](../../lean/recursion/unreduced-lattice-folds/TernaryDivision.lean) proves part (b) for general degrees and bounds: the division (`exists_div`), the growth of the coefficients (`growth`) and the equivalence (`reading_iff`, `reading_eq`). Part (a) is proved only here.

### The relation

A statement consists of commitments $C_1,\ldots,C_N$ and $n_e$ equations in the cells of their views $W_1,\ldots,W_N$. The cell $u=(j,i,l)$, for $j\le N$, $i\le m$ and $`l<L`$, is coefficient $l$ of row $i$ of $W_j$, and we write $W_u$ for its value. Equation $e$ is

```math
\sum_u\big(a_{e,u}W_u^2+b_{e,u}W_u\big)=g_e
```

over $\mathbb{Z}$. Its coefficients are public integers with $`2^{510}\sum_u|a_{e,u}|+2^{255}\sum_u|b_{e,u}|+|g_e|<2^{1042}`$. A witness is a certificate for each $C_j$, such that the views lie in $`\mathbb{Z}[X]_{<L}^m`$ and satisfy all the equations.

These diagonal equations can say a good deal. The single equation $\sum W_u(W_u-1)=0$ makes any set of cells bits, since no term is negative. A bound on a norm becomes an equation, with the slack held in bits. A product comes from $2xy=w^2-x^2-y^2$, with a cell $w=x+y$. And a congruence takes further cells for the digits of its quotient, which need no range check.

By Lemma D.1(a), a commitment binds its view. The view need not be an opening in the usual sense, because $AW_j=C_j$ requires canceling $\bar{c}$ modulo $(q,f)$. That is possible, for instance, if $q$ is prime and every irreducible factor of $f$ modulo $q$ has degree above 140.

### The protocol

Index the cells by the cube $`\{0,1\}^{\nu}`$, where $\nu=\lceil\log_2N\rceil+\lceil\log_2m\rceil+8$, and index the equations by $\ell=\lceil\log_2n_e\rceil$ bits. Extend every table by zeros. A tilde denotes a table's multilinear extension modulo $p$, whose value at $r$ is the sum of the entries $i$ with weights $\mathrm{eq}(r,i)=\prod_k(r_ki_k+(1-r_k)(1-i_k))$.

The prover holds columns $`x_j\in\mathbb{Z}[X]_{<L}^m`$ with $C_j=Ax_j$, and $x$ is the table of all their cells.

1. **Choose the prime.** The verifier sends a uniform prime $p\in[2^{149},2^{150})$ and a uniform $`\gamma\in\mathbb{F}_p^{\ell}`$. The equations are batched into one, with coefficients $(a,b,g)=\sum_e\mathrm{eq}(\gamma,e)(a_e,b_e,g_e)\bmod p$.

2. **Run a sumcheck** for the claim that $\Xi=\tilde{a}\tilde{x}^2+\tilde{b}\tilde{x}$ sums to $g^{(0)}=g$ over the cube. In round $k\le\nu$, the prover sends a polynomial $\psi_k$ of degree at most 3. The verifier checks that $\psi_k(0)+\psi_k(1)=g^{(k-1)}$, sends a uniform $`\theta_k\in\mathbb{F}_p`$, and sets $g^{(k)}=\psi_k(\theta_k)$. Split the final point as $\theta=(s,r,t)$, for the column, the row and the exponent. For a column $w$, write $`\mathsf{r}\cdot w=\sum_{i\le m}\mathrm{eq}(r,i)w_i`$.

3. **Combine all the rows.** The prover sends $`S=\sum_j\mathrm{eq}(s,j)\,\mathsf{r}\cdot x_j\in\mathbb{F}_p[X]_{<L}`$. From its coefficients the verifier computes $`E=\sum_{l<L}\mathrm{eq}(t,l)S_l`$, which should be $\tilde{x}(\theta)$, and checks that $\tilde{a}(\theta)E^2+\tilde{b}(\theta)E=g^{(\nu)}$. It then sends a uniform $`\xi\in\mathbb{F}_{p^3}`$.

4. **Evaluate each column.** The prover sends $y_j=\mathsf{r}\cdot x_j(\xi)$ for every $j$, and the verifier checks that $`\sum_{j\le N}\mathrm{eq}(s,j)y_j=S(\xi)`$. For each column it then sends signs $`\sigma_j\in\{\pm 1\}^{\kappa}`$ and bits $`\mathsf{b}_j\in\{0,1\}^{\kappa}`$, which define $`c_j=\sum_n\sigma_{j,n}\mathsf{b}_{j,n}X^n`$. The pairs $`(\sigma_j,\mathsf{b}_j)`$ are independent, and uniform among those that pass the exact test $\mathrm{op}(c_j)\le T$. The fraction of pairs that pass is $`\pi_{\mathrm{op}}`$, which is at least 0.78 by Lemma B.6.

5. **Fold.** The prover outputs $z=\sum_jc_jx_j$, unreduced.

A run is *accepted* if all the checks pass and $z$ satisfies the *output relation*:

```math
z\in\mathbb{Z}[X]_{<372}^m,\qquad|z|\le\beta,\qquad Az=\sum_jc_jC_j\bmod(q,f),\qquad\mathsf{r}\cdot z(\xi)=\sum_jc_j(\xi)y_j.
```

Two of these choices serve the extractor. Because a challenge comes as signs and bits, the extractor can keep the signs and redraw only the bits, and then two different challenges have a ternary difference. And because $\xi$ comes from a field of at least $2^{447}$ elements, it almost surely misses the roots of all ternary polynomials at once, so every view has a value there.

In the *non-interactive form*, each challenge is the entry of a random oracle named by all the parameters, the whole statement, and all earlier messages and challenges. The names in steps 1 and 4 also hold a nonce, so that the prover can try again if $p$ is composite or $z$ is too long. The entry of step 1 holds a uniform odd integer $p$ in the range, 72 uniform Miller–Rabin bases and $\gamma$, and the verifier rejects unless $p$ passes the test to all of those bases.

**Lemma D.2 (completeness).** Suppose that the $x_j$ satisfy the equations, and that $`\beta^2\ge(141/\pi_{\mathrm{op}})\sum_j|x_j|^2`$. Then $|z|\le\beta$ with probability at least $1/2$ over the last challenge, and all the other conditions for acceptance always hold.

*Proof.* The other conditions are identities. The distribution of $c_j$ is invariant under negation, so the cross terms vanish in expectation, and $\mathbb{E}|z|^2$ is the average over $\zeta$ of $\sum_j\mathbb{E}|c_j(\zeta)|^2|x_j(\zeta)|^2$. Without the filter $\mathbb{E}|c_j(\zeta)|^2=\kappa/2$, and the filter multiplies this by at most $`1/\pi_{\mathrm{op}}`$. Now apply Markov's inequality. ∎

### Extraction

We first make precise that a bad table forces a lie. For this lemma the certificates are fixed before the run begins.

**Lemma D.3 (bad challenges).** Fix certificates $`(\bar{c}_j,v_j)`$ for all $j\le N$ that are not a witness. Then each challenge of steps 1 to 3 has a set of *bad* values, determined by the certificates and the transcript before it, with the following property. If no challenge is bad and the checks pass, then no ternary polynomial vanishes at $\xi$, and $y_j\ne\mathsf{r}\cdot W_j(\xi)$ for some $j$. The bad sets have mass at most:

- $`\varepsilon_1=6\cdot 2^{-142.2}+\ell\,2^{-149}`$ in step 1, or $`\varepsilon'_1=6\cdot 2^{-148}+2^{-144}+\ell\,2^{-149}`$ in the non-interactive form;
- $3\cdot 2^{-149}$ in each round of step 2;
- $`\varepsilon_{\xi}=(140\cdot 3^{141}+140N+231)\,2^{-447}`$ in step 3.

*Proof.* Either some residual is nonzero (case 1), or the views are integer polynomials of degree below $L$ and some equation fails (case 2). Let $\Delta$ be the first nonzero residual, or the amount by which the first failing equation is off. By Lemma D.1(b), $`0<|\Delta|<2^{1042}<2^{7\cdot 149}`$, so at most 6 primes in the range divide $\Delta$, and these are bad. The range holds more than $2^{142.2}$ primes, by the bounds of [Rosser and Schoenfeld](https://doi.org/10.1215/ijm/1255631807). In the non-interactive form, $p$ is one of $2^{148}$ odd integers, and a composite that passes the Miller–Rabin test is also bad, which adds at most $4^{-72}$.

Now let $p$ be a good prime, and let $`R=\sum_j\mathrm{eq}(s,j)\,\mathsf{r}\cdot W_j\in\mathbb{F}_p(X)`$ be the true combination of the rows. We show that $S\ne R$.

In case 1, some entry of some view is nonzero in the vector space $`\mathbb{F}_p(X)/\mathbb{F}_p[X]_{<L}`$. So the class of $R$ in that space is a nonzero multilinear function of $(s,r)$. Fixing one variable of such a function gives $(1-\theta_k)M_0+\theta_kM_1$, with $M_0$ and $M_1$ not both zero. This vanishes for at most one $\theta_k$, which is bad. So $R$ is not a polynomial of degree below $L$, and $S\ne R$.

In case 2, the batched equation is off by a nonzero multilinear polynomial in $\gamma$. Its zeros, of density at most $\ell/p$, are bad. For any other $\gamma$, the claim $g^{(0)}$ is false for the table $W$. If $g^{(k-1)}$ is false, then $\psi_k$ differs from the true cubic, and the at most 3 points where they agree are bad. So $g^{(\nu)}\ne\Xi(\theta)$. The check of step 3 then gives $E\ne\tilde{W}(\theta)=\sum_l\mathrm{eq}(t,l)R_l$, and again $S\ne R$.

Finally, call $\xi$ bad if it is a root of a ternary polynomial, or of $`(S-R)\prod_j\bar{c}_j`$, which is a nonzero polynomial of degree at most $140N+231$. For any other $\xi$ we have $S(\xi)\ne R(\xi)$, so the check of step 4 forces a false $y_j$. ∎

[Lean](../../lean/recursion/unreduced-lattice-folds/TernaryDivision.lean) proves that certificates which are not a witness read as one modulo at most 6 primes of the range (`six_primes`), and counts the points $\xi$ at which $S$ meets $R$ (`false_reading_points`). The steps on $\gamma$, the sumcheck and the roots of ternary polynomials, and Theorem 2 itself, are proved only here.

**Theorem 2 (exact merge).** Put $`\mu=2^{-141}/\pi_{\mathrm{op}}`$.

(a) Take any statement, and any prover that is accepted with probability $\mathrm{acc}$. In $N+3$ expected runs, an extractor outputs a witness or a solution of $\mathrm{MSIS}(A,8T\beta)$ with probability at least

```math
\mathrm{acc}-(N+1)\mu-\varepsilon_1-3\nu\,2^{-149}-\varepsilon_{\xi}.
```

(b) In the non-interactive form, let a classical prover make $Q$ queries and choose the statement, with $N$, $\nu$ and $\ell$ as upper bounds. Then the same holds for the statement of its first run, in $1+(N+2)(Q+1)$ expected runs and with error

```math
(N+1)(Q+1)\mu+(Q+\nu+2)\max(\varepsilon'_1,\varepsilon_{\xi}).
```

For $N=1024$, $m\le 2^{11}$ and $\ell\le 32$, the error is below $2^{-130.6}$ in (a), and below $(Q+1)2^{-130.6}$ in (b).

*Proof.* (a) As in Theorem 1, the extractor finds a view of every column and, if the views are not a witness, catches the prover departing from them. Fix the prover's randomness, over which we average at the end.

To *fork* column $j$ of an accepted run, apply Retry to the line that redraws only $`\mathsf{b}_j`$, uniformly in the set $P(\sigma_j)$ of bit strings that pass the filter with the signs $\sigma_j$. Label a trial by $`\mathsf{b}_j`$, so that a label has mass at most $1/|P(\sigma_j)|$. Signs $\sigma$ occur with probability $`|P(\sigma)|/(2^{282}\pi_{\mathrm{op}})`$, so the mean of that bound is at most $`2^{141}/(2^{282}\pi_{\mathrm{op}})=\mu`$. The same count shows that a redraw takes at most $`1/\pi_{\mathrm{op}}`$ tests of the filter on average.

By Lemma A.1, averaged over the rest of the challenges, a fork costs one more run and repeats $`\mathsf{b}_j`$ with probability at most $\mu$. This holds even if $j$ depends on the transcript before the last challenge. If $`\mathsf{b}_j`$ does not repeat, then $`(\bar{c},v)=(c_j-c'_j,z-z')`$ is a certificate for $C_j$, with $\bar{c}$ ternary because the signs agree. The output relation also gives $\mathsf{r}\cdot v(\xi)=\bar{c}(\xi)y_j$.

**Stage 1: the views.** Run the prover once and, if it is accepted, fork every column. This takes $N+1$ runs and has error $N\mu$. If the certificates are a witness, output them.

**Stage 2: a departure from the views.** Otherwise, run the whole protocol on fresh challenges until it is accepted. This stage is entered with probability at most $\mathrm{acc}$. So by Lemma A.1 it costs one run, and for each value of the certificates, we may bound what follows as though this run were a single unconditioned one. Lemma D.3 bounds the probability of a bad challenge. If there is none, take the first $j$ with $y_j\ne\mathsf{r}\cdot W_j(\xi)$ and fork it, at one more run and error $\mu$.

The new certificate $(\bar{c}',v')$ has $\bar{c}'(\xi)\ne 0$. If its view were $W_j$, we would have $`\bar{c}'v_j=\bar{c}_jv'`$ over $\mathbb{Z}$, and evaluating at $\xi$ would make $y_j$ true. So the views differ, and Lemma D.1(a) gives a Module-SIS solution.

(b) A fork now redraws $`\mathsf{b}_j`$ inside the proof's last entry, and a trial succeeds if it gives an accepted proof whose last entry has the same name. Call an entry *possible*, as in Lemma A.2, if some content makes it the prover's last. At most $Q+1$ entries are possible, and being possible does not depend on the entry's content, and so not on $\sigma_j$. Each fork of stage 1 therefore costs $Q+1$ runs and error $(Q+1)\mu$.

In stage 2, a block consists of all the entries under one statement. The extractor redraws the block of its statement until the prover again gives an accepted proof of that statement, which costs $Q+1$ runs. Fix a statement, the table outside its block and the certificates, and consider one trial. An entry's name fixes its bad set, and each entry of the block is fresh when the prover or the verifier first reads it. So the probability of a bad challenge is at most the largest mass of a bad set, times the expected number of reads in the block. The last fork costs at most the expected number of possible entries in the block, both in runs and in units of $\mu$. Neither count depends on the certificates, and summed over all statements they are at most $Q+\nu+2$ and $Q+1$. ∎

One consequence is a commitment to integers that can be read at a modulus chosen afterward.

**Corollary D.4 (reading a commitment at any modulus).** After $C_1,\ldots,C_N$ are fixed, choose a modulus $n'\le 2^{700}$, weights $w_u\in[0,n')$ on at most $2^{29}$ cells, and a value $E'\in[0,n')$. Let the prover commit to base-64 digits $k_0,\ldots,k_6$ in one more column, and run the protocol for the equation

```math
\sum_uw_uW_u-n'\sum_i64^ik_i=E'.
```

A witness from Theorem 2 is then an integer table $W$, bound to the commitments by Lemma D.1(a), with entries below $2^{255}$ and $\sum_uw_uW_u\equiv E'\pmod{n'}$. If the claim is true and $`\sum_u|x_u|<2^{40}`$, the protocol is complete as in Lemma D.2, with the new column included.

*Proof.* The equation's coefficients sum to less than $2^{738}$ in absolute value, which is within the relation's bound, and seven centered digits hold the quotient. ∎

### What the merge costs

Take 1,024 columns of 262,000 cells, and suppose that the cells have mean square at most 420, as uniform values from $-35$ to $35$ do. Then $8T\beta=2^{29.8}$. A key with three rows and $q\approx 2^{36}$ has BKZ block size 659 by the core-SVP estimate, against 638 for ML-DSA-65, and a commitment takes 6.9 kB. Beside the commitments, the messages are small: 1.6 kB for the sumcheck, 4.4 kB for $S$ and 56 bytes for each $y_j$. There are $\nu+3=32$ challenges, and finding the prime takes 52 nonces on average. [The script for section C](../../code/recursion/unreduced-lattice-folds/sizes.py) also gives these sizes, the block size and the terms of the error.

In the non-interactive form, the extractor takes expected time about $2^{10}Q\tau$ for a prover of time $\tau$. If the advantage against this key is that time over its classical core-SVP cost of $2^{192.4}$, it adds $`Q\tau\,2^{-182.4}`$ to the error of Theorem 2(b). This term [is the larger](../../code/recursion/unreduced-lattice-folds/sizes.out) once $\tau$ passes $2^{52}$, and reaches $1/2$ at $Q=\tau=2^{90.7}$.

[A program](../../code/recursion/unreduced-lattice-folds/integer_fold.c) computes the fold of step 5 at this size in exact integer arithmetic on cells of seven bits, using neither $q$ nor $A$. It [takes 0.25 s](../../code/recursion/unreduced-lattice-folds/integer_fold_times.out) on one core of a Xeon Platinum 8375C, or 0.93 ns per cell. Steps 2 to 4 take about ten multiplications modulo $p$ for each cell, nine of them in the sumcheck, and we estimate that they outweigh the fold.

The gain is one merge for claims over any moduli, rather than speed. A row of $z$ has 372 coefficients where a row of a column has 232, and a final proof of the output relation would pay for them. There are further costs.

- The cells for quotients must be sent or recomputed.
- Products of wide numbers take many cells, since cells are small and only their squares appear. Write 256-bit numbers in 46 centered digits of base 48, whose sums have mean square about 385. The schoolbook product then takes a cell for each of the 2,116 pairs of digits, so a column holds about 120 such products.
- The verifier reads every $C_j$ and $y_j$, runs $`N/\pi_{\mathrm{op}}`$ exact tests of the filter, and takes time linear in the equations' coefficients unless they have tensor form.
- Since one false input would spoil the whole merge, the aggregator must check each input before admitting it, modulo a private prime and with a bound on its quotients.

If $z$ is simply sent, the whole proof has $O(N+m)$ ring elements, which at best is the square root of the table's size. We leave open a short final proof of the output relation, merging the outputs again, and naming the challenges by hashes of the messages.

### Related work on proofs over the integers

The random prime is the fingerprinting of [Campanelli and Hall-Andersen](https://eprint.iacr.org/2024/1548), who use it to build arguments over the integers with exact extraction. The closest lattice work is that of [Osadnik and Seiler](https://eprint.iacr.org/2026/2103). They show that a lattice commitment binds a rational opening over a number field, so that differences of challenges need not be units modulo $q$, and they read that opening at another modulus. [Baum et al.](https://eprint.iacr.org/2018/560) and [Fenzi, Knabenhans, Nguyen and Pham](https://eprint.iacr.org/2024/1964) extract exact integers under SIS, using about $\lambda$ folds with binary or ternary integer challenges. Theorem 2 gets integrality from one fold under Module-SIS, with no range proof, projection or lookup.

Among other commitments for integer arithmetic, Zinc ([Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316)) and Zinc+ ([Abdugafarov et al.](https://eprint.iacr.org/2026/855)) extract rational numbers and restore integrality with a lookup. So do [Shirzad, Sridhar, Papadopoulos and Papamanthou](https://eprint.iacr.org/2026/347), who start from any polynomial commitment and reach logarithmic size. Two recent schemes achieve more than Corollary D.4 as stand-alone commitments. [Chen, Xia, Nguyen and Bünz](https://eprint.iacr.org/2026/1635) get exact extraction from any polynomial commitment with range checks, and [Bloemen et al.](https://eprint.iacr.org/2026/2141) implement an exact hash-based scheme, with example proofs of 76 kB and of under 150 kB.

## E. The plain syndrome hash is collapsing under LPN (Theorem 3)

One of the simplest hash functions with a security reduction encodes its input $u$ as a binary word $e$ of low weight, and outputs the syndrome $He$ for a random matrix $H$. [Yu et al.](https://eprint.iacr.org/2017/1260) (Construction 3.1) and [Brakerski, Lyubashevsky, Vaikuntanathan and Wichs](https://eprint.iacr.org/2018/279) (equation 11) prove it collision resistant under LPN. Is it also collapsing? [Zhandry](https://eprint.iacr.org/2022/678) compiles it into a collapsing hash, and leaves the question open for the plain one (Remark 2). We give a reduction for the plain hash, and compute its loss exactly.

### The idea

Take a superposition of inputs that all have the same syndrome, and multiply each term by $(-1)^{\langle v,e\rangle}$. If $v$ is uniform and hidden from the attacker, these random signs have the same effect as measuring the input. If instead $v=s^{\top}H$ for some vector $s$, the sign depends only on the syndrome, and nothing changes. So an attacker who can tell whether the input was measured can tell the two kinds of $v$ apart. [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) pair the input with a sample in this spirit, to show that the SIS hash is collapsing under LWE.

The trouble is the noise. An LPN sample is $s^{\top}H$ with each bit flipped with probability $\mu$, and the flips act as a partial measurement. Think of the state as a density matrix, with an entry for each pair of inputs $(u,u')$. A measurement erases the entries off the diagonal. The noise only shrinks them, and it shrinks them unevenly, by more when the two words are far apart. The attacker would see neither the original state nor the measured one, and might have no advantage at all.

We cannot undo the shrinking, but we can even it out. Suppose that a word has $w$ blocks, each with a single 1. In each block where the two words differ, the noise multiplies their entry by $\theta=(1-2\mu)^2$. Now let the reduction measure each block with probability $p$, and *flip the attacker's final answer* every time that it does. A flipped answer counts negatively, so each block contributes these factors to an entry.

| | The words agree in the block | They differ |
| --- | --- | --- |
| Signs from an LPN sample | $1$ | $\theta$ |
| Signs from a uniform $v$ | $1$ | $0$ |
| Measuring and flipping | $(1-p)-p$ | $1-p$ |

Choose $p$ so that $1-2p=\theta(1-p)$. With an LPN sample, every entry is then multiplied by the same $(1-2p)^w$. With a uniform $v$, the diagonal is multiplied by that number and the rest is erased. These are the unmeasured and the measured state, both scaled down by one known factor. At $\mu=1/4$, for example, $p=3/7$ and the factor is $7^{-w}$. The proof does the same for words of any shape, with a weak measurement of each position.

### The theorem

Let $`H\in\mathbb{F}_2^{r\times n}`$ have any distribution. Let $\phi$ be an injective, efficiently computable map from a finite set to words $e$ of length $n$ and Hamming weight $|e|\le w$. The hash is $h_H(u)=H\phi(u)$.

In the *collapsing game*, a quantum adversary $\mathcal{A}$ gets $H$ and sends a register that holds inputs $u$, keeping any other registers. The challenger measures $y=h_H(u)$, and in one of two worlds it also measures $u$. Then $\mathcal{A}$ gets $y$ and the register back, and outputs a bit. Its advantage $`\mathrm{Adv}_{\mathrm{col}}(\mathcal{A})`$ is the absolute difference between the two probabilities of a 1.

*Decisional LPN* with noise rate $`0<\mu<1/2`$ asks to tell $(H,s^{\top}H+\eta)$ from $(H,v)$ for a uniform $v$. Here $`s\in\mathbb{F}_2^r`$ has any distribution, and $\eta$ is independent of $(H,s)$ and has independent bits of mean $\mu$.

**Theorem 3 (collapsing from LPN).** Put

```math
\theta=(1-2\mu)^2,\qquad\mathsf{L}=\Big(\frac{2-\theta}{\theta}\Big)^w,\qquad\mathsf{T}=\exp\frac{8\mu w}{1-2\mu}.
```

For every $\mathcal{A}$ there is a quantum distinguisher $\mathcal{B}$ with

```math
\mathrm{Adv}_{\mathrm{col}}(\mathcal{A})=\mathsf{L}\cdot\mathrm{Adv}_{\mathrm{LPN}}(\mathcal{B}),
```

and the loss satisfies $\mathsf{L}\le\mathsf{T}^{1-\mu}$. The distinguisher runs $\mathcal{A}$ once, evaluates $\phi$ and $h_H$ a constant number of times, and applies $O(n)$ further gates, among them $n+1$ controlled rotations. Rotations of precision $\delta$ change its advantage by at most $4(n+1)\delta$.

*Proof.* Put $p=(1-\theta)/(2-\theta)$, so that $1-p=1/(2-\theta)$ and $1-2p=\theta(1-p)=\mathsf{L}^{-1/w}$, which lies in $(0,1)$. On input $(H,v)$, the distinguisher runs $\mathcal{A}$ until it sends its register, measures $y$, and computes $e=\phi(u)$ into a fresh register. It then takes three steps.

(i) It applies the phase $(-1)^{\langle v,e\rangle}$.

(ii) For each position $j$ it takes a fresh qubit, and rotates it to $`\sqrt{1-p}\,|0\rangle+\sqrt{p}\,|1\rangle`$ if $e_j=1$. It measures all these qubits, and keeps the parity $b'$ of the outcomes.

(iii) To make up for words of weight below $w$, it applies a filter that passes with amplitude $(1-2p)^{(w-|e|)/2}\le 1$. If the filter rejects, it outputs a uniform bit.

Otherwise it uncomputes $e$, lets $\mathcal{A}$ finish, and outputs the bit of $\mathcal{A}$ plus $b'$ modulo 2.

Let $\varrho$ be the state after $y$ is measured. Its block $`\varrho_{u,u'}`$, an operator on the adversary's other registers, is nonzero only if $h_H(u)=h_H(u')=y$. Let $\varrho^{\mathrm{m}}$ be its part with $u=u'$, and let $O$ be the $\pm 1$ observable of the adversary's bit. Then $`\mathrm{Adv}_{\mathrm{col}}=\frac{1}{2}|\mathrm{tr}\,O\varrho-\mathrm{tr}\,O\varrho^{\mathrm{m}}|`$, where each trace is averaged over $(H,y)$.

The *bias* of $\mathcal{B}$ is the mean of $(-1)^{\text{output}}$. All three steps are diagonal in $u$, and a uniform bit has bias 0. So the bias is $`\mathrm{tr}\,O\tilde{\varrho}`$, where $`\tilde{\varrho}_{u,u'}=\mathsf{K}(u,u')\varrho_{u,u'}`$ and $\mathsf{K}$ has one factor from each step. Let the words $e$ and $e'$ share $m$ ones and differ in $d$ positions, so that $|e|+|e'|=2m+d$. With the sign $(-1)^{b'}$, step (ii) gives $(1-p)-p$ at each shared one, $\sqrt{1-p}$ at each position where the words differ, and 1 elsewhere. Step (iii) gives $(1-2p)^{w-m-d/2}$. Together they give

```math
(1-2p)^m(1-p)^{d/2}(1-2p)^{w-m-d/2}=\theta^{-d/2}/\mathsf{L}.
```

Suppose that $v=s^{\top}H+\eta$. Then $\langle s^{\top}H,e+e'\rangle=\langle s,y+y\rangle=0$, and $\eta$ is used nowhere else, so step (i) averages to $(1-2\mu)^d=\theta^{d/2}$. Hence $\mathsf{K}=1/\mathsf{L}$ for every pair. If $v$ is uniform, step (i) averages to 0 unless $e=e'$, which means $u=u'$, and there again $\mathsf{K}=1/\mathsf{L}$. So the two biases are $`\mathrm{tr}\,O\varrho/\mathsf{L}`$ and $`\mathrm{tr}\,O\varrho^{\mathrm{m}}/\mathsf{L}`$, which gives the equality.

For the bound on the loss, put $x=2\mu$. We have $-\ln\theta\le 2x/(1-x)$, $\ln(2-\theta)\le 2x$ and $\ln\mathsf{T}=4wx/(1-x)$, so $\ln(\mathsf{T}/\mathsf{L})\ge 2wx^2/(1-x)=\mu\ln\mathsf{T}$. Last, each imprecise rotation moves each of the two probabilities by at most $2\delta$. ∎

[Lean](../../lean/recursion/unreduced-lattice-folds/LpnKernel.lean) checks the identities between real numbers in this proof (`loss_scalar_identities`, `kernel_product_inv_loss`) and the bound on the loss (`loss_exp_bound`). The quantum reduction is not modeled.

### What the loss allows

The theorem bounds the collapsing advantage only where the LPN advantage is below $1/\mathsf{L}$. The number $\mathsf{T}$ lets us compare this with collision resistance, since it is the hardness that Yu et al. assume in their Theorem 3.1: an algorithm of time $\mathsf{T}$ has advantage at most $1/\mathsf{T}$.

**Corollary E.1 (three ranges of noise).** Let $H$ and $s$ be uniform. Assumptions are against quantum algorithms, and times are up to the overhead of $\mathcal{B}$.

(a) If time $\mathsf{T}$ gives LPN advantage at most $1/\mathsf{T}$, then it gives $`\mathrm{Adv}_{\mathrm{col}}\le\mathsf{T}^{-\mu}`$, and at $\mu=1/4$ even $`\mathrm{Adv}_{\mathrm{col}}\le\mathsf{T}^{-0.51}`$. This covers the two settings of Yu et al. with constant noise.

(b) In their setting with $\mu=r^{-1/2}$ and $w=O(r/\log r)$, the bound of (a) tends to 1. A smaller LPN advantage of $\mathsf{T}^{-1-c}$ gives $`\mathrm{Adv}_{\mathrm{col}}\le\mathsf{T}^{-c}`$.

(c) With $\mu=O(\log^2r/r)$ and $w=O(r/\log r)$, as in Theorem 6.1 of Brakerski, Lyubashevsky, Vaikuntanathan and Wichs, the loss is polynomial in $r$. So a negligible LPN advantage gives a negligible $`\mathrm{Adv}_{\mathrm{col}}`$.

*Proof.* Multiply the LPN advantage by $\mathsf{L}\le\mathsf{T}^{1-\mu}\le\mathsf{T}$. At $\mu=1/4$ we have $\mathsf{L}=7^w$ and $\mathsf{T}=\exp(4w)$. In (c), $\ln\mathsf{T}=O(\log r)$. ∎

These are asymptotic results. At $w=128$ the loss is $2^{14.6}$ for $\mu=0.01$, $2^{139}$ for $\mu=0.1$ and $2^{359}$ for $\mu=0.25$. Concrete parameters would need a matrix that compresses and has an LPN advantage below $1/\mathsf{L}$, and we give none.

Theorem 3 also covers a structured $H$ or a non-uniform $s$, and then rests on LPN for those distributions. Long messages can be hashed by a Merkle–Damgård chain, which multiplies the advantage by the number of calls (Theorem 20 of [Unruh](https://eprint.iacr.org/2016/508)). We do not know whether the loss $\mathsf{L}$ is the best possible. Zhandry's question also concerns hashes built from expander graphs, which Theorem 3 does not cover.

## F. One lattice fold against quantum provers (Theorem 4)

How short can the digests in a lattice proof be, if we want to extract a witness from a quantum prover? Their length matters because they stay on chain. An aggregator can replace many wallets' proofs by one *block proof* that they were accepted, but validators still need each proof's digests to derive its challenges.

The extractor has to *fork* the prover: rewind it, change one challenge, and get a second accepted proof. For a prover of time $T$ with $Q$ queries, our forks take on the order of $Q^2$ runs. [Our theorem for four rounds](../quantum-proofs/quantum-lattice-fold-extraction.md) relies on the hash for all of that time, $Q^2T$. The digest is fixed by the first run, and what is left is a search. So the bound for a random function with $s$ output bits lasts until time $2^{s/2}$, as long as the first run stays below $2^{s/3}$, and at $Q=T=2^{64}$ it asks for 384 bits, before constants. Time $QT$ would ask for only 256.

To see why $QT$ is enough, picture the prover that the hash is there to exclude. It holds a superposition of many messages with one digest, and picks one to suit the challenge. When rewound it may well succeed again, but hardly ever with the same message, and we need the same message in order to subtract two responses.

We can expose such a prover without completing a fork. Keep the oracle's answers in superposition, and rewind an accepted prover to a random query. Then ask only whether its challenge looks fresh there, meaning that it is found in the uniform superposition. We call the probability of this the prover's *rate*. For a classical prover, it is just the probability of succeeding again with a new challenge.

Unless the first success was a fluke, the rate is at least about $1/Q^2$, so amplitude amplification detects it in about $Q$ runs. A fork is harder, because it must keep the first proof while it gets a second. Our bound on its probability of success is the square, about $1/Q^4$, and that is why it takes $Q^2$ runs.

If measuring the hash's input ruined the rate, the short test of $Q$ runs would notice, and the hash would not be collapsing. So we may measure first, and fork afterward with the messages held fixed. By then the hash has done its job, and only Module-LWE has to outlast the slow forks.

Lemma F.5 makes this argument. The forks themselves (Lemmas F.4, F.6 and F.7) and the extractor follow the four-round theorem, whose page explains them at more length. They build on the quantum rewinding of [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) and of [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543). In related work, [Cini, Malavolta, Nguyen and Wee](https://eprint.iacr.org/2024/281) rewind quantum provers one coordinate at a time for lattice commitments, and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) extract from hash-based reductions with no rewinding at all.

### Conventions

We never renormalize a state. The *weight* of a vector $v$ is $\Vert v\Vert^2$, so all probabilities are absolute, and a reduction that meets an unwanted outcome outputs 0. An operator is *diagonal in a register* if it commutes with that register's standard-basis projectors, so that it uses the register only as a control. To *measure* a function of some registers is to write its value to a fresh register, a *record*, that is afterward only read. A *test* has an operator $0\le Z\le 1$, and outputs 1 with weight $\langle Z\rangle_v=\langle v|Z|v\rangle$.

Keys are uniform and kept in a classical register, so weights are averages over the keys. The reductions plant LWE samples and trapdoors in the keys, so keys that are expanded from a seed must come from ideal functions, separate from the oracle for the challenges and programmed once before the run. The results are for one set of keys and parameters, which the prover does not choose. Over several sets the bounds add, as in section B.1 of [the four-round page](../quantum-proofs/quantum-lattice-fold-extraction.md).

An advantage "at $t$ runs" is the maximum over the explicit reductions below that run the prover at most $t$ times, which gives it a meaning even for an unkeyed hash. We treat rotations as exact. Letters introduced inside a lemma or proof are local to it, and $\mathrm{e}$ is Euler's number.

### The class of protocols

**The ring.** In this section the fold is reduced in the usual way. We deal with fractions by reading the witness modulo 2, where we can divide, as [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) do in LaBinius, and we use their ring.

Let $\varpi$ be a primitive cube root of unity, so that $\mathcal{R}=\mathbb{Z}[\varpi][X]/(X^{81}-\varpi)$ is the cyclotomic ring of conductor 243. Since 2 has order 162 modulo 243, $\mathbb{K}=\mathcal{R}/2$ is the field with $2^{162}$ elements. We write $\mathrm{red}:\mathcal{R}\to\mathbb{K}$ for the reduction. An element of $\mathbb{K}$ has 81 *symbols* in $`\mathbb{Z}[\varpi]/2=\mathbb{F}_4`$, and its *unit lift* to $\mathcal{R}$ has coefficients in $`\{0,\pm 1,\pm\varpi,\pm\varpi^2\}`$, with random signs.

For $x=\sum x_iX^i$ put $|x|^2=\sum|x_i|^2$, summed over the coordinates of a vector. This is at least the number of nonzero symbols of $`\mathrm{red}\,x`$. By Parseval's identity, it is also the mean of $|x(\zeta)|^2$ over the roots $\zeta$ of $X^{81}=\varpi$. So $|Cx|\le\mathrm{op}(C)|x|$ for a matrix $C$, where $\mathrm{op}(C)$ is the largest spectral norm of $C(\zeta)$.

**The commitment** is $\mathsf{Com}=[A\mid I]$, where $`A\in\mathcal{R}_q^{(n+t)\times m}`$ and $q$ is odd. The top $n$ rows of $A$ form $A_1$, and the $t$ *extra rows* below them form $A_2$. An input splits as $z=(z',z_1,z_2)$, with $m$, $n$ and $t$ coordinates.

**The rounds.** There is a statement $x$, and there are three rounds. In round $r$, a *chain* of keyed maps shortens the prover's message $m_r$ to a value $`\mathsf{p}_r`$. The prover picks a nonce $`\mathsf{n}_r`$, and a hash $h$ gives the digest

```math
d_r=h(\Theta_r),\qquad\Theta_r=(\mathsf{n}_1,\mathsf{p}_1,\ldots,\mathsf{n}_r,\mathsf{p}_r).
```

So each digest covers all the messages so far. Its *full preimage* $M_r$ consists of $\Theta_r$, the messages $m_1,\ldots,m_r$ and all the intermediate strings of their chains.

The round's *point* is $y_r=(r,x,d_1,\ldots,d_r)$, and its challenge is $\rho_r=G(y_r)$ for a random oracle $G$. The hash $h$, the keyed maps and the relation never call $G$. Each $\rho_r$ starts with $g$ *work bits* that must be zero, which an honest prover arranges by grinding its nonce.

**The fold.** The first message contains commitments $U_1,\ldots,U_k$ to $k$ columns. The last contains the commitment $U_0$ to a mask, and claimed values $Y_0,\ldots,Y_k$ of a $\mathbb{K}$-linear map $\mathsf{Ev}$ that is fixed by $(x,m_1,\rho_1,\rho_2)$.

After its work bits, $\rho_3$ holds a seed $\omega_i\in\Omega$ for each column, which we take to be exactly uniform. A fixed map turns it into $`c_i=\mathsf{ch}(\omega_i)\in\mathcal{C}\cup\{\bot\}`$, where the elements of $\mathcal{C}\subset\mathcal{R}$ have $\mathrm{op}\le\gamma$ for some $\gamma\ge 1$. The *class* of a seed is $`\mathrm{red}\,c_i`$, and each class has at most $\mu_0|\Omega|$ seeds.

The prover responds with $z$. The verifier checks that all digests and chains are valid, including the norm bounds inside the chains, that the work bits are zero, and that no $c_i$ is $\bot$. It checks a predicate $\mathsf{Vis}(x,m_1,m_2,m_3,\rho_1,\rho_2)$, which stands for whatever the first two rounds require. Last, it checks that $|(z',z_1)|\le\beta$ and $|z_2|\le\beta_2$, and that

```math
\mathsf{Com}\,z=U_0+\sum_ic_iU_i,\qquad\mathsf{Ev}(\mathrm{red}\,z')=Y_0+\sum_i\mathrm{red}(c_i)Y_i.
```

**Views** are now quotients in $\mathbb{K}$. We call $`W=\mathrm{red}\,\bar{z}'/\mathrm{red}\,\bar{c}\in\mathbb{K}^m`$ a *view* of $U$ if the pair $(\bar{z},\bar{c})$ has the properties that a fork across two classes would give it:

```math
\mathsf{Com}\,\bar{z}=\bar{c}U,\qquad|(\bar{z}',\bar{z}_1)|\le 2\beta,\qquad|\bar{z}_2|\le 2\beta_2,\qquad\mathrm{op}(\bar{c})\le 2\gamma,\qquad\mathrm{red}\,\bar{c}\ne 0.
```

Such a pair need only exist, and nobody has to hold it.

**The round-by-round error.** An efficient predicate says whether $W=(W_1,\ldots,W_k)$ is a *witness* for $(x,m_1)$. We require that any other $W$ can get through the first two rounds only by luck. That is, each non-witness has sets $`\mathrm{Bad}_1(x,M_1,W)`$ and $`\mathrm{Bad}_2(x,M_2,\rho_1,W)`$ such that, if $\mathsf{Vis}$ holds and $`\mathsf{Ev}\,W_i=Y_i`$ for all $i\ge 1$, then $`\rho_1\in\mathrm{Bad}_1`$ or $`\rho_2\in\mathrm{Bad}_2`$. Among the challenges with zero work bits, these sets have densities at most $\varepsilon_1$ and $\varepsilon_2$. The error is $\varepsilon=\varepsilon_1+\varepsilon_2$.

### The prover

The prover $\mathcal{A}$ is a unitary circuit of size $T$, with $Q$ oracle gates at fixed positions. It writes out $x,d_1,d_2,d_3,M_3$ and $z$ for one *target* proof.

We keep the oracle's whole table in a register $H=\bigotimes_yH_y$, in which every *cell* $H_y$ starts in the uniform superposition $|+\rangle$. A gate $O$ adds the queried cell to the answer register, and is diagonal in $H$. Let $`\mathcal{A}_i=\mathsf{U}_{Q-1}O\cdots\mathsf{U}_iO`$ be the part of the prover from gate $i+1$ on, where the $`\mathsf{U}_i`$ do not touch the oracle, and let $`\mathcal{A}_Q=1`$. If $\phi_0$ is the state before the first gate, the final state is $`\phi=\mathcal{A}_0(\phi_0\otimes|+\rangle_H)`$. The operator $`Z^{(i)}=\mathcal{A}_iZ\mathcal{A}_i^{\dagger}`$ rewinds to just before gate $i+1$, applies $Z$ there, and runs forward again.

Let $\Phi$ be any efficient predicate, with which an application selects the proofs that it cares about. The projector $\Pi$ says that the target is accepted and $\Phi$ holds. It reads each $\rho_r$ from $`H_{y_r}`$, and is diagonal in all registers. We write $\Pi_y$ for its restriction to $y_r=y$, and $`\Pi_{y,M}`$ for the further restriction to $M_r=M$. The *accepting state* is $v=\Pi\phi$.

A *run* is one use of $`\sum_i|i\rangle\langle i|\otimes\mathcal{A}_i`$ or its inverse, with one evaluation of the predicates. It takes time about $T$ if $H$ is stored sparsely, as a compressed oracle ([Zhandry](https://eprint.iacr.org/2018/276)), in quantum-addressable memory. We assume such memory.

An aggregator fits this model if its block proof commits with an oracle independent of $G$ and has a straight-line extractor, of the kind that [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) build. Then $\mathcal{A}$ simulates that oracle in its own registers, and uses that extractor to recover the target. Its time counts in $T$, and its error, taken for every key, is added once.

### Three measurements that are hard to notice

We state our assumptions as three games. In each, an adversary sends a classical label and a register. In world 1 the challenger measures the register and hides the result, and in world 0 it does nothing. The adversary gets the register back, and outputs 1 with probability $P_1$ or $P_0$. Its *first stage* ends when it sends the register, and its *second stage* is the rest.

- In the *hash game*, the label is a digest and the register is supported on its preimages under $h$. We ask that $|P_1-P_0|\le\mathrm{Adv}^h$, which is collapsing.
- In the *chain game*, the label is $\Theta_r$ and the register is supported on the valid $M_r$ that contain it. We ask only that $P_1\ge pP_0-\mathrm{Adv}^{\mathrm{D}}$ for a constant $`0<p\le 1`$. So the measurement may be noticed, but it cannot make an event much more than $1/p$ times rarer.
- In the *view game*, the adversary submits at $j$ successive moments. Each label is a commitment $U$, and the register must be supported on views of $U$, for every value of $A$ and whichever earlier registers were measured. We ask that $`|P_1-P_0|\le\mathrm{Adv}_j^{\mathrm{V}}`$.

The chain game reduces to LWE when the keyed maps multiply short vectors by random matrices. As in section E, give each preimage a phase, by its inner product with some vector. If that vector is uniform, the phases act as a measurement. If it is an LWE sample for the same matrix, only its noise tells the preimages apart. [Liu and Zhandry](https://eprint.iacr.org/2019/262) and [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) use LWE samples to the same end.

**Lemma F.1 (phase).** Let $`B\in\mathbb{Z}_{q'}^{n'\times m'}`$ be uniform. Suppose that a label fixes $d$ and a center $u_0\in\mathbb{R}^{m'}$, and that every valid value $u\in\mathbb{Z}^{m'}$ has $Bu=d$ and $`\Vert u-u_0\Vert\le\nu<q'/2`$. Then

```math
P_1\ge pP_0-\mathrm{Adv}_{\mathrm{LWE}},\qquad p=\exp(-4\pi^2\sigma^2\nu^2/q^{\prime 2}).
```

The advantage is that of telling $(B,B^{\top}s+\eta)$ from uniform, where $s$ is uniform or short, and the $\eta_i$ are independent discrete Gaussians with mass proportional to $\exp(-j^2/2\sigma^2)$ at $j$. In a chain of such maps, the constants $p$ multiply and the advantages add.

*Proof.* With $c'=2\pi^2\sigma^2$, Poisson summation gives

```math
\mathbb{E}\,\mathrm{e}^{2\pi i\eta_1\xi}=\mathrm{e}^{-c'\xi^2}\,\frac{\sum_j\mathrm{e}^{-c'j^2}\cosh(2c'j\xi)}{\sum_j\mathrm{e}^{-c'j^2}}\ge\mathrm{e}^{-c'\xi^2}.
```

So the mean phase from the noise, $`D(u)=\mathbb{E}\,\mathrm{e}^{2\pi i\langle\eta,u-u_0\rangle/q'}`$, is at least $\sqrt{p}$ on valid values. Given $(B,b')$, the reduction filters the register with amplitude $\sqrt{p}/D(u)\le 1$, and outputs 0 on rejection. It then applies the phase $\mathrm{e}^{2\pi i\langle b',u\rangle/q'}$ and lets the adversary continue.

Valid values are distinct modulo $q'$, so a uniform $b'$ measures $u$. The filter only scales each branch down, and the output is 1 with probability at most $P_1$. If $b'=B^{\top}s+\eta$, then up to a global factor the phase is a diagonal unitary $`X_{\eta}`$ with mean $D$. The noise is independent of the filtered state $\varrho$, so

```math
\mathbb{E}[X_{\eta}\varrho X_{\eta}^{\dagger}]-D\varrho D=\mathbb{E}[(X_{\eta}-D)\varrho(X_{\eta}-D)^{\dagger}]\ge 0.
```

Since $D\varrho D$ is $p$ times the unfiltered state, the output is now 1 with probability at least $pP_0$. In a chain, insert the measurements one at a time, starting next to the label. Each makes the next label classical. ∎

The proof does not use the distribution of $B$, so it also holds for matrices over a ring, under Module-LWE.

A view need not be short, so the view game calls for another argument, and this is what the extra rows are for. Under Module-LWE, they might as well be an encryption key, under which a commitment determines one linear function of its view. Measuring that function then changes nothing. But under the real key, measuring a random linear function is almost the same as measuring the whole view. [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) similarly use a key that binds a hidden position.

Let $\mathrm{Adv}^{\mathrm{M}}$ be the advantage of telling $(A_1,sA_1+e)$ from uniform, where $s$ and $e$ come from one fixed narrow distribution. This is Module-LWE ([Langlois and Stehlé](https://eprint.iacr.org/2012/090)) in normal form, with rank $n$ and $m$ samples. To plant a linear map $F'\in\mathbb{K}^{o\times m}$, encode it as $F=\Gamma F'$ with a uniform code $\Gamma\in\mathbb{K}^{t\times o}$, and let $f$ be the unit lift of $F$. The *planted key* has

```math
A_2=SA_1+E+2^{-1}f,
```

where $(S,E)$ consists of $t$ independent rows $(s,e)$. Fix a bound $s''$ and an integer $\Delta\ge 1$, and put $N_0=s''\beta+2\beta_2$. The key is *good* if $\mathrm{op}([2E+f\mid-2S])\le s''$, and $\Gamma\xi$ has at least $\Delta$ nonzero symbols for every $\xi\ne 0$. Each such $\Gamma\xi$ is uniform, so the second condition fails with probability at most $`2^{162(o-t)}\sum_{i<\Delta}\binom{81t}{i}3^i`$.

To decrypt a commitment $U=(U^{(1)},U^{(2)})$, one must guess a denominator. Call $(\bar{c},\xi)$ *readable* for $U$ if $\mathrm{op}(\bar{c})\le 2\gamma$, $`\mathrm{red}\,\bar{c}\ne 0`$, and some $\nu\equiv 2\bar{c}(U^{(2)}-SU^{(1)})\pmod q$ has $|\nu|\le 2N_0$ and $`\mathrm{red}\,\nu=\Gamma\xi`$. Its *value* is $`\xi/\mathrm{red}\,\bar{c}`$. All guesses that work give the same value, by an argument from Lemma 3.1 of [Lyubashevsky and Neven](https://eprint.iacr.org/2017/122). The code lets it go through with a modulus that is smaller by a factor $\sqrt{\Delta}$.

**Lemma F.2 (parity planting).** Let $q\sqrt{\Delta}>8\gamma N_0$.

(a) Under a good key, all readable pairs for $U$ have the same value. A view $W$ of $U$, with pair $(\bar{z},\bar{c})$, gives a readable pair $(\bar{c},\xi)$ of value $F'W$.

(b) Take $o=1$ and a uniform $F'$, and let $\delta_1$ be the probability that the key is not good. Then $`\mathrm{Adv}_j^{\mathrm{V}}\le j(2t\,\mathrm{Adv}^{\mathrm{M}}+\delta_1+2^{-162})`$.

*Proof.* (a) Two readable pairs have $\bar{c}'\nu-\bar{c}\nu'=q\kappa$ for some $\kappa\in\mathcal{R}^t$. Then $q|\kappa|\le 8\gamma N_0$, so $`|\kappa|^2<\Delta`$. As $q$ is odd, $`\mathrm{red}\,\kappa=\Gamma(\mathrm{red}(\bar{c}')\xi-\mathrm{red}(\bar{c})\xi')`$. This codeword has fewer than $\Delta$ nonzero symbols, so the two values are equal. For a view, $`\bar{c}U^{(i)}=A_i\bar{z}'+\bar{z}_i`$. So $`\nu=(2E+f)\bar{z}'-2S\bar{z}_1+2\bar{z}_2`$ satisfies the congruence, with $|\nu|\le 2s''\beta+4\beta_2$ and $`\mathrm{red}\,\nu=\Gamma F'\mathrm{red}\,\bar{z}'`$.

(b) Let hybrid $i$ measure at the first $i$ moments. Starting from hybrid $i-1$, draw fresh $(\Gamma,F')$ and switch to the planted key one row at a time. Insert a measurement of $F'W$ at moment $i$. For a good key this changes nothing, since by (a) it has only one possible outcome. Now switch the rows back, by reductions that know $F'$. Under the uniform key, $F'$ is independent of everything else and is used once, so averaging over it multiplies the coherence between any $W\ne W'$ by $2^{-162}$. That is the channel that measures $W$ with probability $1-2^{-162}$, and otherwise does nothing. ∎

### Testing the rate

We do not know the prover's rate, and its state is a superposition of many rates. The fixed-point amplification of [Yoder, Low and Chuang](https://arxiv.org/abs/1409.3305) works for all rates above a threshold at once. Below, $D$ projects on the starting states and $E$ on the outcome that we want. The amplifier is a sequence of $L-1$ *phase gates*, each of which multiplies the image of $E$ or of $D$ by a phase. If the outcome had probability $\lambda$, it is afterward missed with probability $\varphi(\lambda)$. A small $\lambda$ grows by a factor of about $\theta$, which is $L^2$ up to a logarithm.

**Lemma F.3 (amplifier).** Let $D$ and $E$ be projectors, let $`0<\iota<1`$, and let $L$ be odd. Put

```math
\alpha=\mathrm{arccosh}(\iota^{-1/2})\le\ln(2/\sqrt{\iota}),\qquad\theta=\frac{L\tanh\alpha}{\tanh(\alpha/L)},\qquad\lambda_0=\tanh^2(\alpha/L)\le(\alpha/L)^2.
```

There is a product $\mathsf{W}$ of $(L-1)/2$ phase gates on $E$ and as many on $D$, such that $D\mathsf{W}^{\dagger}(1-E)\mathsf{W}D=\varphi(DED)$ on $`\mathrm{im}\,D`$. Here $0\le\varphi\le 1$, and the following hold.

(i) $\varphi\le\iota$ on $[\lambda_0,1]$.

(ii) $\varphi(\lambda)\le\mathrm{e}^{-\theta\lambda}$ on $[0,\lambda_0]$.

(iii) $1-\varphi(\lambda)\le\theta\lambda$ on $[0,1]$, if $L\ge\alpha\ge 2$.

(iv) $\theta$ increases with $L$, and $L^2\tanh\alpha/\alpha\le\theta\le L^2$. For $\theta_0\ge 2^{24}$, the least odd $L$ with $\theta\ge\theta_0$ has $\theta\le 1.001\theta_0$.

With that least $L$, we call $(\varphi,\theta,L)$ the *amplifier for $(\theta_0,\iota)$*. The number $\iota$ is its *error*.

*Proof.* For an eigenvector $s$ of $DED$ in $`\mathrm{im}\,D`$, the span of $s$ and $Es$ is invariant under $D$ and $E$, and the spans of orthogonal eigenvectors are orthogonal. So we can work in two dimensions. There the angles of Yoder, Low and Chuang, which we derive in the proof of Lemma 4 of [the four-round page](../quantum-proofs/quantum-lattice-fold-extraction.md), give for any odd $L$

```math
\varphi(\lambda)=\iota\,T_L(\sqrt{s'})^2,\qquad s'=x_0^2(1-\lambda),\qquad x_0=\cosh(\alpha/L),
```

where $T_L$ is the Chebyshev polynomial. We have $s'\le 1$ exactly for $\lambda\ge\lambda_0$, which gives (i).

The function $T_L(\sqrt{s'})^2$ is a positive multiple of a product of factors $s'-s_i$ with $s_i\in[0,1)$. So $\varphi$ is convex and log-concave on $[0,\lambda_0]$. Since $\varphi(0)=1$ and $`\varphi'(0)=-x_0T'_L(x_0)/T_L(x_0)=-\theta`$, both (ii) and (iii) hold on that interval. Beyond it, $\theta\lambda\ge L\tanh(\alpha/L)\tanh\alpha\ge 2\tanh 1\tanh 2>1$, which finishes (iii).

For (iv), $L\tanh(\alpha/L)$ increases with $L$, from $\tanh\alpha$ toward $\alpha$. This gives both bounds on $\theta$, and also $\theta(L)/\theta(L-2)\le(L/(L-2))^2$, which is below 1.001 because $L\ge 2^{12}+1$. ∎

Now we turn the rate into an operator. Let $P_y$ project the cell $H_y$ on $|0^g\rangle|+\rangle$, a fresh challenge with zero work bits. Averaging over how far we rewind gives $`\bar{P}_y=\frac{1}{Q+1}\sum_{i\le Q}P_y^{(i)}`$. With $y$ running over the points of round $r$, put

```math
\Lambda_r=\sum_y\Pi_y\bar{P}_y\Pi_y,\qquad\hat{\Lambda}_r=\sum_{y,M}\Pi_{y,M}\bar{P}_y\Pi_{y,M}.
```

For an accepted state $u$, the mean $\langle\Lambda_r\rangle_u$ is the probability that the challenge of round $r$ looks fresh, if we measure the point $y_r$ and then rewind. The mean of $`\hat{\Lambda}_r`$ is the same probability if we measure the full preimage $M_r$ too. We take both operators on $`\mathrm{im}\,\Pi`$, and their eigenvalues are the rates.

The two are related by *pinching*. To pinch $Z$ over a register is to form $\sum_o\Pi_oZ\Pi_o$ over that register's values $o$, which is the operator of "measure, then test". Pinching preserves inequalities between operators, and $`\hat{\Lambda}_r`$ is $\Lambda_r$ pinched over $M_r$.

Part (a) of the next lemma says that low rates are rare, since it leaves weight at most $a\lambda$ on the rates below $\lambda$. Part (d) will handle rounds 1 and 2 without a fork: a state that passes the amplifier's test cannot have its challenge concentrated in a very sparse set.

**Lemma F.4 (rates).** Put $a=4(Q+1)(Q+3)2^{-g}$, and let $\varphi,\theta,L,\alpha$ be as in Lemma F.3.

(a) If $v$ has weights $w_j$ on the eigenvalues $\lambda_j$ of $\Lambda_r$, then $\sum w_j/\lambda_j\le a$.

(b) $\varphi(\Lambda_r)$ and $\Pi-\varphi(\Lambda_r)$ are the two outcomes of a test of $L$ runs. The map $`u\mapsto\varphi(\hat{\Lambda}_r)u`$ is the successful branch of a process of $2L$ runs.

(c) $`\hat{\Lambda}_r`$ commutes with measuring $y_i$, $\Theta_i$ and $M_i$ for $i\le r$, and $\rho_i$ for $`i<r`$.

(d) Let $S$ project on "$`\rho_r`$ lies in a set of density $\epsilon$ among the challenges with zero work bits", where the set is fixed by the values in (c) and by registers outside $\mathcal{A}$ and $H$. If $L\ge\alpha\ge 2$, then $`\Vert Su\Vert\le\Vert\varphi(\hat{\Lambda}_r)u\Vert+\sqrt{\theta\epsilon}\,\Vert u\Vert`$ for all $`u\in\mathrm{im}\,\Pi`$.

*Proof.* (a) Fix $y$, and let $P=|+\rangle\langle+|$ on the whole cell $H_y$. Let $X$ project on "the query is $y$", put $X_i=X^{(i)}$ for $`i<Q`$, and let $X_Q$ project on "the outputs name $y$". The numbers $x_i=\Vert X_i\phi\Vert$ satisfy $\sum_y\sum_ix_i^2\le Q+3$, since each gate queries one point and the outputs name three. We telescope over the gates, as [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282) do:

```math
\phi=P^{(0)}\phi=P^{(Q)}\phi+\sum_{i<Q}(P^{(i)}-P^{(i+1)})\phi.
```

Here $P^{(i+1)}=(O^{\dagger}PO)^{(i)}$, and $O(1-X)$ does not act on $H_y$, so $P^{(i)}-P^{(i+1)}=(P^{(i)}-P^{(i+1)})X_i$. Any $`u\in\mathrm{im}\,\Pi_y`$ has $u=X_Qu$, and $X_Q$ commutes with $P$. Hence

```math
|\langle u|\phi\rangle|^2\le\Big(\sum_{i\le Q}\Vert P^{(i)}u\Vert x_i+\sum_{i<Q}\Vert P^{(i+1)}u\Vert x_i\Big)^2\le 4\sum_i\Vert P^{(i)}u\Vert^2\sum_ix_i^2.
```

The projector $V$ on zero work bits in $H_y$ commutes with $`\mathcal{A}_i`$, fixes $u$, and has $VPV=2^{-g}P_y$. So $\sum_i\Vert P^{(i)}u\Vert^2=(Q+1)2^{-g}\langle\Lambda_r\rangle_u$. Now take $u=(\Lambda_r+s)^{-1}\Pi_y\phi$ for $s>0$. Then $\langle\Lambda_r\rangle_u\le\langle u|\phi\rangle=\sum w_j/(\lambda_j+s)$, where the sum is over the block of $y$. Divide by $\langle u|\phi\rangle$, let $s\to 0$, and sum over $y$.

(b) Copy $y=y_r$ to a control register, and attach an index register $I$ in the state $|+\rangle$. Apply Lemma F.3 to $`D=\Pi_y\otimes|+\rangle\langle+|_I`$ and $E=\sum_i|i\rangle\langle i|\otimes P_y^{(i)}$. A gate on $E$ costs two runs. The test applies $\mathsf{W}$, and measures $E$ with one more run. For the process, copy $M=M_r$ too, and use $`\Pi_{y,M}`$ in $D$. It continues on the outcome $1-E$, undoes the last run, applies $\mathsf{W}^{\dagger}$ and keeps the outcome $D$. The copy then equals the outputs, and can be erased.

(c) The block $(y,M)$ fixes the $y_i$, $\Theta_i$ and $M_i$, and $`\bar{P}_y`$ is diagonal in every cell other than $H_y$.

(d) Write $`u=\varphi(\hat{\Lambda}_r)u+Zu`$, with $`Z=\Pi-\varphi(\hat{\Lambda}_r)`$. By Lemma F.3(iii), $`SZ^2S\le SZS\le\theta S\hat{\Lambda}_rS`$. By (c), this splits into blocks in which the set is fixed. The projector $S'$ on a fixed set commutes with $`\mathcal{A}_i`$ and $`\Pi_{y,M}`$, and has $\Vert S'P_yS'\Vert\le\epsilon$. ∎

### Measuring the messages first

Lemma F.4(a) says that the rates of $\Lambda_r$ are seldom low. To fork with the messages held fixed we need the same for $`\hat{\Lambda}_r`$, and this is the only step that uses the hash and the chains.

Fix an *error parameter* $b$, which will be roughly the knowledge error. We assume that $b,p\in[2^{-64},1]$ and $32a/b\ge 2^{24}$, and put $l=\ln(1/b)$ and $\iota_1=2^{-11}b\sqrt{p}$. We use three amplifiers, all of which have $L>2^{12}>\alpha>2$. From here on, a plain $\theta$ is that of the first.

| Use | Amplifier | Its pair $(\theta_0,\iota)$ |
| --- | --- | --- |
| The short test | $(\varphi_0,\theta,L_0)$ | $`(32a/b,\ b/1024)`$ |
| Rounds 1 and 2 | $(\varphi_1,\theta_1,L_1)$ | $`(360(3.11+l)\theta/(bp),\ \iota_1)`$ |
| Round 3 | $(\varphi_3,\theta_3,L_3)$ | $`(72(2.74+l)\theta/(bp),\ \iota_1)`$ |

The *digest hypotheses* are that $\mathrm{Adv}^h\le b/64$ for a first stage of one run and a second of $L_0$ runs, and that $\mathrm{Adv}^{\mathrm{D}}\le 2^{-16}pb^2$ at $1+L_0+2L_1$ runs. So the hash faces only the short test, whose time is

```math
(1+L_0)T\approx\big(128\ln(64/\sqrt{b})/b\big)^{1/2}\,2^{-g/2}\,QT.
```

In the next lemma, think of $`\varphi(\hat{\Lambda}_r)v`$ as the part of the accepting state whose rate is low once the messages have been measured.

**Lemma F.5 (pinch first).** Under the digest hypotheses, the following hold.

(a) $`\Vert\varphi_1(\hat{\Lambda}_r)v\Vert^2<0.045b`$ for each round $r$.

(b) The vector $`v_{\mathrm{lo}}=\varphi_3(\hat{\Lambda}_3)v`$ has weight below $0.065b$.

(c) The rest, $`v_{\mathrm{hi}}=v-v_{\mathrm{lo}}`$, lies in the range of $`\hat{\Lambda}_3`$, and $`\langle\hat{\Lambda}_3^{-1}\rangle_{v_{\mathrm{hi}}}\le a'`$, where $a'=(8.1l^2+77l+152)\theta/p$.

*Proof.* Little of $v$ fails the short test, even after the hash's input is measured, so any sizable part of $v$ often passes. By the chain game it passes about $p$ times as often, or more, after the messages are measured too. A part of low rate cannot do that, so it must be small.

*The hash.* Let $Z=\Pi-\varphi_0(\Lambda_r)\le\theta\Lambda_r$ be the operator for passing the short test. Let $\tilde{Z}$ and $\hat{Z}$ be its pinchings over $\Theta_r$ and over $M_r$, and put $\tilde{F}=\Pi-\tilde{Z}$. Since $\mathrm{e}^{-x}\le 1/(\mathrm{e}x)$, Lemmas F.3 and F.4(a) give $\langle\varphi_0(\Lambda_r)\rangle_v\le a/(\mathrm{e}\theta)+b/1024$. Now play the hash game: prepare $v$, measure $y_r$, submit $\Theta_r$ and run the test. The first stage is one run, and the second is the test. This shows that

```math
\langle\tilde{F}\rangle_v\le\frac{b}{32\mathrm{e}}+\frac{b}{1024}+\frac{b}{64}\le f_0=0.0282b.
```

Let $(\varphi',\theta',L')$ be any amplifier with error $\iota_1$ and $L'\le L_1$. Put $`u=\varphi'(\hat{\Lambda}_r)v`$, and let $\mathsf{y}=\Vert u\Vert^2$ be the weight that we want to bound. As $\varphi'\ge\varphi^{\prime 2}$, $\tilde{F}^2\le\tilde{F}$ and $\Vert v\Vert\le 1$,

```math
\mathsf{y}-\sqrt{f_0\mathsf{y}}\le\langle v|u\rangle-|\langle\tilde{F}v|u\rangle|\le|\langle v|\tilde{Z}|u\rangle|\le\langle\tilde{Z}\rangle_u^{1/2}.
```

*The chains.* Next play the chain game: prepare $v$, measure $y_r$ and $\Theta_r$, apply $`\varphi'(\hat{\Lambda}_r)`$, submit $M_r$ and test $Z$. By Lemma F.4(b) and (c), this has $P_0=\langle\tilde{Z}\rangle_u$ and $P_1=\langle\hat{Z}\rangle_u$.

To bound $P_1$, split $u$ into its parts $u_1$ and $u_2$ below and above the threshold $\lambda_0$ of $\varphi'$. We have $\Vert u_2\Vert\le\iota_1$ and $\hat{Z}\le 1$, and pinching gives $`\hat{Z}\le\theta\hat{\Lambda}_r`$. So $`\sqrt{P_1}\le(\theta\langle\hat{\Lambda}_r\rangle_{u_1})^{1/2}+\iota_1`$.

Below the threshold, $\theta'\lambda\varphi^{\prime 2}\le\psi(\varphi^{\prime 2})$ for $\psi(s)=\frac{s}{2}\ln\frac{1}{s}$. This function is concave with $\psi(0)=0$, and the weights of $v$ sum to at most 1. So $`\theta'\langle\hat{\Lambda}_r\rangle_{u_1}\le\psi(\mathsf{y}_1)`$, where $`\mathsf{y}_1=\Vert u_1\Vert^2\le\mathsf{y}`$. Suppose now that $`\mathsf{y}\ge\mathsf{y}_0`$ for some $`\mathsf{y}_0\in[f_0,1/\mathrm{e}]`$. Since $\psi$ increases up to $`\mathsf{y}_0`$, we have $`\psi(\mathsf{y}_1)\le\frac{\mathsf{y}}{2}\ln(1/\mathsf{y}_0)`$, whichever side of $`\mathsf{y}_0`$ the number $`\mathsf{y}_1`$ is on. The game gives $(\mathsf{y}-\sqrt{f_0\mathsf{y}})^2\le P_0\le(P_1+\mathrm{Adv}^{\mathrm{D}})/p$, and on dividing by $\mathsf{y}$,

```math
\big(\sqrt{\mathsf{y}}-\sqrt{f_0}\big)^2\le\Bigg(\sqrt{\frac{\theta\ln(1/\mathsf{y}_0)}{2p\theta'}}+\frac{2^{-11}b}{\sqrt{\mathsf{y}_0}}\Bigg)^2+\frac{2^{-16}b^2}{\mathsf{y}_0}.\qquad(3)
```

(a) Take $\varphi'=\varphi_1$ and $`\mathsf{y}_0=0.045b`$, so that $`\ln(1/\mathsf{y}_0)\le 3.11+l`$. The left side of (3) then has square root at least $0.0442\sqrt{b}$, and the right side at most $0.0437\sqrt{b}$, a contradiction.

(b) With $\varphi_3$ and $`\mathsf{y}_0=0.065b`$, the two bounds are $0.0870\sqrt{b}$ and $0.0867\sqrt{b}$.

(c) Since $1-\varphi_3(\lambda)\le\min(1,\theta_3\lambda)$, the vector $`v_{\mathrm{hi}}`$ has no part at rate 0, and the moment is at most the mean of $\min(\theta_3,1/\lambda)$ in $v$. That mean is $`\int_{1/\theta_3}^{\infty}w(\lambda)\lambda^{-2}d\lambda`$, where $w(\lambda)\le 1$ is the weight of $v$ on the eigenvalues of $`\hat{\Lambda}_3`$ up to $\lambda$.

Put $\ell=\ln(1/f_0)\in[3.56+l,3.57+l]$ and $`\lambda_{\ast}=p/(8\ell\theta)`$. For $`1/\theta_3\le\lambda\le\lambda_{\ast}`$, let $\varphi'$ be the amplifier for $(0.4995/\lambda,\iota_1)$. It has $`\theta<\theta'\le 1/(2\lambda)<\theta_1`$, so $\varphi'\ge 1/2$ on $[0,\lambda]$ and $w(\lambda)\le 4\mathsf{y}$. With $`\mathsf{y}_0=f_0`$, inequality (3) gives $`\sqrt{\mathsf{y}}\le 0.1941\sqrt{b}+(1.002\,\ell\theta\lambda/p)^{1/2}`$, which also holds if $`\mathsf{y}<f_0`$. Hence $`w(\lambda)\le 0.302b+8.02\,\ell\theta\lambda/p`$, and the integral is at most $`0.302b\theta_3+8.02\,\ell(\theta/p)(\ln(\theta_3\lambda_{\ast})+1)`$. Here $b\theta_3\le 72.1(2.74+l)\theta/p$ and $`\theta_3\lambda_{\ast}\le 9.02/b`$, which leaves

```math
\big(21.8(2.74+l)+8.02(3.57+l)(3.2+l)\big)\,\theta/p\le a'.
```

This proves (c). ∎

### Forking the last challenge

In round 3 we want more than a test. We want a second accepted proof, in which the seed of column $j$ comes from another class and the other seeds are unchanged. Put

```math
\tau=\frac{b}{320ka'},\qquad\iota_3=\frac{0.0003b}{k},\qquad\kappa'=\frac{\ln(2/\sqrt{\iota_3})}{0.75\tau}+2.
```

By Lemma F.5, the rates of $`\hat{\Lambda}_3`$ are seldom below $\tau$. We will show that a fork's probability of success is then seldom much below $\tau^2$. Amplifying from there takes on the order of $\kappa'$ runs, which grows as $Q^2$. This is the slow part of the reduction.

Fix $j$ and a block $(y,M)$ of round 3, read from a control register. Let $K$ be the part of $H_y$ that holds $\omega_j$. Write $`\mathcal{A}_i[s]`$ and $\Pi_s$ for the operators that $`\mathcal{A}_i`$ and $`\Pi_{y,M}`$ induce when $K$ holds the seed $s$. With an index register $I$, put

```math
B_s=\sum_i|i\rangle\langle i|\otimes\mathcal{A}_i[s],\qquad Q_s=B_s^{\dagger}(\Pi_s\otimes|+\rangle\langle+|_I)B_s.
```

So $B_s^{\dagger}$ rewinds, and $Q_s$ projects on the rewound states that go on to be accepted with $s$. It is zero if $\mathsf{ch}(s)=\bot$. We write $s'\nsim s$ for seeds of different classes, and put $`V_s=|\Omega|^{-1}\sum_{s'\nsim s}Q_{s'}`$.

The fork $`\mathsf{Amp}_j`$ has its own ancillas $I$ and $K'$, the latter for the new seed. Controlled on $K=s$, it takes three steps.

1. Put $I$ and $K'$ in $|+\rangle$, and rewind by $B_s^{\dagger}$.
2. Apply $\mathsf{W}$ of Lemma F.3, with error $\iota_3$ and the largest odd $L\le\kappa'$, for $`D=Q_s\otimes|+\rangle\langle+|_{K'}`$ and $`E=\sum_{s'\nsim s}Q_{s'}\otimes|s'\rangle\langle s'|_{K'}`$.
3. Run forward by $`B_{s'}`$, controlled on $K'=s'$.

Let $E_j$ project on "$`s'\nsim s`$, $I$ is in $|+\rangle$, and $`\Pi_{s'}`$ holds". On $E_j$, the outputs hold an accepted proof with the same $(y,M)$, and with $\omega_j$ replaced by $s'$. To fork, check for success and undo the fork is then to measure the projector $`\Pi_j=\mathsf{Amp}_j^{\dagger}E_j\mathsf{Amp}_j`$. This costs $4L\le 4\kappa'$ runs, and is diagonal in $H$ and in the control register.

**Lemma F.6 (one fork).** Assume the digest hypotheses and $\mu_0\le\tau/4$. With $(y_3,M_3)$ copied to the control register, $`\Vert v_{\mathrm{hi}}-\Pi_jv_{\mathrm{hi}}\Vert^2\le a'\tau+\iota_3`$ for every $j$.

*Proof.* Rejection has the operator $\varphi(DED)$, where $DED=Q_sV_sQ_s\otimes|+\rangle\langle+|$. It is at most $\iota_3$ on eigenvalues above $\vartheta=(0.75\tau)^2\ge\lambda_0$, so it remains to bound the weight below $\vartheta$.

Let $x$ be one block of $`v_{\mathrm{hi}}`$, and put $B=\sum_s|s\rangle\langle s|\otimes B_s$. Let $u=\sum_s|s\rangle\chi_s$ be the part of the rewound state $B^{\dagger}(x\otimes|+\rangle_I)$ on the eigenvalues below $\vartheta$ of $Q_sV_sQ_s$ in $`\mathrm{im}\,Q_s`$. Then $Bu=u'\otimes|+\rangle_I$ for some $`u'\in\mathrm{im}\,\Pi_{y,M}`$, and by Cauchy–Schwarz,

```math
\Vert u\Vert^4=\langle u'|x\rangle^2\le\langle\hat{\Lambda}_3^{-1}\rangle_x\,\langle\bar{P}_y\rangle_{u'}.
```

The projector $`P'=|+\rangle\langle+|_K`$ has $P'\ge P_y$ and $BP'B^{\dagger}=\sum_i|i\rangle\langle i|\otimes P^{\prime(i)}$. So

```math
\langle\bar{P}_y\rangle_{u'}\le\Vert P'u\Vert^2=|\Omega|^{-1}\sum_{s,s'}\langle\chi_s|\chi_{s'}\rangle.
```

Pairs inside one class are few. By Cauchy–Schwarz over at most $\mu_0|\Omega|$ terms, they contribute at most $\mu_0\Vert u\Vert^2$ in all. The other pairs are nearly orthogonal on average. For a fixed $s$ they sum to $`\sum_{s'\nsim s}\langle Q_{s'}\chi_s|\chi_{s'}\rangle`$, whose modulus is at most $`\sqrt{|\Omega|\vartheta}\,\Vert\chi_s\Vert\Vert u\Vert`$, and $`\sum_s\Vert\chi_s\Vert\le\sqrt{|\Omega|}\,\Vert u\Vert`$. Hence $`\Vert u\Vert^2\le(\mu_0+\sqrt{\vartheta})\langle\hat{\Lambda}_3^{-1}\rangle_x`$. By Lemma F.5(c), the sum over the blocks is at most $a'\tau$. ∎

The extractor forks $k$ times in a row. The quantum union bound of [Gao](https://arxiv.org/abs/1410.5688) says that the failures add up, within a factor of 4. Our analysis then retraces the forks, and part (b) says that this nearly restores the state.

**Lemma F.7 (many forks, and back).** (a) If the $P_j$ are projectors and $u=P_k\cdots P_1x$, then $\Vert x\Vert^2-\Vert u\Vert^2\le 4\sum_j\Vert x-P_jx\Vert^2$.

(b) Let $N$ be a contraction, and $F$ a projector with $Fx=x$. Put $r=\Vert x\Vert^2-\Vert Nx\Vert^2$, $w=FN^{\dagger}Nx$ and $d=\Vert x-w\Vert$. Then $d^2\le r$ and $\Vert x\Vert^2-\Vert w\Vert^2=2r-d^2$.

*Proof.* (a) A step from $x'$ to $Px'$ satisfies

```math
\mathrm{Re}\langle x|x'-Px'\rangle=\mathrm{Re}\langle x-Px|x'-Px'\rangle\le\Vert x-Px\Vert^2+\tfrac{1}{4}(\Vert x'\Vert^2-\Vert Px'\Vert^2).
```

Sum over the steps. The left side totals $\Vert x\Vert^2-\mathrm{Re}\langle x|u\rangle\ge\frac{1}{2}(\Vert x\Vert^2-\Vert u\Vert^2)$. For (b), expand $d^2$ and use $\langle x|w\rangle=\Vert Nx\Vert^2\ge\Vert w\Vert^2$. ∎

Part (a) is also Lemma 8(a) of [the four-round page](../quantum-proofs/quantum-lattice-fold-extraction.md), and [a Lean file for that page](../../lean/quantum-proofs/quantum-lattice-fold-extraction/ProjectionInequalities.lean) proves it (`union_bound_complex`), along with $d^2\le r$ in part (b) (`palindrome_complex`). Nothing else in this section is formalized.

### The extractor and the theorem

A fork overwrites the first proof, so the extractor keeps a copy of what it needs. Of the response, that is only its *parity* $`\mathrm{red}\,z'`$.

1. Run $\mathcal{A}$, and measure $\Pi$, $y_1$ and $M_1$. Add $`(y_3,M_3,\mathrm{red}\,z')`$ into a fresh register $\mathsf{anc}$, which is the control register of the forks.
2. For $j=1,\ldots,k$, apply $`\mathsf{Amp}_j`$ and measure $E_j$, stopping on rejection. Measure $`W_j=(\zeta-\zeta')/\mathrm{red}(c_j-c'_j)`$, and apply $`\mathsf{Amp}_j^{\dagger}`$. Here $\zeta$ is the parity in $\mathsf{anc}$ and $\zeta'$ that of the new output, while $c_j$ comes from $H$ and $`c'_j`$ from $K'$. After the last column, output $(x,M_1,W)$.
3. For the analysis only, measure $`\Pi_{k-1},\ldots,\Pi_1`$ and then the projector $\mathsf{Fin}$ on "$`\Pi`$ holds and the outputs match $\mathsf{anc}$", stopping on rejection. Then erase $\mathsf{anc}$.

**Theorem 4 (quantum extraction with short digests).** Take a protocol in the class above and any prover with $Q$ queries, and let $b$ and the other parameters be as above. Assume the digest hypotheses, and that

```math
\theta_1\varepsilon\le 2^{-8},\qquad\mu_0\le\tau/4,\qquad\mathrm{Adv}_1^{\mathrm{V}}\le 0.004b,
```

where advantages in the view game are taken at $t^{\ast}=1+4(2k-1)\kappa'+2L_1$ runs. Then

```math
\Pr[\Pi\text{ accepts, and the extractor outputs no witness for }(x,m_1)]\le 0.94b+4\,\mathrm{Adv}_k^{\mathrm{V}}.
```

The extractor makes at most $1+4k\kappa'$ runs, and its pair $(x,M_1)$ has the distribution of the prover's accepted output.

Up to constants and logarithms, the first two conditions ask that $\varepsilon$ and $k\mu_0$ be below $2^gb^2p/Q^2$. So the loss in $Q$ is a single factor of $Q^2$ for all three rounds.

*Proof.* We first pretend that the views are not measured. By Lemma F.4(c), Lemmas F.5 and F.6 still hold with $y_1$ and $M_1$ measured, so let $v$ now denote that state. Let $v_1$ be the state after step 1, and put $N=\Pi_k\cdots\Pi_1$.

(i) *The forks succeed.* Suppose that only $(y_3,M_3)$ were copied. Rejection has the operator $1-N^{\dagger}N$, which lies between 0 and 1, so the square root of its mean obeys the triangle inequality. Splitting $v$ into $`v_{\mathrm{hi}}`$ and $`v_{\mathrm{lo}}`$, Lemmas F.6, F.7(a) and F.5(b) bound the rejected weight by $`(2\sqrt{1/320+0.0003}+\sqrt{0.065})^2b<0.139b`$.

The $\Pi_j$ commute with measuring that copy and $\rho_3$, and they never touch the copied parity. So copying the parity amounts to measuring a view, with $\bar{c}=1$, of the classical commitment $U_0+\sum c_iU_i$. This costs $`\mathrm{Adv}_1^{\mathrm{V}}`$, and leaves $r=\Vert v_1\Vert^2-\Vert Nv_1\Vert^2\le 0.143b$.

(ii) *The state comes back.* Put $`w=\mathsf{Fin}\,N^{\dagger}Nv_1`$ and $d=\Vert v_1-w\Vert$. By Lemma F.7(b), $d^2\le r$, and the weight rejected in all is $2r-d^2$. Erasing $\mathsf{anc}$ is unitary, and maps $v_1$ to $v$ and $w$ to some $`w'\in\mathrm{im}\,\Pi`$.

The operator $`\Xi=\varphi_1(\hat{\Lambda}_1)^2+\varphi_1(\hat{\Lambda}_2)^2\le 2`$ detects a low rate in either of the first two rounds. Picking one of them at random and applying Lemma F.4(b) makes $\Xi/2$ a test of $2L_1$ runs. By Lemma F.5(a), $`\langle\Xi\rangle_{w'}^{1/2}\le 0.3\sqrt{b}+\sqrt{2}d`$.

(iii) *Measuring the views changes little.* Consider this statement: the $M_3$ in $\mathsf{anc}$ extends the measured $M_1$, and some $z$ with the parity in $\mathsf{anc}$ meets the norm bounds and both equations, for that $M_3$ and the challenges in $H$. It holds on $v_1$ under every key. It reads only the keys, $\mathsf{anc}$, $H$ and the records, which the forks never change, so it holds throughout.

On $E_j$, subtract the equations of the new output from those of this $z$. We find that $W_j$ is a view of the classical $U_j$, with $`\bar{c}=c_j-c'_j`$, and that $`\mathsf{Ev}\,W_j=Y_j`$. So an adversary in the view game can compute $W_j$, submit it and uncompute it. Its world 0 is the process of (ii), and its world 1 is the real one. Neither of the tests "some step rejects" and "$`\mathsf{Fin}`$, then $\Xi/2$" reads $W$. In the real process they therefore have weights at most $`2r-d^2+\mathrm{Adv}_k^{\mathrm{V}}`$ and $`\frac{1}{2}(0.3\sqrt{b}+\sqrt{2}d)^2+\mathrm{Adv}_k^{\mathrm{V}}`$.

(iv) *The views are a witness.* Let $u$ be the part of the final state in which $\mathsf{Fin}$ has passed and $W$ is not a witness. This is an event of the records, which $\Xi$ does not touch. Since the outputs matched $\mathsf{anc}$, they satisfy $`\mathsf{Ev}\,W_j=Y_j`$ for every $j$, and $\Pi$ gives $\mathsf{Vis}$. So $\Vert u\Vert^2\le\Vert S_1u\Vert^2+\Vert S_2u\Vert^2$, where $S_i$ projects on $`\rho_i\in\mathrm{Bad}_i`$. Lemma F.4(d) and the triangle inequality in the plane now give $\Vert u\Vert\le\langle\Xi\rangle_u^{1/2}+\Vert u\Vert/16$. The total weight of failure is thus at most

```math
2r-d^2+(16/15)^2\big(0.3\sqrt{b}+\sqrt{2}d\big)^2+3.3\,\mathrm{Adv}_k^{\mathrm{V}}.
```

This increases with $d\le\sqrt{r}$, and $`0.143+(16/15)^2(0.3+\sqrt{0.286})^2<0.937`$. ∎

### Getting the witness from one run

The extractor is very slow: at the parameters of the next table's first row, it takes time about $2^{212}$. So Theorem 4 alone says nothing about a relation whose witnesses can be found from scratch in that time, such as one that accepts a preimage of a 256-bit hash.

The remedy is to keep the extractor for the analysis, and to get the witness by decryption. Let the prover encrypt its witness under a short secret, and put that secret in a few coordinates of the first column. A reduction that plants the projection on those coordinates can read them from $U_1$, once Grover's search has found it a readable denominator. The real commitment key is uniform, so only the reduction has this trapdoor. It can read honest provers' witnesses too, and the ciphertext makes their privacy computational.

Precisely, let $`\mathsf{R}_0`$ be the application's relation, $J$ a set of $o$ coordinates, $\mathsf{ct}$ a string in $m_1$ and $\mathsf{PRG}$ any efficient function. Suppose that every witness $W$ has $`(x,\mathsf{ct}\oplus\mathsf{PRG}(W_1[J],x))\in\mathsf{R}_0`$. The *window key* is the planted key with $F'W=W[J]$, and $\delta_J$ is the probability that it is not good. Let $\mathcal{C}'$ be an efficiently indexed list that contains $\mathcal{C}$.

**Corollary F.8 (one run and a search).** Assume the hypotheses of Theorem 4. Assume also that the window key has $q\sqrt{\Delta}>8\gamma N_0$ and $`4N_0<q`$, and let $`0<\iota_J<1`$. Suppose that $\Pi$ accepts with probability $e$ under the uniform key. Then an algorithm that runs $\mathcal{A}$ once under a window key, and makes $\ln(2/\sqrt{\iota_J})\sqrt{|\mathcal{C}'|}+2$ coherent decoding steps, finds an accepted output that satisfies $\Phi$ together with an $`\mathsf{R}_0`$-witness for its $x$. It succeeds with probability at least

```math
e-0.94b-4\,\mathrm{Adv}_k^{\mathrm{V}}-t\,\mathrm{Adv}^{\mathrm{M}}-\delta_J-\iota_J,
```

where both advantages are taken at $t^{\ast}$ runs.

*Proof.* A *decoding step* takes $c'\in\mathcal{C}'$, and uses $S$ and $\Gamma$ to decide whether $\bar{c}=c_1-c'$ belongs to a readable pair for $U_1$. A vector modulo $q$ has at most one lift of norm below $q/2$, so it is enough to take the shortest lift of each coefficient and solve for $\xi$.

The event "$`\Pi`$ accepts and the extractor outputs a witness" can be tested without the trapdoor. Its probability is at least $`e-0.94b-4\,\mathrm{Adv}_k^{\mathrm{V}}`$, and falls by at most $`t\,\mathrm{Adv}^{\mathrm{M}}`$ under the window key. For a good key, step (iii) above and Lemma F.2(a) show that it implies a simpler event: some $c'\in\mathcal{C}'$ gives a readable pair, and the common value of these pairs decrypts $\mathsf{ct}$ to a witness.

That is a property only of the key, its trapdoor and $(x,M_1,c)$. The extractor's steps 1 and 2 commute with measuring $y_3$ and $\rho_3$ at the start, so $(x,M_1,c)$ is distributed as in one accepted run. The algorithm therefore measures one run, and searches $\mathcal{C}'$ by Lemma F.3(i), starting from the uniform state, which has $\lambda\ge 1/|\mathcal{C}'|$. ∎

### What the hypotheses ask for

To turn the hypotheses into sizes, we need a cost model. We take $Q=T$. As on the four-round page, we count time in evaluations of the hash and drop the logarithmic factors in the cost of the compressed oracle. If a prover has $T>Q$ and times its queries adaptively, moving them to fixed positions doubles both numbers.

Honest parties that run inside the prover count in $Q$ and $T$. An honest proof tries $3\cdot 2^g$ nonces on average, or more if it repeats its last round, and each takes an evaluation of $h$ and a query to $G$. So at $g=24$, a ledger of $2^{35}$ proofs makes at least $2^{60.5}$ queries.

For a hash with $s$ output bits, and stages of times $t_1$ and $t_2$, we assume that $`\mathrm{Adv}^h=(3t_1^3+68t_2^2)/2^s`$, as the four-round page does. For a random function, Lemma Y(b) of [the supplement on the clock](../quantum-proofs/quantum-ledger-reductions-segments.md) gives this bound, once each stage is charged a few more queries. The inner state must be wider than the output. For a sponge of capacity $c$ on an ideal permutation, Theorem M(b) of [our collapsing bound](../quantum-proofs/sponge-collapsing-bound.md) has constants 5.4 and 74, which add 0.1 bit, and a further term $16.1(t_1+t_2)^3/2^c$. That term reaches $b/64$ at $c=378$ or less in the first three rows below, so a capacity of 512 bits makes it negligible there. In the last row it stays below $b/64$ only for $c\ge 762$.

For a lattice problem, the *level* is $\log_2$ of time over advantage. We take it to be 0.265 times the block size, following the [core-SVP estimate](../../conventions.md#lattices). That is 228.7 at 863, the block size for LWE in ML-DSA-87.

For illustration we choose $k=14$, $t=8$ and $p=2^{-4}$, and allow 5 bits for the advantages that add along the chains. The length of the digests depends on none of these. We ask that $`4\,\mathrm{Adv}_k^{\mathrm{V}}\le 0.03b`$, so that the knowledge error is at most $0.97b$. [A script](../../code/recursion/unreduced-lattice-folds/quantum_fold.py) computes [what is then needed](../../code/recursion/unreduced-lattice-folds/quantum_fold.out).

| $Q$ | $g$ | $b$ | Digest bits $s$ | $-\log_2\varepsilon$ | $-\log_2\mu_0$ | $\log_2(t^{\ast}T)$ | Level for views | Level for chains |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $2^{64}$ | 22 | $1/2$ | 257.3 | 137.4 | 140.8 | 212.7 | 228.6 | 157.9 |
| $2^{64}$ | 24 | $1/2$ | 255.3 | 135.4 | 138.8 | 210.7 | 226.6 | 156.9 |
| $2^{48}$ | 20 | $2^{-20}$ | 234.6 | 147.6 | 152.6 | 209.4 | 244.3 | 185.6 |
| $2^{128}$ | 22 | $1/2$ | 513.3 | 265.4 | 268.8 | 404.7 | 420.6 | 285.9 |

**Digests.** By the second row, three 32-byte digests, 96 bytes in all, serve $Q=T=2^{64}$ at knowledge error 0.49. The four-round theorem uses four 55-byte digests for $2^{63}$ queries, at the same $b$ and with 12 work bits. An error of this size excludes only provers that win more than about half the time, and each halving of $b$ adds 2.0 to 2.1 bits to a digest. Behind an aggregator, the block proof's error comes on top. The four-round page takes its leading term to be $6Q^2$ times the block proof's round error. At $Q=2^{64}$ a round error of $2^{-128}$ then gives no bound, and one of $2^{-136}$ adds 0.024.

The margins are thin. Every work bit shortens the digest by one bit, and 32-byte digests first suffice at 24 work bits, with 0.7 bit left over. A work bit also lowers the level for views by one. Block size 863 is first enough at 22 work bits, where the digests must be 33 bytes long.

**Challenges.** Let $\Omega$ be the set of elements of $\mathbb{K}$ with exactly 42 nonzero symbols. For each seed we try 32 public choices of signs for its unit lift, and take the first with $\mathrm{op}\le 13.5$, or $\bot$ if there is none. Each class then has one seed, so $\mu_0=1/|\Omega|=2^{-144.0}$, which serves the first two rows. With 50 nonzero symbols, $\mu_0=2^{-153.5}$ serves the third, but the seeds sent to $\bot$ roughly triple the last round's grinding. The last row, with the query count of [profile P2](../../conventions.md#security-bounds), is out of reach, because the field has only $2^{162}$ classes.

**Small errors** favor the four-round theorem. Its time over advantage against Module-LWE grows as $1/b^2$, and that of Theorem 4 as $1/b^3$. Take $b=2^{-20}$ and a commitment of block size 863. That theorem's bound then covers $2^{52}$ queries, for its own relation and $g=12$, while Theorem 4 covers $2^{42}$ at $g=20$. Larger Module-LWE parameters bring this only to the $2^{48}$ of the third row, where our larger set of challenges runs out of classes.

**The search** in Corollary F.8 runs over $|\mathcal{C}'|=32|\Omega|$ candidates. With 42 symbols and $\iota_J=2^{-20}$ it takes $2^{77.4}$ decoding steps, each of $t=8$ products in $`\mathcal{R}_q`$. So the application's own assumptions need to hold for that many steps, in place of $2^{212}$. If a step costs as much as $2^{\mathsf{w}}$ hash calls, the generic bound $t^{\prime 3}/2^{256}$ on collisions in a 256-bit hash is $2^{3\mathsf{w}-23.8}$ at that time, which is below 1 for $`\mathsf{w}<7.9`$. With 50 symbols the search takes $2^{82.2}$ steps, and the bound is below 1 only for $`\mathsf{w}<3.1`$.

**The planted code** $\Gamma$ of Lemma F.2 has, at $t=8$, distance $\Delta=288$ for $o=1$ and $\Delta=216$ for $o=2$, except with probability $2^{-40}$.

### Where the theorem stops

Sizing a wallet proof in this class would take norm bounds and a value of $s''$, which set the modulus in Lemma F.2 and the Module-LWE parameters. It would also take a round-by-round error, and a way to shorten long messages that meets the digest hypotheses. If its prover could be cloned or rolled back, it would need the rules on seeded randomness from section C, with the least valid nonce in every round. Two valid nonces for one mask give responses whose difference cancels the mask, and can reveal the whole witness.

Such a proof would leave on chain its three digests and a share of a block proof. A hash-based route to the same goal, mode Q of [wallet proofs that encrypt their own witnesses](registered-escrow-leaves.md), leaves 637–645 bytes per payment with the share included, in a block of 1,024. Unlike our class, it needs a round trip between wallet and aggregator. Its bound covers $2^{60}$ quantum queries at an error of about $1/2$, with the bounds of an ideal hash. That bound is for a chain of $2^{35}$ wallet proofs, while ours is for one target.

Corollary F.8 extends to $N$ targets at the price of $N$ searches and $N$ times the error. Let the prover check all $N$ proofs itself, with $3N$ more queries, and let $\Phi$ say that they pass. Take each in turn as the target in the analysis. One run under the window key serves them all, and a union bound adds the failures. For a block of 1,024 at a total error of about $1/2$, this means $b=2^{-11}$. With $g=24$, 32-byte digests, block size 863, 42 symbols and the $\varepsilon$ of the table's second row, that [covers](../../code/recursion/unreduced-lattice-folds/quantum_fold.out) $2^{53}$ queries. The searches then take $2^{87.4}$ decoding steps, by which time the generic bound on collisions in a 256-bit hash exceeds 1. For $2^{35}$ targets the same parameters cover at most $2^{27}$ queries, far fewer than their honest provers make.

Theorem 4 treats one target proof of three rounds, ending in one fold with linear checks, and its reductions store up to $t^{\ast}Q$ oracle cells in quantum memory. We leave open its extension to many targets without the ciphertext or the factor $N$, more rounds, a quadratic last round or a second fold, as well as zero knowledge and extraction in the presence of simulated proofs. We also do not know whether Corollary F.8 can do with a shorter search, or without the ciphertext.
