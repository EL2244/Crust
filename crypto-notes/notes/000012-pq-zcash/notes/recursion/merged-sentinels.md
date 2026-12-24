# Merged sentinels: reading one leaf through many merges

In Tachyon, strangers merge and unmerge proofs at any depth, through recursion over curves. To show that such a system is sound, a reduction has to get from the one proof that the verifier sees back to the *wallet proofs* at the leaves, which vouch for single payments. The usual way is to extract the children from the top proof, treat the extractor as a new prover, and extract again. If each extractor runs its prover several times, the cost is exponential in the depth. [Chapter 7](../../07-recursion.md) gives the background.

Here we use lattices to avoid the nesting. Every proof travels with a *carrier*, a matrix of fixed size that is a linear image of its children. In the real system the carrier is in effect a hash. But a reduction can plant an LWE secret in the public keys that turns the carrier into an encryption of one leaf, and then read that leaf from a single run of the attacker. The hard part is to show that a cheating merger cannot spoil the carrier on its way up. A few extra rows, the *sentinels*, see to that.

The main result, Theorem 1, reads one leaf through merges up to a preset depth, in the random-oracle model. It assumes Module-LWE, a collision-resistant hash and extraction for a single merge. Against classical attackers a node proof built on a PCP gives that extraction, asymptotically; against quantum attackers it is a hypothesis. The result shows what is possible rather than what is practical. Around a supposed proof of 300 kB for one merge of two proofs, whose witnesses are extracted at their exact norm, and for depth 64 and quantum attackers with $2^{64}$ steps and queries, we estimate 3 MB per proof and 400 GB of keys per merge.

## Carrying one leaf

Take a merge of two children. Write child $c$'s proof and carrier in small digits, as a short array $V_c$. The new carrier is

```math
E=K_1V_1+K_2V_2 \bmod q,
```

where $K_1$ and $K_2$ are public uniform matrices, shaped so that all carriers have the same size. The merger then makes a *node proof*, the proof for this one node of the merge graph. It shows that both children pass their checks and that $E$ was computed in this way.

Now let a reduction choose the keys. Under LWE it can hide in them a secret matrix $x$, the *reader*, such that $xK_2$ is close to zero and $xK_1$ is close to a matrix of its choice. Then $xE$ forgets the second child. If the first child is a leaf, the reduction makes $xE$ a noisy encoding of that child's proof. If it is an inner node with carrier $E_1$, the reduction makes $xE$ close to $xE_1$. Each level of the graph has its own keys, so the reader follows one hidden path from the top to a leaf. The noise in the keys only ever meets short digits, so it adds up from level to level instead of multiplying.

Each merge declares the probabilities with which the path should enter its children, and the verifier checks that every leaf is reached with probability at least $1/W$, for a fixed *weight cap* $W$. The attacker cannot see the path, so it cannot steer the path away from a leaf that it would like to hide.

## Why the carrier can be trusted

All this works if every merge on the path was honest. But the verifier has seen only the top proof, so we argue one level at a time. Leaves are at level 0. Let *reader $i$* be a reader that stops once the path is down to level $i$, and decodes the proof that it finds there. We want to show that if reader $i+1$ decodes a valid proof, so does reader $i$.

Suppose that reader $i+1$ succeeds. Then the attacker, followed by decoding, is a prover for one node. One use of that node's extractor shows that its carrier holds a valid child, which reader $i$ would find there. But reader $i$ is given the top carrier, and may see something else in it. The reduction can measure the difference, because every node proof includes a linear hash of its carrier, the *fingerprint*, and secrets can be planted in the fingerprint's key too. Call the measured difference $\eta_i$.

Why should $\eta_i$ be small? That depends on all the merges higher up, so it seems that reader $i$ must stay planted while we argue about each of them. Every reader needs rows of its own in the keys. With all the readers planted at once, the carrier would grow in proportion to the depth.

So we keep only a random combination of them. We start with reader 0 and work upward. When we are done with reader $i$, we add it to $u$ sentinel rows, with a matrix $\rho_i$ of hidden coefficients in $`\{-1,0,1\}`$. Then we remove it, which frees its rows for reader $i+2$. By linearity, the difference that the sentinels see is, up to noise,

```math
\rho_0\eta_0+\rho_1\eta_1+\rho_2\eta_2+\cdots
```

This is a walk in $u$ dimensions, with one step per level. The attacker has a say in each $\eta_i$, but does not know $\rho_i$. And the walk must end near the origin, because the verifier checks the top carrier against its fingerprint directly.

An attacker who spoils the carrier takes a long step away from the origin, and then has to walk back. Grant that it can see where the walk stands. In one dimension the return is then easy: from position $a$, offer a step of size $a$, and double the stake after each loss. In many dimensions, each coordinate gets its own random sign, and a step that brings some coordinates home pushes others away. By Lemma 1, $O(\log D)$ dimensions keep a walk of $D$ steps away from the origin with constant probability. That is enough: a constant fraction of the runs in which reading fails would end far from the origin, and almost no accepted run does. For depth 64, 54 sentinel rows are enough.

## What this gives, and what it costs

Cap the depth at $D$. Suppose that with probability $b$ an attacker outputs an accepted proof and names a leaf with some efficiently testable property. Theorem 1 (Section F) says that a planted reader then decodes an accepted wallet proof for that leaf with probability at least

```math
b/W-2.2(D+1)\varepsilon_1.
```

Within the caps, the attacker may choose any merge graph. It may use a node many times, and may *cut* a child, leaving only its digest, though the leaf that it names must be *live*, meaning not cut away. The error $\varepsilon_1$ is that of a single level. It collects terms for Module-LWE and hash collisions, some statistical terms, and the *knowledge error* of one node proof, which is the probability that the proof is accepted and its extractor finds no witness. No extractor runs inside another.

The theorem covers quantum attackers, in the random-oracle model, and no circuit has to compute the oracle. Instead every live node leaves its digests in a public *history*, from which the verifier derives the challenges. So the *mergeable proof*, which is a node proof with its carrier, has a fixed size, while the history grows with the number of live nodes.

A small knowledge error is a hypothesis of the theorem. A node proof built on a PCP meets it asymptotically, against classical attackers (Proposition 3). Whether any node proof meets it against quantum attackers, or at concrete sizes, is open (Section H). Under Module-SIS, a short node proof cannot meet it with an extractor that has only a trapdoor, and neither rewinds the prover nor sees its queries (Proposition 2).

To get a feel for the cost, Section L supposes a node proof, and sizes the carrier as a function of that proof's length, of its extractor's time, and of the slack in the norm that it extracts. We take two children per merge, $D=64$, $W=2^{20}$, and a quantum attacker with $2^{64}$ steps and queries and $b=1/2$, which is the aim of [profile P1](../../conventions.md#profiles-p1-and-p2). Module-LWE must hold for about twice the extractor's time, so that time sets the lattice rank. As a reference value we take $2^{237}$, from the extractor in Theorem 1 of [quantum extraction for one lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md).

With no slack, node proofs of 300 kB and 900 kB then give mergeable proofs of about 3.0 MB and 6.7 MB. No slack is the optimistic case, since folding schemes typically extract only under a relaxed norm. The first figure falls to 2.6 MB for an extractor's time of $2^{128}$, and rises to 4.1 MB for a slack of $2^{20}$. Before it proves anything, a merger would expand about 400 GB of keys from a seed, and spend about 40 s of one core on the carrier and the fingerprints. The whole table of keys has about $2^{58}$ bytes. Depending on the node proof, the verifier may need a merge's keys for every live node.

The reader recovers only one leaf, so the theorem does not cover balance across leaves. We derive neither supply integrity (no value is created) nor spend authority (only approved spends pass) from it. The construction hides nothing, not even the shape of the graph. Merging stops at level $D$ or at about $W$ leaves, counted with repeats. A malicious merger can use up these allowances early, with a fake cut, padded levels or skewed probabilities, and so make a proof that is accepted but cannot be merged again.

The same walk also works with no oracle and no history, for languages that a trapdoor can decide. Theorem 4 (Sections I to K, extended in Section O) gives extraction at polynomial depth, with no bound fixed at setup. Its proofs are linear in the statement and the witness, up to a factor polynomial in the security parameter. It assumes LWE at every polynomial ratio of modulus to noise, a batch argument, hashes and leveled homomorphic encryption, all against non-uniform attackers. Its interest is asymptotic, as we compute proofs of about $2^{78}$ bytes before the batch argument is counted. Part 3 of the main theorem on [ranked records](../systems/ranked-records-ledger.md), proved by another method, is stronger in everything but proof size.

## Other ways through deep recursion

[Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) merge proofs from LWE with no oracle, letting the proof grow with the depth. So do [Döttling, Malavolta and Paneth](https://eprint.iacr.org/2026/003), [Paneth and Pass](https://eprint.iacr.org/2026/662), and [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), whose definitions Theorem 4 follows. The last of these papers also obtains proofs that stay compact at any depth, from obfuscation. [Datta et al.](https://eprint.iacr.org/2025/1546) and [Jain, Mathialagan and Waters](https://eprint.iacr.org/2026/2219) use obfuscation to the same end for incremental computation.

Another route is an idealized model in which extraction composes, as in the work of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646), [Megan Chen et al.](https://eprint.iacr.org/2023/587) and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/2086), who also [relate soundness at different depths](https://eprint.iacr.org/2025/1413). [Binyi Chen](https://eprint.iacr.org/2025/1905) keeps the oracle outside the proved relation, as we do, at constant depth. Section M makes closer comparisons.

## A. Notation

For an integer $q\ge 2$ and $`\xi\in\mathbb{Z}_q`$, we write $|\xi|$ for the absolute value of the *centered* representative, the one in $(-q/2,q/2]$. For an array, $|\cdot|$ is the largest such value. The Euclidean norm of an integer or real array is $\Vert\cdot\Vert$. The bracket $[\mathcal{E}]$ is 1 if $\mathcal{E}$ holds and 0 otherwise.

A *ternary* variable is $0,1,-1$ with probabilities $1/2,1/4,1/4$, and the entries of a ternary array are independent. For a positive definite $\Sigma$, the discrete Gaussian $`D_{\Sigma}`$ is the distribution on $\mathbb{Z}^r$ with weight $\exp(-\pi e^{\top}\Sigma^{-1}e)$. We write $`D_{\sigma}`$ for $\Sigma=\sigma^2I$, and call $\sigma$ its width. The smoothing parameter $`\eta_{\epsilon}(\mathbb{Z}^c)`$ is the least $\eta$ with $`\sum_{z\ne 0}\exp(-\pi\eta^2\Vert z\Vert^2)\le\epsilon`$.

A *test* outputs one bit. A function with values in $[0,1]$ is read as the test that outputs 1 with that probability. Real arithmetic and sampling are treated as exact.

## B. A walk that does not come back

The walk's position is $y$. At each level it takes a step $\rho\eta$, where $\eta$ is arbitrary and $\rho$ is ternary, and it is also disturbed by a bounded noise $\xi$. We want to say that a walk that is far from the origin stays far.

A sharp threshold for "far" does badly. Wherever it starts, a step is likely to end beyond the threshold once an entry of $\eta$ is more than twice the threshold. But an $\eta$ with $t$ slightly smaller entries can move each coordinate by about $2t$ thresholds. To allow for that in the worst case, the threshold would have to be multiplied at every level, and the modulus would be exponential in the depth.

So we measure closeness to the origin by a smooth *potential*, which is 1 within a radius $r$ and falls off like a power of the distance. When the dimension is large compared with the power, a random step of any length hardly raises the potential on average. This is the effect that lets a random walk escape in three dimensions. The radius then has to grow only by the noise, which is an additive amount per level.

Fix integers $u,u',t,\kappa\ge 1$. For $r>0$ and $a\in\mathbb{R}^u$ let

```math
\psi_r(a)=\min\left(1,\left(\frac{2r^2}{r^2+\Vert a\Vert^2}\right)^{\kappa}\right).
```

We run $u'$ walks side by side with the same $\rho$, as the columns of $`y\in\mathbb{Z}_q^{u\times u'}`$, and the farthest one counts. So let $g_r(y)$ be the minimum of $\psi_r$ over the centered columns of $y$. Let $r_0$ be the largest radius in use, $B$ a bound on the noise, and $R$ the size of $\eta$ above which a step counts as long. The two error terms are

```math
\epsilon_W=\exp(3\kappa/2-13u/80),\qquad\mathrm{far}=\left(\frac{2r_0^2}{r_0^2+R^2/4}\right)^{\kappa}.
```

**Lemma 1 (walk).** Let $`0<r\le r_0`$, $(4t+1)R\le q$ and $r^{+}=r+\sqrt{u}B$. Let $`y,\xi\in\mathbb{Z}_q^{u\times u'}`$ with $|\xi|\le B$, let $`\eta\in\mathbb{Z}_q^{t\times u'}`$, and let $\rho$ be ternary of size $u\times t$.

- (W0) *A larger radius absorbs the noise.* $`g_{r^{+}}(y+\xi)\ge g_r(y)`$, and $g_r(\xi)=1$ if $\sqrt{u}B\le r$.
- (W1) *A short step does not lead back.* If $4\epsilon_W\le\delta\le e^{-3}$, $\mathrm{far}\le\delta/2$ and $|\eta|\le R$, then $`1-g_{r^{+}}(y+\xi)\le(1+\delta)\,\mathbb{E}[1-g_r(y+\rho\eta)]`$.
- (W2) *A long step ends far away.* If $|\eta|>R$, then $`\mathbb{E}\,g_r(y+\rho\eta)\le 2^{-u}+\mathrm{far}`$, and $2^{-u}\le\epsilon_W$.
- (W3) *Random signs expose a large value.* Let $|z|>2b'$, and let $`\gamma_1,\ldots,\gamma_{u'}`$ be ternary and independent of $`(z,y_1,\ldots,y_{u'})`$, all in $`\mathbb{Z}_q`$. Then $|y_c+\gamma_cz|\le b'$ holds for all $c$ with probability at most $2^{-u'}$.
- (W4) *No step raises the mean potential by much.* For every $\eta$, $`\mathbb{E}\,g_r(y+\rho\eta)\le g_{r^{+}}(y+\xi)+\epsilon_W+\mathrm{far}`$.

The loss in (W1) is a factor, with no additive term. This is why Theorem 1 can afford a $\delta$ of order $1/D$, and so a logarithmic number of sentinels. Theorem 4 uses (W4) with negligible errors instead. (W3) is the case of a vector with one entry in the lemma behind approximate range proofs, Lemma 2.7 of [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284), who credit it to [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759), and to [Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2020/1448). Lean proves all five parts (Section N).

*Proof.* (W0). If a centered column of $y$ has norm $x$, that of $y+\xi$ has norm at most $x+\sqrt{u}B$. We have $(x+\sqrt{u}B)/(r+\sqrt{u}B)\le\max(1,x/r)$, and $\psi_r$ is a non-increasing function of $\Vert a\Vert/r$ that equals 1 on $[0,1]$.

(W3). Two neighboring values of $\gamma_c$ cannot both pass. So the values that pass lie in $`\{0\}`$ or in $`\{-1,1\}`$, and each of these sets has probability $1/2$.

(W2). Take an entry $`\eta_{kc}`$ above $R$, and fix $\rho$ outside column $k$. Apply (W3), with $u$ in place of $u'$ and $b'=R/2$, to column $c$ of $y+\rho\eta$. All its entries stay within $R/2$ with probability at most $2^{-u}$, and otherwise $g_r\le\mathrm{far}$. Finally $1/2\le e^{-13/80}$.

*The walk over the reals.* For (W1) and (W4) we first treat one column with no modulus. Let $a\in\mathbb{R}^u$, let $\eta\in\mathbb{R}^t$ be nonzero, and put

```math
a'=a+\rho\eta,\quad v=\Vert\eta\Vert^2/2,\quad N=\Vert a\Vert^2,\quad S=r^2+N,\quad S'=r^2+\Vert a'\Vert^2.
```

Let $\Upsilon=(2r^2/S)^{\kappa}$ be the potential before it is capped at 1. We make two claims:

- (i) $\mathbb{E}\psi_r(a')\le\Upsilon+\epsilon_W$;
- (ii) $\mathbb{E}\psi_r(a')\le\Upsilon$, if $\Upsilon\ge 1/2$ and $4\epsilon_W\le e^{-3}$.

We may assume $\epsilon_W\le 1$. The plan is to bound an exponential moment of $S'-S$, and then to bound the potential by an exponential.

The step in one coordinate, $z=\sum_k\rho_k\eta_k$, is symmetric. It has $\mathbb{E}z^2=v$, $\mathbb{E}z^4=3v^2-\sum\eta_k^4/4\le 3v^2$ and $\mathbb{E}e^{cz}=\prod\cosh^2(c\eta_k/2)\le e^{c^2v/2}$. So for $0\le\theta v\le 1/4$ we have $\mathbb{E}e^{-\theta z^2}\le 1-\theta v+\frac{3}{2}\theta^2v^2\le(1-13\theta v/40)^2\le e^{-13\theta v/20}$. By symmetry,

```math
\mathbb{E}e^{-\theta((a_j+z)^2-a_j^2)}=\mathbb{E}[e^{-\theta z^2}\cosh(2\theta a_jz)].
```

One factor falls and the other rises with $|z|$, so Chebyshev's association inequality bounds this by the product of their means. Multiplying over the $u$ independent coordinates gives

```math
\mathbb{E}e^{-\theta(S'-S)}\le\exp(2\theta^2vN-13u\theta v/20).
```

At $\theta_0=1/(4v)$, Markov's inequality turns this into the tail bound $`\Pr[S'-S<x]\le\exp(\theta_0S/2-13u/80+\theta_0x)`$.

Next, $1/(1+X)\le 2/3+e^{-3X}/3$ for all $X\ge-1/2$. For $X\le 0$, take four terms of the exponential series and use $(1+X)(1-X+\frac{3}{2}X^2-\frac{3}{2}X^3)=1+X^2(1-3X^2)/2\ge 1$. For $0\le X\le 1$, use $e^{-3X}\ge(1-X)^3$ and $(1+X)(1-X+X^2-X^3/3)=1+X^3(2-X)/3\ge 1$. For $X\ge 1$ the constant suffices. By convexity of the power, $(1+X)^{-\kappa}\le 2/3+e^{-3\kappa X}/3$. Now put $X=(S'-S)/S$, $\theta_1=3\kappa/S$ and $Z=\Upsilon(2/3+e^{-\theta_1(S'-S)}/3)$. Then $\psi_r(a')\le Z$ whenever $S'\ge S/2$.

Suppose first that $\theta_1\le\theta_0$, so that the step is small compared with $\sqrt{S}$. The exponent of the moment bound at $\theta_1$ is at most $\theta_1v(6\kappa-13u/20)\le 0$, so $\mathbb{E}Z\le\Upsilon$. Also $`\Pr[S'<S/2]\le e^{-13u/80}\le\epsilon_W`$, which gives (i). If $\Upsilon\ge 1/2$ and $`S'<S/2`$, then $Z\ge(2/3+e^{3/2}/3)/2>1$. So in that case $\psi_r(a')\le Z$ always, which gives (ii).

Now suppose that $`\theta_0<\theta_1`$. The step is then large enough that it almost always leads outward. Indeed $`\theta_0S<3\kappa`$, so $`\Pr[S'<S]\le\epsilon_W`$, and otherwise $\psi_r(a')\le\Upsilon$. This is (i). For (ii), $`\Pr[S'<S(1+1/\kappa)]\le e^3\epsilon_W\le 1/4`$, and otherwise $\psi_r(a')\le\Upsilon/(1+1/\kappa)^{\kappa}\le\Upsilon/2$. So the mean is at most $\Upsilon/2+1/4\le\Upsilon$.

The mean is also at most 1, so both claims hold with $\psi=\psi_r(a)$ in place of $\Upsilon$. Now assume the conditions of (W1). If $\psi\le 1/2$, then (i) gives $\mathbb{E}[1-\psi_r(a')]\ge(1-\psi)(1-2\epsilon_W)\ge(1-\psi)(1-\delta/2)$, and $(1+\delta)(1-\delta/2)\ge 1$. Together with (ii), this gives $1-\psi\le(1+\delta)\mathbb{E}[1-\psi_r(a')]$ in all cases.

(W1) and (W4). Let $|\eta|\le R$. Take the column that attains $g_r(y)$, with centered representative $a$. If the matching column of $\eta$ is zero, (W0) suffices. Otherwise, each coordinate moves by at most $tR$. If $|a_j|+tR\le q/2$ for all $j$, nothing wraps around the modulus, so $g_r(y+\rho\eta)\le\psi_r(a')$, and the walk over the reals with (W0) gives both claims. If not, some entry ends above $q/2-2tR\ge R/2$. Then $g_r(y+\rho\eta)\le\mathrm{far}$ for every $\rho$, which again gives both. For $|\eta|>R$, (W4) follows from (W2). ∎

## C. Gaussian noise

Removing a reader means using LWE to make its rows uniform again. There is an obstacle. Once the reader has been added to the sentinels, their noise is $y+\rho e$, where $y$ is their own noise and $e$ is the reader's. The reduction has to know this sum, which is a hint about $e$, while LWE wants $e$ to be fresh.

The way out is to split off a narrower Gaussian from $e$, in such a way that the sum does not depend on it. This is the method of [Genise, Micciancio, Peikert and Walter](https://eprint.iacr.org/2020/337), and of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623) in their reduction for Module-LWE with hints.

**Lemma 2 (convolution).** Let $\epsilon\le 1/3$, $`\sigma\ge\sqrt{2}\eta_{\epsilon}(\mathbb{Z}^c)`$ and $C\in\mathbb{Z}^{r\times c}$. Let $\Sigma\succ 0$ satisfy $\Sigma\succeq 2\sigma^2CC^{\top}$, and put $\Sigma'=\Sigma-\sigma^2CC^{\top}$. For independent $`e'\sim D_{\Sigma'}`$ and $`e''\sim D_{\sigma}`$ on $\mathbb{Z}^c$, the distribution of $e'+Ce''$ is within $3\epsilon$ of $`D_{\Sigma}`$.

*Proof.* First, $\Sigma'\succeq\Sigma/2\succ 0$. The probability of a point $e$ is proportional to $\sum_x\exp(-\pi\mathsf{q}(x))$, with $\mathsf{q}(x)=(e-Cx)^{\top}\Sigma^{\prime-1}(e-Cx)+\Vert x\Vert^2/\sigma^2$. We complete the square at $x_0=\sigma^2C^{\top}\Sigma^{-1}e$. There $e-Cx_0=\Sigma'\Sigma^{-1}e$, so the gradient vanishes and $\mathsf{q}(x_0)=e^{\top}\Sigma^{-1}e$. Hence

```math
\mathsf{q}(x)=e^{\top}\Sigma^{-1}e+(x-x_0)^{\top}P(x-x_0),\qquad P=I/\sigma^2+C^{\top}\Sigma^{\prime-1}C.
```

The first term gives the weight that we want, and it remains to show that the sum over $x$ of the second hardly depends on $e$. Since $\Sigma'\succeq\sigma^2CC^{\top}$, the matrix $\sigma\Sigma^{\prime-1/2}C$ has norm at most 1, so $P\preceq 2I/\sigma^2$. By Poisson summation the sum is $\det(P)^{-1/2}$ times a number within $`\sum_{z\ne 0}\exp(-\pi z^{\top}P^{-1}z)\le\epsilon`$ of 1. After normalizing, the two distributions have ratio at most $(1+\epsilon)/(1-\epsilon)\le 1+3\epsilon$ at every point. ∎

**Lemma 3 (fresh noise under a known sum).** Let $\epsilon\le 1/3$, $`\rho\in\{-1,0,1\}^{u\times t}`$, $`\sigma\ge\sqrt{2}\eta_{\epsilon}(\mathbb{Z}^t)`$ and $\sigma_2=2\sigma\sqrt{ut}$. Let $`y\sim D_{\sigma_2}`$ on $\mathbb{Z}^u$ and $`e\sim D_{2\sigma}`$ on $\mathbb{Z}^t$ be independent. There is a samplable pair $(z_1,z_2)$ such that, for an independent $`e''\sim D_{\sigma}`$, the distribution of $`(y+\rho e,\,e)`$ is within $3\epsilon$ of that of $`(z_1,\,z_2+e'')`$. In particular, $z_1$ is within $3\epsilon$ of $y+\rho e$ in distribution.

*Proof.* Let $C=(-\rho;I)$, where the semicolon stacks blocks, and let $\Sigma=\mathrm{diag}(\sigma_2^2I,4\sigma^2I)$. For $v=(v_1,v_2)$ we have $\Vert C^{\top}v\Vert^2\le 2ut\Vert v_1\Vert^2+2\Vert v_2\Vert^2$, so $\Sigma\succeq 2\sigma^2CC^{\top}$. By Lemma 2, $(y,e)$ is close to $`(e'_1-\rho e'',e'_2+e'')`$, and $e''$ cancels in $y+\rho e$. Put $`z_1=e'_1+\rho e'_2`$ and $`z_2=e'_2`$. ∎

A block-diagonal $C$ handles several instances of Lemma 3 at once. With $C=I$, Lemma 2 writes a Gaussian of any width at least $2\sigma$ as $`D_{\sigma}`$ plus an independent term that the reduction can sample. We also need tail bounds.

**Lemma 4 (tails).** Let $\xi_1,\ldots,\xi_N$ be independent. Let each be a signed sum of independent centered discrete Gaussians on $\mathbb{Z}$ whose squared widths sum to at most $\bar{\sigma}^2$. Then

```math
\Pr[|\xi_k|>\tau\bar{\sigma}]\le 2e^{-\pi\tau^2},\qquad\Pr[\Vert\xi\Vert>\bar{\sigma}\sqrt{N/\pi}]\le e^{-0.15N}.
```

For $d$ a power of two and a ternary $\gamma\in\mathbb{Z}[X]/(X^d+1)$, multiplication by $\gamma$ has operator norm at most $d$. If $d\ge 2$, the norm is above $\Omega$ with probability at most $2de^{-\Omega^2/d}$.

*Proof.* For $e\sim D_s$, completing the square shows that $\mathbb{E}\exp(2\pi\tau e)$ is $\exp(\pi s^2\tau^2)$ times the ratio of a shifted Gaussian sum to a centered one. That ratio is at most 1, by Poisson summation. So $\mathbb{E}e^{c\xi_k}\le e^{c^2v/2}$ with $v=\bar{\sigma}^2/(2\pi)$, and the first bound is Chernoff's. For a standard normal $\mathsf{n}$ we get $\mathbb{E}e^{\xi_k^2/4v}=\mathbb{E}e^{\xi_k\mathsf{n}/\sqrt{2v}}\le\mathbb{E}e^{\mathsf{n}^2/4}=\sqrt{2}$, so $\Pr[\Vert\xi\Vert^2>2vN]\le(2/e)^{N/2}$.

The operator norm is the largest $|\gamma(\zeta)|$ over the roots $\zeta$ of $X^d+1$, which for $d\ge 2$ form $d/2$ conjugate pairs. Since $`\sum_{k<d}\zeta^{2k}=0`$, the real and imaginary parts of $\gamma(\zeta)$ are ternary sums whose squared coefficients add up to $d/2$. So each has moment generating function at most $e^{c^2d/8}$, and exceeds $\Omega/\sqrt{2}$ in absolute value with probability at most $2e^{-\Omega^2/d}$. ∎

## D. The construction for Theorem 1

### D.1 Payloads, carriers and keys

Let $d$ be a power of two, possibly 1. We work in $\mathcal{R}=\mathbb{Z}[X]/(X^d+1)$ and $`\mathcal{R}_q=\mathcal{R}/q`$, for any $q$. Norms act on coefficients, and $\mathrm{ct}$ takes the constant coefficient of each entry. Each coefficient of $a^{\top}b$ is an inner product of the coefficients of $a$ with a signed permutation of those of $b$, so it is at most $`\Vert a\Vert\,\Vert b\Vert`$.

| Parameter | Meaning |
|-|-|
| $n$ | The rank of the Module-LWE secrets |
| $t$, $L$ | The rows and columns of a payload |
| $u$ | The number of sentinel rows |
| $u'$ | The number of random combinations of a carrier's columns that the reduction watches |
| $\mathsf{b}$ | The bits in a digit |
| $k$ | The digits in a residue modulo $q$, so $2^{\mathsf{b}k}\ge q$ |
| $k'$ | The digits in a payload coefficient, which has $p=2^{\mathsf{b}k'}$ values; we require $p>t$ |
| $D$, $f$, $W$ | The caps on level, on children per merge, and on weight |
| $\mu$ | The bits of precision in the probabilities that a merge declares |

**Payloads.** A *payload* is a node proof or wallet proof, written as a matrix $\pi=\Gamma_pz\in\mathcal{R}^{t\times L}$. Its digits $z$ lie in $[-2^{\mathsf{b}-1},2^{\mathsf{b}-1})$, and $\Gamma_p=I_t\otimes(1,2^{\mathsf{b}},\ldots,2^{\mathsf{b}(k'-1)})$ recombines them. The coefficients of $\pi$ range over $p$ consecutive integers, the *symbols*, and they determine $z$. A reader will see the payload scaled by $\Delta=\lfloor q/p\rfloor$, and distinct symbols have $|\Delta(s-s')|\ge\Delta$. The decoder $\mathsf{Dec}$ maps each coefficient to the symbol $s$ for which $\Delta s$ is nearest, so it returns $\pi$ from anything at distance less than $\Delta/2$ from $\Delta\pi$.

**Carriers.** A carrier has $h=n+u+2t$ rows. They are a *header* of $n$ rows, which will serve as the LWE matrix, the $u$ sentinel rows, and groups 0 and 1 of $t$ rows each, which make room for two readers. A carrier is given by its digits, as $`E=\Gamma e\in\mathcal{R}_q^{h\times L}`$, where $e\in\mathcal{R}^{hk\times L}$ and $\Gamma=I_h\otimes(1,2^{\mathsf{b}},\ldots,2^{\mathsf{b}(k-1)})$. Every $E$ has digits in $[-2^{\mathsf{b}-1},2^{\mathsf{b}-1}]$, of norm at most $2^{\mathsf{b}-1}\sqrt{dhkL}$. Let $\beta_e$ be at least this value. The digits of a payload and a carrier together fill $M=tk'+hk$ rows, and have norm at most $\beta_V$, where $\beta_V^2=\beta_e^2+2^{2\mathsf{b}-2}dtk'L$.

**Slots.** A merge of $f'\le f$ children divides the unit interval at points $`0=a_0<a_1<\cdots<a_{f'}=1`$. Child $c$ gets *slot* $c$, whose *width* $`a_c-a_{c-1}`$ will be the probability that the hidden path enters that child. The points lie on a floating-point *grid* $\mathcal{G}$. With $\omega_0=\lceil\log_2W\rceil$, it holds $0$, $1$ and all $2^{-j}(1+i2^{-\mu})$ with $1\le j\le\omega_0$ and $`0\le i<2^{\mu}`$. Rounding up to the grid multiplies any number in $[1/W,1]$ by at most $1+2^{-\mu}$.

**Keys.** The *key table* holds a uniform $`K[l,l',a]\in\mathcal{R}_q^{h\times M}`$ for each parent level $l$ and child level $l'$, with $`0\le l'<l\le D`$, and each $`a\in\mathcal{G}\setminus\{0\}`$. Put $K[l,l',0]=0$. For $1\le l\le D$ it also holds a uniform fingerprint key $J_l$, with $n+(u+t)u'$ rows and $hkL$ columns. Let $m$ be the total number of columns in the table.

**Fingerprints.** Let $\vec{e}$ stack the columns of $e$. The fingerprint $`\mathsf{An}_l(e)`$ consists of the first $n$ rows of $J_l\vec{e}$, its header, and of $\mathrm{ct}$ of the others. These bottom rows are indexed by pairs $(\alpha,c)$ with $c\le u'$. The index $\alpha$ ranges over $u$ *first* rows, which will serve the sentinels, and $t$ *second* rows, which will serve a reader.

A string $\mathrm{id}$ lists all the parameters, the table's seed, the network and the relations. Record hashes, message digests and keys have separate tags. Each key is expanded from $\mathrm{id}$, its tag and its indices, so one $\mathrm{id}$ has one table. We model the expansion as a separate ideal function, which a reduction programs once, before the run.

### D.2 Merging and verifying

Let $G$ be the random oracle and $\mathsf{h}$ an ordinary hash, which circuits may compute. To keep $G$ out of the circuits, we split the verification of a node proof in two. The verifier of the top proof derives every live node's challenges and collects them in that node's *record*. The parent proves the rest of the check, given the record.

An inner node has a statement $`\mathsf{x}=(\mathrm{id},l,(\eta_c,l_c,a_c)_{c\le f'})`$, where $l$ is its level, $l_c$ is the level of child $c$, and $\eta_c$ is the hash of that child's record (and not a step of the walk). It also has $\mathsf{r}$ digests of the prover's messages. A public algorithm computes the record from the table, $\mathsf{x}$, the digests, and the values of $G$ at points that spell out $\mathsf{x}$ and the digests in full. The record contains $\mathsf{x}$, the digests, the challenges, and any values derived from them outside the circuit. A leaf has level 0, and a record computed in the same way from its own statement and digests.

A payload parses as $\pi=(\mathsf{rec},F,\mathsf{body})$: a record, a fingerprint, and the rest of the proof. The second half of verification is $\mathsf{Chk}(\pi)$, a deterministic predicate that uses neither $G$ nor the table. A mergeable proof is a pair $(\pi,e)$. At a leaf, $e=0$, $F=0$, and $\pi$ is the wallet proof.

**The relation** $\mathfrak{R}$ has instance $(\text{table},\mathsf{x},F)$ and witness $`((\pi_c,e_c)_c,e)`$. Write $a_0=0$ and $V_c=(z_c;e_c)\in\mathcal{R}^{M\times L}$. There are three conditions.

1. Each $\pi_c$ is a payload with digits $z_c$ and level $l_c$, with $`\mathsf{h}(\mathsf{rec}_c)=\eta_c`$, and $\mathsf{Chk}(\pi_c)$ holds.
2. Each child's carrier is short and matches its fingerprint: $\Vert e_c\Vert\le\beta_e$, and $`F_c=\mathsf{An}_{l_c}(e_c)`$ if $l_c\ge 1$.
3. The new carrier has $\Vert e\Vert\le\beta_e$ and $`F=\mathsf{An}_l(e)`$, and

```math
\Gamma e=\sum_c(K[l,l_c,a_c]-K[l,l_c,a_{c-1}])V_c.
```

Each child meets the difference of the keys at the two ends of its slot. This lets the reduction choose a child before it knows the widths. It picks a hidden point of the unit interval and plants its message only in the keys above that point. The message then survives in exactly the slot that contains the point.

The node proof may be any complete system for $\mathfrak{R}$. From a witness, it outputs digests and a body such that $\mathsf{Chk}(\mathsf{rec},F,\mathsf{body})$ holds for the true record.

**The history** is a directed acyclic list of the live nodes, leaves included, with their digests. Each slot holds $a_c$, and either points to a listed child or is *cut* and holds only $(\eta_c,l_c)$. Many slots may point to one child. The *mass* of a leaf $N$ under a node $v$ is the probability of reaching $N$ from $v$. That is, $`\mathrm{mass}_v(N)`$ is $[v=N]$ if $v$ is a leaf, and otherwise it is the sum, over the live slots of $v$, of the slot's width times $`\mathrm{mass}_c(N)`$.

**Verify** takes a history and $(\pi,e)$.

1. At every live inner node, check that $f'\le f$, that $`0=a_0<\cdots<a_{f'}=1`$ lie on the grid, and that $l=1+\max_cl_c\le D$. These checks run over all slots, cut or not.
2. Derive all live records from the bottom up, with $`\eta_c=\mathsf{h}(\mathsf{rec}_c)`$ in each live slot.
3. Check that the top has level $l_T\ge 1$ and that $\pi$ is a payload carrying the top's record. Check $\mathsf{Chk}(\pi)$, $\Vert e\Vert\le\beta_e$ and $`F=\mathsf{An}_{l_T}(e)`$.
4. Check that $`\mathrm{mass}_{\mathrm{top}}(N)\ge 1/W`$ for every live leaf $N$.

Two of these checks are easy to overlook. Without the bound on $e$, a long $e$ would solve $\Gamma e=E$ with any fingerprint. Without the order check on cut slots, a merger could use the points $0,1/2,0,1$ and repeat a live child as a cut of negative width. The two terms would cancel, and the carrier would forget that child.

**Merge** gives each child a width roughly in proportion to its *weight*. The weight $w(v)$ is 1 for a leaf or a node with no live slot. Otherwise it is the maximum, over the live slots, of the child's weight $w_c$ divided by the slot's width. Sort the children so that $`w_{f'}`$ is largest, and put

```math
\mathsf{g}=(1+2^{-\mu})^{f-1},\qquad S=w_{f'}+\mathsf{g}\sum_{c<f'}w_c.
```

For $`c<f'`$, let $a_c$ be $`a_{c-1}+w_c/S`$ rounded up to the grid. The factor $\mathsf{g}$ leaves room for this rounding. Then compute $E$, its digits, $F$ and the node proof. No interaction is needed.

**Cut** replaces a pointer by $(\eta_c,l_c)$, with no proving.

**Lemma 5 (completeness).** Let $\alpha=1+\log_2\mathsf{g}$, and let $N(v)$ count the leaves under $v$ with multiplicity, cut ones included. Honest merges and cuts are accepted as long as the level is at most $D$ and $N(\mathrm{top})^{\alpha}\le W$.

*Proof.* Following one live path shows that every live leaf under $v$ has mass at least $1/w(v)$. A cut neither raises $w$ nor changes a record. So it suffices to show, by induction, that each merge has ordered slots and $w(v)\le S\le N(v)^{\alpha}$.

Put $x_c=w_c^{1/\alpha}\le N(c)$ and $x=\sum x_c$. For $`c<f'`$ we have $x\ge 2x_c$, so $x_cx^{\alpha-1}\ge\mathsf{g}w_c$. Also $`x_{f'}x^{\alpha-1}\ge w_{f'}`$, and summing gives $x^{\alpha}\ge S$. Hence $S\le W$ and $w_c/S\ge 1/W$, so each rounding costs a factor of at most $1+2^{-\mu}$. It follows that $`a_{f'-1}\le\mathsf{g}\sum_{c<f'}w_c/S=1-w_{f'}/S`$. Every slot, including the last, therefore has width at least $w_c/S$. ∎

## E. The attacker and the assumptions

The attacker $\mathcal{A}$ is a unitary circuit of size $T$ that makes $Q$ queries to $G$. The oracle is held in a register $H$ and simulated exactly, by [Zhandry's](https://eprint.iacr.org/2018/276) method of recording quantum queries. The attacker reads the table from quantum-addressable memory. We count Verify as part of $\mathcal{A}$, whose output registers hold the history, all derived records, $\pi$, $e$ and the name of a live leaf. The event of interest, $\mathsf{E}$, is an efficient predicate of these outputs and the table that implies acceptance.

The table, the secrets and the noise sit in classical registers. All operators are diagonal in these registers, so squared norms average over them. We write $T_K$ for the time to sample a table, and $T'$ for $T$ plus two decodings and a test. Times count one access to the table or to a cell of $H$ as one step, so the assumptions are taken against algorithms with quantum RAM for both. On plain gates, [keeping $H$](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) can square a reduction's time, and Section L.1 gives the effect on sizes.

There are three computational errors, and an advantage at a given time is the maximum over the reductions written below.

- $\mathrm{Adv}$ is the Module-LWE advantage in telling $(A,s^{\top}A+e)$ from uniform. Here $`A\in\mathcal{R}_q^{n\times m}`$ and $s$ are uniform, and the coefficients of $e$ come from $`D_{\sigma}`$.
- $\mathrm{CR}$ is the probability of finding a collision of $\mathsf{h}$ in time $T_K+T'$.
- $\chi$ is the *collapsing gap* of the hash $e\mapsto A\vec{e}$ on $\Vert e\Vert\le\beta_e$, for a uniform $`A\in\mathcal{R}_q^{n\times hkL}`$. Collapsing is a quantum strengthening of collision resistance. The attacker sends a classical image and a register that holds valid preimages, and gets the register back, either measured or not. The gap is the difference between its probabilities of output 1. Lemma 6 bounds it by Module-LWE.

What we ask of the node proof is adaptive knowledge soundness for one node. Whenever a prover outputs an accepted payload with its true record, an extractor should find a witness, except with probability $\beta$. We ask for the extractor as a unitary, because the proof will run it backward.

**Interface $\mathsf{X}(\beta,t_X)$.** Take any sampler of time $T_K$ for a table and a side string. Take any $\mathcal{A}'$ of size $T'$ that reads both and makes $Q$ queries, and let $\phi$ be its final state. Let $\Pi$ project on the conjunction of two events. One is an efficient predicate of the outputs. The other is that named registers hold $\pi=(\mathsf{rec},F,\mathsf{body})$, where $\mathsf{Chk}(\pi)$ holds and $\mathsf{rec}$ is the true record of an inner node under $H$. Let $v$ be $\Pi\phi$ with $(\mathsf{x},F)$ copied to a fresh ancilla register $\mathsf{anc}$, and let $\mathsf{S}$ project on "a register holds a witness of $\mathfrak{R}$ for the content of $\mathsf{anc}$". The interface requires a unitary $U$ with

```math
\Vert(1-\mathsf{S})Uv\Vert^2\le\beta.
```

It must be built from $\mathcal{A}'$ and $\Pi$ alone, read no classical data except the table and the side string, and be diagonal in $\mathsf{anc}$. Preparing $\mathsf{S}Uv$ takes time $t_X$.

The extractor need not restore the prover's state. For instance, take any strict-time extractor that first measures $\Pi$ and a string containing $(\mathsf{x},F)$, and then fails with absolute probability $\beta$. Replacing its measurements by copies to ancillas gives $U$, since the earlier copy in $\mathsf{anc}$ only repeats the first measurement and is never touched.

If a node proof extracts only under a relaxed norm bound, as folding schemes typically do, then $\beta_e$ is the relaxed bound in Sections E and F, while completeness and Verify keep the honest one. Only this norm may be relaxed. The payloads' digits must come out in their exact range, and the carriers' digits as short vectors, not as short vectors divided by a ring element.

[Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) and [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968) derive collapsing for hashes of this kind from LWE and Module-LWE. We use the following form.

**Lemma 6 (collapsing).** Let $M'=dhkL$, $\beta_e\le q/8$ and $\varsigma=q\sqrt{\ln 2}/(2\pi\beta_e)\ge 1$. Then

```math
\chi\le 4\mathrm{Adv}'+4M'e^{-\pi^2\varsigma^2},
```

where $\mathrm{Adv}'$ is the Module-LWE advantage for rank $n$, $hkL$ samples, and noise of weight $e^{-j^2/2\varsigma^2}$ at the integer $j$.

The idea is to apply a phase that is linear in the preimage, with the LWE challenge as its coefficients. Uniform coefficients have the same effect as a measurement. With LWE samples, the secret contributes the same phase to every preimage, and only the noise disturbs the state. Two preliminary measurements cancel that disturbance almost exactly, at the price of a factor 4.

*Proof.* Read $A$ as an integer matrix acting on vectors of $M'$ coefficients. Its transpose is multiplication by the conjugate transpose of $A$, which is uniform, so LWE samples for this integer matrix are Module-LWE samples. Now apply Theorem 3 of [quantum extraction for one lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md), which carries out the reduction just described, with modulus $q$, radius $\beta_e$, center 0 and noise $\varsigma$. Its factor on the advantage is $\exp(8\pi^2\varsigma^2\beta_e^2/q^2)=4$.

That theorem is stated for an odd prime modulus and a uniform matrix. But its proof needs only two facts about them: that valid preimages are distinct modulo $q$, which follows from $\beta_e\le q/8$, and that the secret cancels between preimages of one image. So it holds for any $q$, and for ring keys. ∎

## F. Reading one leaf

### F.1 Parameters and statement

Let $\delta\le\min(1/100,1/(4D))$ be the fraction that the walk may lose at one level. Fix $\kappa\ge 1$, $u\ge 6.4(\ln(4/\delta)+1.5\kappa)$ and $u'\ge\log_2(1/\delta)$. For example, $D=64$ and $\kappa=1$ allow $u=54$ and $u'=8$.

For the noise, fix $\epsilon\le 1/3$, $`\sigma\ge\sqrt{2}\eta_{\epsilon}(\mathbb{Z}^{(u+t)u'})`$ and $\sigma_2=2\sigma\sqrt{ut}$. Fix $\Omega\le d$, a bound on the operator norm of a ternary ring element. The next three numbers will bound the noise that the sentinels gain in one merge, the noise in reading a fingerprint, and the noise that a reader gains in one merge:

```math
B_K=4f\sigma\sqrt{t(u+D)dML/\pi}\,\Omega\beta_V,\quad B_J=2\sigma\sqrt{t(u+1)dhkL/\pi}\,\beta_e,\quad B_x=4f\sigma\sqrt{dM/\pi}\,\beta_V.
```

From them we get the walk's noise, its radius at level $i$, and the size of a long step. We also get $\Lambda$, above which a difference between carriers is likely to cause a long step:

```math
B=B_K+2B_J,\quad r_i=(D-i+1)\sqrt{u}B,\quad R=2r_0\sqrt{2(2/\delta)^{1/\kappa}-1},\quad\Lambda=2(R+B).
```

The modulus must be large enough that a difference of at most $\Lambda$ does not affect decoding, so we require $\Delta>2(\Lambda+B_x)$. Then $4\epsilon_W\le\delta$, $\mathrm{far}=\delta/2$ and $q\ge p\Delta>(4t+1)R$, and Lemma 1 applies to $`g_i=g_{r_i}`$. The statistical errors are

```math
\epsilon_{\mathrm{st}}=3\epsilon dm,\qquad\nu=hu'm\,e^{-0.15dhk}+2dLu'e^{-\Omega^2/d},
```

where the last term is left out if $\Omega=d$.

**The hidden path.** Let $\theta_1,\ldots,\theta_D$ be uniform on the multiples of $2^{-\omega_0-\mu}$ in $[0,1)$. Slot $c$ of a node at level $l$ is *on* if $`a_{c-1}\le\theta_l<a_c`$. By the order check, exactly one slot is on. The *path* starts at the top and follows the slots that are on. Let $`\mathsf{A}^{*}`$ be the event that $\mathsf{E}$ holds, and the path is live and ends in the named leaf.

**Planting.** A *dual* is a secret row vector that multiplies a key from the left, and a *bank* is a matrix of duals. Let a bank $w$ have an identity block opposite some rows of a key $K$. It is *planted with message $\mathsf{m}$* if those rows are solved from

```math
wK=\mathsf{m}+\text{noise},
```

with noise that is independent over columns and coefficients. Rows with no dual are uniform, and to *free* a row is to make it uniform again. If $w$ is uniform on the header, the solved rows are in essence LWE encryptions of the message.

**Readers.** The *reader of index $i$* is a bank $`x\in\mathcal{R}_q^{t\times h}`$. It has $-S_x$ on the header, with $S_x$ uniform, $I_t$ on group $i\bmod 2$, and 0 elsewhere. It is planted on every $K[l,l',a]$ with $l>i$, with noise $`D_{2\sigma}`$. The message has one block for the child's payload digits and one for its carrier digits:

- if $l'\le i$, it is $`[\theta_l<a]\,(\Delta\Gamma_p,0)`$, which stops and outputs the child's payload;
- if $l'>i$, it is $`[\theta_l<a]\,(0,x\Gamma)`$, which goes on into the child's carrier.

The *extraction setup* plants the reader of index 0 and nothing else. The extractor outputs $\mathsf{Dec}(xE)$, where $E=\Gamma e$ is the top carrier. It is *straight-line*, using one run of the attacker and no rewinding. The sentinels and the node proof's extractor appear only in the analysis.

**Theorem 1 (reading one leaf).** Assume that the node proof meets $\mathsf{X}(\beta,t_X)$. Take $\mathrm{Adv}$ and $\chi$ at time $T_K+2t_X+T'$, and put

```math
\varepsilon_1=\mathrm{CR}+5(\beta+\chi+\nu)+8(u+t)u'\mathrm{Adv}+9\epsilon_{\mathrm{st}}.
```

- (a) A test of time at most $2t_X+T'$, even given $\theta$, tells the extraction setup's table from a uniform one with advantage at most $`t\,\mathrm{Adv}+\epsilon_{\mathrm{st}}`$.
- (b) Call the extractor's output *right* if it is a wallet proof that carries the named leaf's true record and passes $\mathsf{Chk}$. In the extraction setup, the probability that $`\mathsf{A}^{*}`$ holds and the output is not right is at most $2.2(D+1)\varepsilon_1$.
- (c) If $\mathsf{E}$ has probability $b$ under the uniform table, then in the extraction setup, $\mathsf{E}$ holds and the output is right with probability at least $b/W-2.2(D+1)\varepsilon_1$.
- (d) For a classical $\mathcal{A}$, the same holds with $\chi=0$, with classical advantages, and with $\mathsf{X}$ replaced by a classical extractor that keeps the outputs of its first run.

Soundness follows at once. If $\mathsf{E}$ implies that the named leaf's statement is false, then $b/W$ is at most $2.2(D+1)\varepsilon_1$ plus the wallet proof's adaptive soundness error, at time $T_K+T'$ and $Q$ queries. Since $\mathsf{E}$ is efficient, this covers a false statement that is fixed before the table, or one that a trapdoor independent of the table shows to be false. The wallet proof's error has to be below $b/W$ too, and Section L.1 says what that asks of it.

The top mergeable proof can also be replaced by a final proof of it that has a straight-line extractor, with error $\kappa_s$ under the uniform table. An extractor inside a quantum $\mathcal{A}$ cannot read the queries to $G$, so the final proof needs an oracle (a separate domain of $G$ will do) or a key of its own. Put that oracle or key and the extractor into $\mathcal{A}$, which adds their time to $T$, and put the extractor's success into $\mathsf{E}$. Then $b$ becomes $b-\kappa_s$.

### F.2 The worlds

The proof passes through a sequence of *worlds*, each of which is a way to plant the table. In world $i$, readers $0$ to $i-1$ have been merged into the sentinels and removed, and reader $i$ is present.

World $i$, for $0\le i\le D$, draws $\theta$, a ternary $\gamma\in\mathcal{R}^{L\times u'}$, and ternary $`\rho_0,\ldots,\rho_{i-1}\in\mathbb{Z}^{u\times t}`$. Put $`\bar{\rho}(j_0,j_1)=\sum_{j_0\le j<j_1}\rho_j`$. A fingerprint is too short to tell us everything that a bank sees in a carrier, so we settle for the hidden projection

```math
\varphi(Z)=\mathrm{ct}(Z\gamma),
```

which commutes with integer matrices on the left. The world plants three families of duals.

**The reader** is $x$, of index $i$.

**The sentinels** are $\omega^{(l)}=(-S^{(l)},I_u,\rho^{[0]},\rho^{[1]})$ for $1\le l\le D$, and $\omega^{(0)}=0$. The $S^{(l)}$ are independent and uniform, and $\rho^{[s]}$ is the sum of the $\rho_j$ with $`j<\min(l,i)`$ and $j\equiv s\bmod 2$. On $K[l,l',a]$, the bank $\omega^{(l)}$ has the message

```math
[\theta_l<a]\,\big(\Delta\bar{\rho}(l',\min(l,i))\Gamma_p,\ \omega^{(l')}\Gamma\big).
```

So the sentinels pass on whatever the child's sentinels saw, and add the child's payload, times $\rho_j$, for each merged reader $j$ that would have stopped at that child. Their noise is $`y+\sum_{j<\min(l,i)}\rho_je_j`$, with $`y\sim D_{\sigma_2}`$ and $`e_j\sim D_{2\sigma}`$. Group rows are solved first, and then sentinel rows.

**The fingerprint duals** are planted on $J_l$ for $1\le l\le i$. Given a bank $w$ that acts on carriers, a *fingerprint bank for $(w,c)$* is one with the message $`(\gamma_{1c}w\Gamma,\ldots,\gamma_{Lc}w\Gamma)`$. From the fingerprint of a carrier $E$ it recovers column $c$ of $\varphi(wE)$, up to noise. For each $c\le u'$ we plant a fingerprint bank $v_c^{(l)}$ for $(\omega^{(l)},c)$. It has a uniform secret on the header, $I_u$ on the first rows $(\cdot,c)$, $`\rho_{l-1}`$ on the second rows $(\cdot,c)$, and noise $`y+\rho_{l-1}e`$, with $`y\sim D_{\sigma_2}`$ and $`e\sim D_{2\sigma}`$.

What these banks read from a fingerprint $F$ is its *phase*, the matrix $`\mathrm{ph}^{(l)}(F)\in\mathbb{Z}_q^{u\times u'}`$ whose column $c$ is $\mathrm{ct}(v_c^{(l)}F)$. Fingerprint duals have integer entries on the bottom rows, so the constant coefficients that $F$ keeps there are enough. The phase is thus defined for every $F$, and at $`F=\mathsf{An}_l(e)`$ its columns are $\mathrm{ct}(v_c^{(l)}J_l\vec{e})$. Put $\mathrm{ph}^{(0)}=0$.

Now we can define the walk. On $`\mathsf{A}^{*}`$, let $`\mathsf{v}_i`$ be the highest node on the path whose level is at most $i$, and let $\lambda_i$ be its level. The *view* $\pi_i$ is what we read for that node. It is the top payload $\pi$ if $l_T\le i$, and $\mathsf{Dec}(xE)$ otherwise. Let $F_i$ be its fingerprint field, and let $`\mathsf{valid}_i`$ say that $\pi_i$ carries the record of $`\mathsf{v}_i`$ and passes $\mathsf{Chk}$. The walk's position is what the sentinels see in the top carrier, less what they ought to see according to the view:

```math
\mathsf{e}_i=\varphi(\omega^{(l_T)}E)-\mathrm{ph}^{(\lambda_i)}(F_i)-\bar{\rho}(\lambda_i,\min(l_T,i))\,\varphi(\Delta\pi_i).
```

We score a run by $`\Psi_i=1-[\mathsf{valid}_i]\,g_i(\mathsf{e}_i)`$. The score is 1 if the view is invalid, and otherwise it rises from 0 toward 1 as the position moves away from the origin. Let $`P_i=\mathbb{E}[\mathsf{A}^{*}\Psi_i]`$ in world $i$. Then $P_0$ bounds the probability that extraction fails on $`\mathsf{A}^{*}`$ in world 0, while the verifier's own checks make $P_D$ almost zero. The task is to show that $P_i$ is not much larger than $`P_{i+1}`$.

We compare the two in a *joint world* $i^{+}$, for $`i<D`$, in which both readers are present. It adds to world $i$ the reader $x'$ of index $i+1$. On $`J_{i+1}`$ it adds two fingerprint banks for each $c$. The bank $v_c^o$ is for $(\omega^{(i+1)},c)$, with $I_u$ on the first rows and noise $`D_{\sigma_2}`$. The bank $v_c^x$ is for $(x,c)$, with $I_t$ on the second rows and noise $`D_{2\sigma}`$. Their phases are $\mathrm{ph}^o$ and $\mathrm{ph}^x$.

The *cost* of a hop between worlds is the most that it changes the probability of a test. A reader's message contains the reader itself, which looks circular. But the message is linear in the secret, and that amounts to a known shift of the LWE matrix, so plain Module-LWE suffices.

**Lemma 7 (hops).** For tests that do not read the secrets or the noise of the family being switched:

- (a) planting a reader that no other family's message reads costs $`t\,\mathrm{Adv}+\epsilon_{\mathrm{st}}`$;
- (b) planting all the sentinels of world 0 costs $`u\,\mathrm{Adv}+\epsilon_{\mathrm{st}}`$;
- (c) going from world $i$ to $i^{+}$ costs $`a_1=(t+(u+t)u')\mathrm{Adv}+\epsilon_{\mathrm{st}}`$;
- (d) making all the $J_l$ uniform in world $i^{+}$ costs $`\mathsf{H}=(u+t)u'\mathrm{Adv}+\epsilon_{\mathrm{st}}`$.

*Proof.* Apply Lemma 2 with $C=I$, once for each coefficient of each column, to write the noise as $`e''\sim D_{\sigma}`$ plus a known term. Then switch one row at a time.

Let $A$ be a key's header, and let $\Gamma'$ be the header rows of $(0,\Gamma)$. A reader's row equals $s^{\top}(A-\iota\Gamma')+\text{known}+e''$, where $`\iota\in\{0,1\}`$ is known from $\theta$ and the key's indices. The reduction sets $A$ to its challenge matrix plus $\iota\Gamma'$, which is uniform, and solves all other rows itself.

For sentinel row $\alpha$, one LWE secret serves all the levels. Write $`S_{\alpha}^{(l)}=s+s_l`$ with known uniform $s_l$. The secrets stay independent and uniform, and at every level the row is again $s^{\top}(A-\iota\Gamma')+\text{known}+e''$. For fingerprint row $(\alpha,c)$, use the same shift over the levels; its message is known. In (c) the two families lie on disjoint columns, so $`\epsilon_{\mathrm{st}}`$ is paid once. ∎

The next hop is the one that keeps the carrier small. We add reader $i$ to the sentinels and then remove it, and what is left is world $i+1$.

**Lemma 8 (merging a reader).** In world $i^{+}$, draw a fresh ternary $\rho_i$. Put $\omega^{\prime(l)}=\omega^{(l)}+\rho_ix$ for $l>i$ and $\omega^{\prime(l)}=\omega^{(l)}$ otherwise, and put $v_c^{(i+1)}=v_c^o+\rho_iv_c^x$. Let a test read none of the noise and, among the secrets, only $\theta,\gamma,\rho_0,\ldots,\rho_i,x',\omega'$ and the $v^{(l)}$ with $l\le i+1$. Then its probabilities here and in world $i+1$ are within $`a_2=(t+tu')\mathrm{Adv}+2\epsilon_{\mathrm{st}}`$.

*Proof.* The new duals have the shape of world $i+1$. Their secrets are uniform, and independent of those of $x$ and $v^x$.

Their messages are sums of the old ones, and these sums are the messages of world $i+1$. On $K[l,l',a]$ with $l>l'>i$, the sum is $`[\theta_l<a]\,(0,\omega^{\prime(l')}\Gamma)`$, and $\bar{\rho}$ is an empty sum. With $l>i\ge l'$, the sum $\bar{\rho}(l',i)$ gains the term $\rho_i$. Keys with $l\le i$ are unchanged. On $`J_{i+1}`$, the sum is the message for $\omega^{\prime(i+1)}$.

So the sentinel rows and the first rows can be solved from the new duals. Their noise is the old noise plus $\rho_ie$, where $e$ is the noise of $x$ or $v^x$. The old $\omega^{(l)}$ with $l>i$ then occur nowhere. Apply Lemma 3 to every coefficient of these columns. The new duals now have noise $z_1$ plus the older terms, while $x$ and $v^x$ have noise $z_2+e''$ with $e''$ fresh.

Free the $tu'$ rows of $v^x$ first, as their messages are known from $x$. After that, $S_x$ occurs only in the rows of $x$, and we free these as in Lemma 7. Finally, replace $z_1$ by $y+\rho_ie$ with fresh $y$ and $e$. ∎

It remains to check that the duals read what they should from a single correct merge.

**Lemma 9 (noise).** In worlds $i^{+}$ and $D$, the noise and $\gamma$ are *good* except with probability $\nu$, meaning that the following hold for all inputs at once.

- For $\Vert e\Vert\le\beta_e$, the fingerprint banks for $w$ on $J_l$ give $`\mathsf{An}_l(e)`$ a phase within $B_J$ of $\varphi(w\Gamma e)$.
- In world $i^{+}$, let a witness satisfy $\mathfrak{R}$ at level $i+1$, with ordered slots, levels $l_c\le i$, and slot $`c^{*}`$ on. Then $`|x\Gamma e-\Delta\pi_{c^{*}}|\le B_x`$, and $\varphi(\omega^{(i+1)}\Gamma e)$ is within $B_K$ of $`\varphi(\omega^{(l_{c^{*}})}\Gamma e_{c^{*}})+\bar{\rho}(l_{c^{*}},i)\varphi(\Delta\pi_{c^{*}})`$.

*Proof.* There are at most $hu'm$ rows of noise, each with at least $dhk$ coefficients. Their squared widths are at most $4\sigma^2t(u+D)$ for sentinels, $4\sigma^2t(u+1)$ for fingerprint duals, and $4\sigma^2$ for readers. Apply Lemma 4 to these rows and to the entries of $\gamma$. The first claim then follows by Cauchy–Schwarz.

For the second, $`[\theta_{i+1}<a_c]-[\theta_{i+1}<a_{c-1}]=[c=c^{*}]`$, so only the message of slot $`c^{*}`$ survives. The noise is a sum of at most $2f$ terms $\xi V_c$, where $\xi$ is a row of noise. Each coefficient of $\xi V_c$ is at most $\Vert\xi\Vert\beta_V$. Summing over the columns $V_c[j]$, each entry of $\varphi(\xi V_c)$ is at most $`\Vert\xi\Vert\,\Omega\sum_j\Vert V_c[j]\Vert\le\Vert\xi\Vert\,\Omega\sqrt{L}\beta_V`$. ∎

### F.3 One level

We work in world $i^{+}$, with $\rho_i$ drawn. Let $`\pi'=\pi_{i+1}`$ be the view of $x'$, and $F'$ its fingerprint field. Evaluate $`\mathsf{e}_{i+1}`$ and $`\Psi_{i+1}`$ with the merged duals of Lemma 8, and let $`P'=\mathbb{E}[\mathsf{A}^{*}\Psi_{i+1}]`$ in this world. Whatever the attacker outputs on $`\mathsf{A}^{*}`$, linearity gives

```math
\mathsf{e}_{i+1}=y+\rho_i\eta.
```

The values of $y$ and $\eta$ depend on how the path passes level $i+1$.

- *Top.* The path starts below that level: $l_T\le i$. Both views are $\pi$, and $`y=\mathsf{e}_i`$ and $\eta=0$.
- *Node.* The path has a node there: $`\lambda_{i+1}=i+1`$. Then $y=\varphi(\omega^{(l_T)}E)-\mathrm{ph}^o(F')$ and $\eta=\varphi(xE)-\mathrm{ph}^x(F')$.
- *Skip.* The path jumps over it: $`\lambda_{i+1}\le i<l_T`$, so $`\mathsf{v}_{i+1}=\mathsf{v}_i`$. Then $y$ is the formula for $`\mathsf{e}_i`$ evaluated at $\pi'$, and $\eta=\varphi(xE-\Delta\pi')$.

In the last two cases, $\eta$ is the difference between what $x$ sees in the top carrier and what it ought to see according to $\pi'$. Two events matter.

- $\mathsf{N}$ is a long step: $`\mathsf{A}^{*}`$ and $`\mathsf{valid}_{i+1}`$ hold, and $|\eta|>R$.
- $\mathsf{F}$ is a fault without a long step: $`\mathsf{A}^{*}`$ and $`\mathsf{valid}_{i+1}`$ hold and $|\eta|\le R$, but $`\mathsf{valid}_i`$ fails or $`|\mathsf{e}_i-y|>B`$.

The table, the outputs, $y$, $\eta$, $`\mathsf{e}_i`$ and these events are all independent of $\rho_i$, so we can fix them and average over $\rho_i$. If $`\mathsf{valid}_{i+1}`$ fails, then $`\Psi_{i+1}=1`$. On $\mathsf{N}$, (W2) gives $`\mathbb{E}_{\rho}\Psi_{i+1}\ge 1-\delta`$. Everywhere else outside $\mathsf{F}$, (W1) gives $`\Psi_i\le(1+\delta)\mathbb{E}_{\rho}\Psi_{i+1}`$. Hence

```math
\mathbb{E}[\mathsf{A}^{*}\Psi_i]\le\frac{P'}{1-\delta}+\Pr\mathsf{F},\qquad\Pr\mathsf{N}\le\frac{P'}{1-\delta}.
```

It remains to bound $\Pr\mathsf{F}$, and this is where the node proof's extractor comes in. It finds a correctly formed carrier $E'$ for the node, in which $x$ sees a valid child. So, barring a collision or bad noise, a fault means that $x$ sees something very different in $E$. In a fault without a long step, the projection $\varphi$ has missed that difference. But the projection is hidden, so for every miss there are about $1/\delta$ hits or more, and each hit is a long step.

**Lemma 10 (faults cause long steps).** With $\delta'=\delta/(1-\delta)$,

```math
\Pr\mathsf{F}\le 2\delta'\Pr\mathsf{N}+\mathrm{CR}+5(\beta+\chi+\nu)+5.07\mathsf{H}.
```

*Proof.* We use one fact about the projection twice. When all the $J_l$ are uniform, $\gamma$ occurs nowhere in the table. Let $Z$ then be independent of $\gamma$, with $|Z|>\Lambda$. A large coefficient of $Z$ meets one ternary coefficient in each column of $\gamma$. Fix all the others. By (W3), for $b'\le R+B$, the event $|\varphi(Z)|\le b'$ has probability at most $\delta$, and hence at most $\delta'$ times that of its complement.

In the top case, $\mathsf{F}$ is empty.

*Skip.* Let $Z=xE-\Delta\pi'$. If $|Z|\le\Lambda$, then $\pi_i=\pi'$, so $`\mathsf{valid}_i`$ holds and $`\mathsf{e}_i=y`$. Thus $\mathsf{F}$ implies the test "$`\mathsf{A}^{*}`$, $`\mathsf{valid}_{i+1}`$, skip, $|Z|>\Lambda$ and $|\varphi(Z)|\le R$". This test reads no noise, and no secrets but $\theta,x,x',\gamma$. With its last clause negated, it implies $\mathsf{N}$. So we free the fingerprint keys by Lemma 7(d), apply the fact, and plant them again. This part of $\mathsf{F}$ has probability at most $\delta'\Pr[\mathsf{N},\text{skip}]+(1+\delta')\mathsf{H}$.

*Node, with a collision.* If the record in $\pi_i$ differs from that of $`\mathsf{v}_i`$ but has the same hash, we have a collision. This costs $\mathrm{CR}$.

*Node, without a collision.* We need to compare the extracted carrier with the top one, but a quantum extractor may destroy the attacker's outputs. So we run the extractor, copy the carrier that it finds, and run it backward. The fingerprint is a collapsing hash of that carrier, so the copying goes almost unnoticed.

Let $\mathcal{A}'$ be $\mathcal{A}$ followed by writing $\pi'$, with side string $`(\theta,S_{x'})`$. Let $\Phi$ be the predicate "$`\mathsf{A}^{*}`$, node and $`\mathsf{valid}_{i+1}`$" on the registers, including all the checks of Verify that need no oracle. Under $\Phi$, the slot $`c^{*}`$ that is on at $`\mathsf{v}_{i+1}`$ has $`\eta_{c^{*}}=\mathsf{h}(\mathsf{rec}_{\mathsf{v}_i})`$ and $`l_{c^{*}}=\lambda_i`$. In the state $\phi$ the written records are true, so $\Pi\phi=\Phi\phi$. Take $v$, $U$ and $\mathsf{S}$ from the interface.

Let $\Phi^{=}$ add to $\Phi$ the clause "the statement and fingerprint in $\pi'$ equal $\mathsf{anc}$". Let $`\mathsf{F}_x`$ be "$`\Phi^{=}`$, $\mathsf{F}$ and no collision", and let $`\mathsf{N}_x`$ be "$`\Phi^{=}`$ and $\mathsf{N}$". These are diagonal projectors, and $`\Vert\mathsf{F}_xv\Vert^2`$ and $`\Vert\mathsf{N}_xv\Vert^2`$ are the probabilities of the events. Let $e'$ be the digits of the node's own carrier in the witness, and let $\mathsf{C}$ copy $e'$ to a fresh register. The states after the round trip, without and with the copy, are

```math
w=U^{\dagger}\mathsf{S}Uv,\qquad\tilde{w}=U^{\dagger}\mathsf{CS}Uv.
```

The interface gives $\Vert v-w\Vert^2\le\beta$. We proceed in four steps.

(1) *The copy is hardly noticed.* Under $\mathsf{S}$ at level $i+1$, the array $e'$ is a valid preimage, under the header of $`J_{i+1}`$, of the header of the fingerprint $F$ in $\mathsf{anc}$. A reduction to collapsing takes the header of $`J_{i+1}`$ as its key and solves the bottom rows itself. It measures $\mathsf{anc}$, in which everything is diagonal. If $\Pi$ or $\mathsf{S}$ fails, it sends the preimage 0 and outputs 0. Neither $`\mathsf{F}_x`$ nor $`\mathsf{N}_x`$ reads the copy, so each has squared norms on $w$ and $\tilde{w}$ that differ by at most $\chi$.

(2) *The copied carrier reads correctly.* Let $E'=\Gamma e'$, taken from the copy, and let $\pi''=\mathsf{Dec}(xE')$, with fingerprint field $F''$. Let $\mathsf{Q}$ be the conjunction of the following:

- $|xE'-\Delta\pi''|\le B_x$;
- $\mathsf{Chk}(\pi'')$ holds, and the record in $\pi''$ hashes to $`\eta_{c^{*}}`$;
- $|\mathrm{ph}^x(F)-\varphi(xE')|\le B$;
- $`|\mathrm{ph}^o(F)-\mathrm{ph}^{(l_{c^{*}})}(F'')-\bar{\rho}(l_{c^{*}},i)\varphi(\Delta\pi'')|\le B`$.

The content of $\mathsf{anc}$ passed $\Phi$, so its slots are ordered and its children's levels are at most $i$. By Lemma 9, for good noise $\mathsf{Q}$ holds with certainty after $\mathsf{CS}$, with $`\pi''=\pi_{c^{*}}`$. The last bound is $B_J+B_K+B_J$, for the node's fingerprint, the merge and the child's fingerprint. Now $\mathsf{Q}$ reads only the copy, $\mathsf{anc}$ and the secrets. So it commutes with $U^{\dagger}$, and it still holds on $\tilde{w}$.

(3) *A fault is a miss, and a hit is a long step.* Let $Z=x(E-E')$, with $E$ read from the outputs after $U^{\dagger}$. The miss $`\mathsf{G}_{\mathrm{in}}`$ is "$`\Phi^{=}`$, $|Z|>\Lambda$ and $|\varphi(Z)|\le R+B$". The hit $`\mathsf{G}_{\mathrm{out}}`$ is the same with the last clause negated.

Assume $`\mathsf{F}_x`$ and $\mathsf{Q}$. If $|Z|\le\Lambda$, then $\pi_i=\pi''$, which is valid because there is no collision, and $`\mathsf{e}_i-y`$ is the last quantity in $\mathsf{Q}$. This contradicts $\mathsf{F}$, so $|Z|>\Lambda$. Also $\varphi(Z)=\eta+\mathrm{ph}^x(F)-\varphi(xE')$, which is within $B$ of $\eta$. So $`\mathsf{G}_{\mathrm{in}}`$ holds. By the same identity, $`\mathsf{G}_{\mathrm{out}}`$ and $\mathsf{Q}$ imply $`\mathsf{N}_x`$. Bad noise contributes at most $\nu$ each time.

(4) *Misses are much rarer than hits.* Preparing $\tilde{w}$ and testing $`\mathsf{G}_{\mathrm{in}}`$ or $`\mathsf{G}_{\mathrm{out}}`$ reads no noise, and no secrets but $\theta,x,x',\gamma$. It reads $\gamma$ only in the last clause. So Lemma 7(d) and the fact give $`\Vert\mathsf{G}_{\mathrm{in}}\tilde{w}\Vert^2\le\mathsf{H}+\delta'(\Vert\mathsf{G}_{\mathrm{out}}\tilde{w}\Vert^2+\mathsf{H})`$.

With $Y=\chi+\nu+\mathsf{H}$, steps (1) to (4) give $`\Vert\mathsf{F}_xw\Vert^2\le\delta'\Vert\mathsf{N}_xw\Vert^2+(1+\delta')Y`$. Passing from $w$ back to $v$,

```math
\Vert\mathsf{F}_xv\Vert\le\sqrt{\delta'}\Vert\mathsf{N}_xv\Vert+(1+\sqrt{\delta'})\sqrt{\beta}+\sqrt{(1+\delta')Y}.
```

Using $(a+b)^2\le 2a^2+2b^2$ twice, and $\delta'\le 1/99$, the square of this is at most $`2\delta'\Vert\mathsf{N}_xv\Vert^2+4.85\beta+4.05Y`$. The skip and node parts of $\mathsf{N}$ are disjoint, so adding the three bounds gives the lemma. ∎

### F.4 Proof of Theorem 1

Part (a) is Lemma 7(a).

For (b), we chain the levels. Lemma 10 and the two inequalities before it bound $`\mathbb{E}[\mathsf{A}^{*}\Psi_i]`$ by $P'(1+\delta)/(1-\delta)^2$ plus that lemma's error terms. The factor is convex in $\delta$, and so is at most $1+3.1\delta$ on $[0,1/100]$. Since $\Psi_i$ reads neither $x'$ nor the duals on $`J_{i+1}`$, Lemma 7(c) takes us from the joint world to world $i$, and Lemma 8 takes us to world $i+1$. Hence

```math
P_i\le(1+3.1\delta)P_{i+1}+a_1+1.031a_2+\mathrm{CR}+5(\beta+\chi+\nu)+5.07\mathsf{H}.
```

The coefficient of $\mathrm{Adv}$ is at most $7.11(u+t)u'+2.04t\le 8(u+t)u'$, because $u'\ge 7$, and that of $`\epsilon_{\mathrm{st}}`$ is below 9. So the added terms total at most $\varepsilon_1$.

In world $D$ the view is the top payload, which Verify has checked. It is valid, and $`|\mathsf{e}_D|\le B_J`$ for good noise, so $P_D\le\nu$ by (W0). As $D\delta\le 1/4$, we get $P_0\le e^{3.1/4}(D\varepsilon_1+\nu)$, and $`e^{3.1/4}<2.2`$. At the other end, $`\mathsf{v}_0`$ is the named leaf, so $\Psi_0=1$ whenever the extractor's output is not right. Freeing the sentinels by Lemma 7(b) turns world 0 into the extraction setup. There the probability in (b) is at most $`2.2(D\varepsilon_1+\nu)+u\,\mathrm{Adv}+\epsilon_{\mathrm{st}}`$.

For (c), take the uniform table, under which $\theta$ is independent of the outputs. A slot is on with probability equal to its width, and levels fall strictly along a path, so no $\theta_l$ is used twice. The path therefore ends in the named leaf $N$ with probability $`\mathrm{mass}_{\mathrm{top}}(N)\ge 1/W`$, and $`\Pr\mathsf{A}^{*}\ge b/W`$. Part (a) carries this to the extraction setup. Both (b) and (c) follow, since $`2.2\nu+(u+t)\mathrm{Adv}+2\epsilon_{\mathrm{st}}\le 2.2\varepsilon_1`$.

For (d), Lemma 10 needs no round trip. Run $\mathcal{A}'$, keep its outputs, run the extractor, and add $\mathsf{S}$ to $`\mathsf{G}_{\mathrm{in}}`$ and $`\mathsf{G}_{\mathrm{out}}`$. Steps (2) to (4) give $`\Pr\mathsf{F}_x\le\beta+\delta'\Pr\mathsf{N}_x+(1+\delta')(\nu+\mathsf{H})`$. ∎

Whatever the level, the prover that we hand to the node proof's extractor is just the attacker followed by decoding, with time $T'$ and $Q$ queries. So are the attackers on the hash and on the wallet proof. This is why the running time does not compound with the depth. Lean proves the induction over levels in part (b), with the cryptographic steps as hypotheses (Section N).

## G. What can meet the interface

Since the carrier is read with a trapdoor, one might hope to extract from the node proof with a trapdoor too. But such an extractor could be run again on the children that it finds, all the way down. The top payload would then determine every wallet proof, and it is too short to do so.

**Proposition 2 (a trapdoor alone needs a long payload).** Let $\mathsf{Ext}$ take the uniform table, a trapdoor $\mathsf{td}$ independent of the table, oracle access to $G$, and an honest inner node's payload, but neither the prover nor its queries. Suppose that it returns a witness of $\mathfrak{R}$ except with probability $\beta$. Fix an honest binary tree of $N$ leaves, whose shape and widths are independent of the table. Suppose that its wallet proofs can be guessed jointly from $(\text{table},\mathsf{td},G)$ with probability at most $2^{-NH_0}$. Let $`\varepsilon_{\mathrm{sis}}`$ bound the probability of solving Module-SIS at rank $n$ and norm $2\sqrt{2}\beta_V$, in the time of building the tree and one extraction. If $`N(\beta+2\varepsilon_{\mathrm{sis}})\le 1/2`$, then a payload has at least $NH_0-1$ bits.

*Proof.* We first show that the extracted witness is the honest one. At an honest node, let it have digits $e'$ and $`V'_c`$. If $e'\ne e$, the difference is a short vector in the kernel of the header of $J_l$. Otherwise $`\sum_cD_c(V_c-V'_c)=0`$, where $D_c$ is the header of slot $c$'s difference of keys. The matrix $(D_1,D_2)$ is uniform, since $D_c$ contains the key at $a_c$, which no earlier slot uses. So either $`V'_c=V_c`$ for both children, or a column of the difference solves Module-SIS.

By a union bound over the nodes, extracting recursively from the top payload returns all the wallet proofs with probability at least $1/2$. So by guessing the $|\pi|$ bits of the top payload, we guess them with probability at least $2^{-|\pi|-1}$. ∎

A payload has a fixed length, while the caps allow honest binary trees of $\min(2^D,W^{1/\alpha})$ leaves (Lemma 5), each with $H_0$ bits of entropy. Once their total exceeds that length, Module-SIS rules out a small enough error for any extractor with only a trapdoor, such as that of a batch argument. Extractors that rewind the prover or watch its queries escape the proposition.

We now give one that rewinds, for a PCP under a Merkle tree. The node proof is [Kilian](https://doi.org/10.1145/129712.129782)'s protocol with its challenge taken from the oracle, as in [Micali](https://doi.org/10.1137/s0097539795284959)'s proofs, except that the tree's hash is not an oracle. The extractor reruns the prover from the query that fixes the challenge, and fills in the PCP string from the openings of many reruns, as [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) do for Kilian's protocol.

We use the PCP of [Barak and Goldreich](https://eprint.iacr.org/2001/105) (their Theorem 3.3), at security parameter $\lambda$. An instance $\mathsf{y}$ names a machine, an input and a time $\tau$. The proof has $\ell=\mathrm{poly}(\tau)$ symbols, and the verifier is non-adaptive and runs in time $\mathrm{poly}(\lambda,|\mathsf{y}|)$. From any string that is accepted with probability above $2^{-\lambda}$, an algorithm $`\mathsf{E}_P`$ outputs a witness except with probability $2^{-\lambda}$. It takes majorities over their extractor for single bits, and runs in time $t_E=\mathrm{poly}(\lambda,\tau)$.

**Proposition 3 (a classical node proof).** There is a node proof with one digest and a body of $\mathrm{poly}(\lambda,|\mathsf{x}|+|F|)$ bits that has, for every number $M_0$ of reruns, a classical extractor with

```math
t_X=(M_0+1)T'+t_E,\qquad\beta\le\frac{Q(\ell+1)}{M_0+1}+2Q2^{-\lambda}+\mathrm{CR}(T_K+t_X).
```

The last term is the probability of finding a collision of $\mathsf{h}$ in that time.

*Proof.* Let $`\mathsf{rt}_K`$ be the root of an $\mathsf{h}$-tree over the table, computed once along with the table. The PCP's machine takes the input $`(\mathsf{x},F,\mathsf{rt}_K)`$. Its witness is a witness of $\mathfrak{R}$, with the keys that it uses and their Merkle paths. The machine needs its own code inside $\mathsf{Chk}$, and obtains it from $\mathrm{id}$. Fix $\tau\le 2^{\lambda}$ above its worst-case time.

The prover commits to the PCP string by a tree with root $\mathsf{rt}$. The digest is $\mathsf{d}=\mathsf{h}(F,\mathsf{rt})$ and the challenge is $G(\mathsf{x},\mathsf{d})$. The record holds $\mathsf{x}$, $\mathsf{d}$, the challenge and $`\mathsf{rt}_K`$. The body holds $\mathsf{rt}$ with the queried symbols and their paths, and $\mathsf{Chk}$ tests the digest, the paths and the PCP's decision.

Fix the table and the randomness of $\mathcal{A}'$. We may assume that it makes $Q$ distinct queries, among them the point $(\mathsf{x},\mathsf{d})$ of its output. A run *succeeds at $I$* if $\Pi$ holds and that point is query $I$. If run 0 succeeds at $I$, the extractor reruns $\mathcal{A}'$ $M_0$ times, with the same first $I-1$ answers and fresh later ones. From the reruns that succeed at $I$, it takes the first $(F,\mathsf{rt})$ and the first value of each opened symbol. It fills the rest of the string with 0 and runs $`\mathsf{E}_P`$. All these runs share $(\mathsf{x},\mathsf{d})$. So two different pairs $(F,\mathsf{rt})$, two different symbols at one position, or a false key in the output would give a collision.

Now fix $I$ and the first $I-1$ answers, so that runs $0,\ldots,M_0$ are independent and identically distributed. Let every successful run also open one dummy position. At most $\ell+1$ runs open a position that no other run opens, so run 0 does so with probability at most $(\ell+1)/(M_0+1)$. Otherwise, barring a collision, the PCP verifier accepts the filled string on run 0's challenge, which is independent of that string and of the instance. If the string is accepted with probability at most $2^{-\lambda}$, this event is as unlikely. If not, $`\mathsf{E}_P`$ fails with probability at most $2^{-\lambda}$. Sum over $I$. ∎

The sizes must also close: a payload has to hold a proof about payloads. This works because a fingerprint has $|F|=(nd+(u+t)u')\log_2q$ bits, which depends on $L$ only through $\log_2q$. Take $d=1$ and $\log_2q\le\lambda$, with $D$, $W$, $f$, $p$ and $2^{\mu}$ polynomial. Choose $L$ so that $tL\log_2p$ bits hold either a record, a fingerprint and a body, or a wallet proof. Then $q/\sigma$, $\tau$ and the table are polynomial.

So against classical attackers, Theorem 1(d) needs only LWE and collision resistance, in the random-oracle model. The ratio $q/\sigma$ is polynomial in $\lambda$, $D$, $f$ and the length of a wallet proof. If LWE at a fixed $n$ is hard at every such ratio, sizes need not depend on $D$, and a mergeable proof is $\mathrm{poly}(\lambda,f)$ times as long as a wallet proof. The history holds one digest per inner node. Given $`\mathsf{rt}_K`$, the verifier reads a single key, $`J_{l_T}`$.

## H. Two candidates against quantum attackers

Against quantum attackers we have two candidates, and no proof for either. The first is the node proof of Proposition 3. Does it, or a close variant, meet the interface when $\mathsf{h}$ is collapsing? The quantum rewinding in [filling a table without state repair](../quantum-proofs/table-filling-extraction.md) also recovers a string from under a Merkle tree, and is a natural place to start.

The second candidate is a lattice *fold*, which commits to the columns of a witness and opens one short random combination of them. Theorem 1 of [quantum extraction for one lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md) has the form of our interface, since its extractor begins by measuring the first oracle point and the first message. What is missing is a protocol for $\mathfrak{R}$ with the round-by-round soundness that this theorem asks for. It would have to prove equations with moduli of 107 to 154 bits (Section L) inside a fold with a far smaller modulus, of 36 bits on that page. It would also have to compute $\mathsf{h}$, and fit in a payload.

## I. Merging without an oracle: definitions and tools

We now use the same walk with no oracle, no history and no extractor for the node proof. The price is a narrower class of statements. A *trapdoor language* is one that can be decided by whoever holds a secret, as a claim about a ciphertext can be decided with the decryption key. Three things change.

First, the reduction no longer guesses a path. A false merged statement has a false child, so the reader can follow the false children down. Each merger evaluates the decider under homomorphic encryption, and the encrypted verdict, the *selector*, chooses which child the reader sees.

Second, the setup allows exponentially many levels, so there cannot be an independent key for each. Instead a *level key* is computed from the bits of the level. With a reader planted, that computation compares the level with the reader's hidden threshold.

Third, the reduction never extracts a merge's whole witness, and so avoids the obstacle of Proposition 2. A merge is proved as a long sequence of small steps, of which the reduction can see any one. It carries an invariant along the steps, one at a time.

Sections I to K have their own symbols, apart from those of Section A and the potential and error terms of Section B. Attackers and reductions are non-uniform circuits, and $\lambda$ is the security parameter.

### I.1 Mergeable arguments

We follow [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) (Definitions 3.1 to 3.6), with two children per merge. Let $`\mathcal{L}=\mathcal{L}_{\beta}`$ be in NP, with verifier $`V_{\mathcal{L}}`$ and witnesses of $n_w$ bits. Let $`\mathcal{L}^{*}=\mathcal{L}_{\tau}^{*}`$ be in P given the trapdoor $\tau$, and call a statement *false* if it lies outside $`\mathcal{L}^{*}`$. The parameter $\beta$ and the trapdoor are fixed before the uniform reference string, or simply the *string*.

Statements have at most $n_0$ bits. The *instance merger* $\mathsf{IM}(x_1,x_2)$ outputs a statement or $\bot$, and it outputs a false statement only if $x_1$ or $x_2$ is false. An efficient integer *weight*, with $`0\le\mathsf{w}<2^d-1`$, bounds the depth: $\mathsf{w}(x)>\max_c\mathsf{w}(x_c)$ whenever $x=\mathsf{IM}(x_1,x_2)\ne\bot$. Fix a cap $\bar{W}\le\min(2^{\lambda},2^d-2)$. Let $`\mathsf{A}^{*}`$ be the event that the attacker outputs an accepted proof of a false $x$ with $\mathsf{w}(x)\le\bar{W}$. We ask for three properties.

- *Completeness* is perfect, for proofs made from a witness and for merges of any two accepted proofs whose statements merge.
- *Hiding.* The trapdoor setup $\mathsf{TGen}(\tau,\bar{W})$ outputs a string that looks uniform, even given $\tau$.
- *Extraction.* Under that string, on $`\mathsf{A}^{*}`$, $\mathsf{Extract}$ returns a false $x'$ with a witness for $x'\in\mathcal{L}$.

If $`\mathcal{L}\subseteq\mathcal{L}^{*}`$, there is no such $x'$, so hiding and extraction give soundness.

### I.2 Assumptions

Let $\varepsilon_L$ be the LWE advantage for dimension $n$, a prime $q>2^{\lambda}$, noise $`D_{\sigma}`$, and one sample per column of the string. The string's matrices have heights $h$ and $a$, set in Section J. Let $\epsilon=2^{-2\lambda}$ and $`\sigma\ge\sqrt{2}\eta_{\epsilon}(\mathbb{Z}^a)`$. The gadget matrix $\mathsf{G}=I_h\otimes(1,2,4,\ldots)$ has $m=h\lceil\log_2q\rceil$ columns, and $\mathsf{G}^{-1}$ is binary decomposition. A bit $b$ is encoded as $\bar{q}b$, with $\bar{q}=\lfloor q/2\rfloor$, and decoded by $\mathrm{rnd}(\xi)=[|\xi|\ge q/4]$. If $\mathrm{rnd}(\xi)\ne b$, then $|\xi-\bar{q}b|\ge q/4-1$. A *statistical term* is $\mathrm{poly}(\lambda,n_0,n_w,d)2^{-\lambda}$.

We assume four tools, all with uniform keys.

- (F) *Leveled homomorphic encryption* for $`x\mapsto[x\in\mathcal{L}_{\tau}^{*}]`$. The string has a place for the scheme's public keys and an encryption of $\tau$, so that anyone can run the evaluation without knowing $\tau$. The honest string has uniform bits there, while $\mathsf{TGen}$ puts in *real keys*, meaning properly generated ones together with $\mathsf{Enc}(\tau)$. The two can be told apart with advantage at most $\varepsilon_F$, given $\tau$. Evaluation is defined on every string, and under real keys it is correct for all $x$. Decryption is a branching program of length $l_B$ in the key bits $`\mathsf{sk}_k`$. For related schemes and uses, see [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2013/541), [Alperin-Sheriff and Peikert](https://eprint.iacr.org/2014/094), and [Peikert and Shiehian](https://eprint.iacr.org/2019/158).
- (B) *An index batch argument*, after [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808), as in Definition 11 of [proof-carrying data with fault extraction](fault-extracting-pcd.md). It proves that a circuit $C$, chosen after the string, has a witness at each of $T$ indices. It is complete for every string, and its proof and verifier have size $\mathrm{poly}(\lambda,|C|,\log T)$. Its string can be set at one index, which is noticed with advantage at most $\varepsilon_I$. A proof is then accepted while that index has no witness with probability at most $\varepsilon_E$.
- (S) *A somewhere-extractable hash* with local openings, in the line of [Hubáček and Wichs](https://eprint.iacr.org/2014/669). Its key can be set at one block, which is noticed with advantage at most $\varepsilon_S$. A trapdoor then extracts from any root the only value that opens there.
- (H) *A hash tree*, with collision probability $\varepsilon_H$.

Theorem 1 of [batching from LWE](../short-proofs/coinless-lwe-batching.md) is an instance of (B), by the lemma on the uniform batch argument in Section B.2 of [self-incriminating recursion](self-incriminating-recursion.md). That batch argument's digest (its Section C) is an instance of (S). Both need LWE only at a polynomial ratio of modulus to noise.

### I.3 Proving a long computation

A *chain proof* shows that blocks $`\mathsf{b}_0,\ldots,\mathsf{b}_T`$ pass a circuit $`\mathsf{Step}(k,\mathsf{b}_{k-1},\mathsf{b}_k)`$ for $1\le k\le T$. Each block holds a state and an auxiliary input, and step 1 tests the initial state. The prover sends two (S)-roots under two keys, one over the even blocks and one over the odd blocks. It adds a batch proof that for each $k$ there are openings of blocks $k-1$ and $k$ that pass.

In *mode $k$*, the batch string is set at $k$, and the two keys at $k-1$ and $k$, so that the reduction extracts blocks $`S_{k-1}`$ and $S_k$. Mode 0 is the uniform string, and $\Pr_k$ is probability in mode $k$. With two keys the reduction can climb hand over hand, holding one block while it moves the other key. Such a *move* costs $\varepsilon_c=2\varepsilon_I+2\varepsilon_S+\varepsilon_E+\varepsilon_H$. In the lemma, $I_k$ is the invariant that it carries along, and $Z_k$ is an exception to be bounded separately.

**Lemma 11 (sliding).** Let an efficient sampler, without the trapdoors of (B) and (S), output a circuit $\mathsf{Step}$, a chain proof and side information $\varsigma$. Let $\mathsf{U}(\varsigma)$, $I_k(\varsigma,S_k)$ and $Z_k(\varsigma,S_k)$ be efficient predicates, where $\mathsf{U}$ implies that the proof is accepted and $I_0$ is true. Suppose that $\mathsf{U}$, $`I_{k-1}`$ and $`\mathsf{Step}(k,S_{k-1},S_k)`$ together imply $I_k$, or $Z_k$, or an (H)-collision that can be computed from $`(\varsigma,S_{k-1},S_k)`$. Then

```math
\Pr\nolimits_k[\mathsf{U},I_k]\ge\Pr\nolimits_{k-1}[\mathsf{U},I_{k-1}]-\varepsilon_c-\Pr\nolimits_k[\mathsf{U},Z_k].
```

An efficient event of $\varsigma$ alone has probabilities within $\varepsilon_c$ in modes $k$ and 0.

*Proof.* From mode $k-1$ to mode $k$, the batch string and the key of $k$'s parity change, each by way of the uniform one. The event $`(\mathsf{U},I_{k-1})`$ reads only the other key's trapdoor, so this costs $2\varepsilon_I+2\varepsilon_S$. From mode 0 to any mode, the cost is $\varepsilon_I+2\varepsilon_S$. In mode $k$, only the extracted blocks can be opened. So if they fail the step, index $k$ has no witness, and the proof is accepted in this way with probability at most $\varepsilon_E$. ∎

### I.4 Three lattice lemmas

The proof will replace parts of the sentinels by ternary combinations $Pz$ of fresh duals. For this it needs $P$ to have a short right inverse. The argument is that of [Aggarwal and Regev](https://arxiv.org/abs/1308.2405) (*A note on discrete Gaussian combinations of lattice vectors*, 2016), which [Albrecht et al.](https://eprint.iacr.org/2025/1852) explain and extend to modules.

**Lemma 12 (short right inverse).** For a ternary $P\in\mathbb{Z}^{u\times t'}$, there is an integer matrix $V$ with entries in $[-2,2]$ and $PV=I$, except with probability $(2t'+1)^u(3/4)^{t'}$. This is at most $2^{-\lambda}$ for $t'\ge 2.5u\log_2(2t'+1)+2.5\lambda$.

*Proof.* The subset sums of the columns keep doubling in number until $V$ exists, and there is no room for them to double for long. Let $A_j$ be the set of subset sums of the first $j$ columns. Call a set $A$ *good* if every unit vector lies in $(A-A)-(A-A)$. Goodness persists as $j$ grows, and it gives $V$. If a unit vector $`\mathsf{u}_{\alpha}`$ is missing for $A_j$, then $A_j-A_j$ never holds both $c$ and $`c+\mathsf{u}_{\alpha}`$. So the next column lies outside $A_j-A_j$ with probability at least $1/2$, and then the size doubles. Thus the mean of $[A_j\text{ not good}]/|A_j|$ shrinks by a factor $3/4$ at each step, while $`|A_{t'}|\le(2t'+1)^u`$. Finally, $2.5\log_2(4/3)>1$. ∎

Next comes planting. Here a *dual* is a uniform vector $w$. It is *planted* on a column $\mathsf{a}$ of the string with message $\mathsf{m}$ if $w^{\top}\mathsf{a}=\mathsf{m}+\text{noise}$, and is otherwise *free* there. Each column is uniform subject to its constraints, so a free dual is the same as one planted with a uniform message. The constraints can be met if the duals on a column are linearly independent. When they are no more than the height, that fails with probability at most $1/(q-1)$, which is a statistical term.

A *chain* (unrelated to chain proofs) is a tuple of duals $(w_j)$ with at most one on each column. Their messages may contain each other, even in a cycle. As in Lemma 7, the messages are linear in the secrets, so a single LWE secret serves the whole chain. One use of the next lemma is a *hop*.

**Lemma 13 (one secret per chain).** On each column, let the height be at least $n+1$ plus the number of other duals. Let a chain have messages $`w_{j'}^{\top}\mathsf{p}+\mathsf{f}`$, with $\mathsf{p}$ and $\mathsf{f}$ independent of the chain, and noise $`D_{\sigma}`$ plus an independent known term. If no other message reads the chain, then a test that reads neither it nor its $`D_{\sigma}`$ noise tells planted from free with advantage at most $\varepsilon_L$ plus a statistical term.

*Proof.* Write $w_j=w_j^0+U_js$, where $s$ is the LWE secret, and $w_j^0$ and the $n$ columns of $U_j$ are uniform and known. The $w_j$ are uniform and independent given $(U,s)$. From a sample $(b,c)$, draw the column $\mathsf{a}$ subject to the other duals' constraints and to

```math
U_j^{\top}\mathsf{a}=U_{j'}^{\top}\mathsf{p}-b,\qquad w_j^{0\top}\mathsf{a}=w_{j'}^{0\top}\mathsf{p}+\mathsf{f}+c+\text{known}.
```

For uniform $(b,c)$, these constraints have uniform values, so the chain is free. For $c=\langle s,b\rangle+e$, they are equivalent to $`w_j^{\top}\mathsf{a}=w_{j'}^{\top}\mathsf{p}+\mathsf{f}+e+\text{known}`$ and a constraint with the fresh uniform value $b$. ∎

In Lemma 3, the reduction knew a sum $y+\rho e$, masked by the sentinels' own noise $y$. Now it must also free duals when it knows $Pe$ with no mask. The fresh noise is then found in the kernel of $P$.

**Lemma 14 (fresh noise under an unmasked sum).** Let $PV=I$ as in Lemma 12, with $u\ge 2$. Let $`\sigma_2\ge\sigma\ge\sqrt{2}\eta_{\epsilon}(\mathbb{Z}^{t'})`$, which holds for the $\sigma$ above once $a\ge t'$. Let $\sigma_3=4\sigma_2ut'$ and $`e\sim D_{\sigma_3}`$ on $\mathbb{Z}^{t'}$.

- (a) In distribution, $Pe$ is within $3\epsilon$ of $`y\sim D_{\sigma_2}`$ plus an independent term that can be sampled from $(P,V)$.
- (b) There is a $C'$, with $(P;C')$ invertible modulo $q$, such that $(Pe,C'e)$ is within $3\epsilon$ of $(z_1,z_2+e'')$. Here $`e''\sim D_{\sigma}`$ is independent of the samplable pair $(z_1,z_2)$.

*Proof.* (a) Apply Lemma 2 with $C=V$ and width $\sigma_2$. Since $\Vert V\Vert^2\le 4ut'$, it shows that $e$ is close to $e'+Vy$, and $PVy=y$.

(b) Modulo $q$, the matrix $I-VP$ is idempotent with image $\ker P$, of dimension $t'-u$. Let $C$ hold $t'-u$ independent columns of it, so that $PC=0$ and $\Vert C\Vert\le(2u+1)t'$. Choose $C'$ with $C'C=I$ modulo $q$. If $Pv=0$ and $C'v=0$, then $v=Cx$ with $x=0$, so $(P;C')$ is invertible. By Lemma 2, $e$ is close to $e'+Ce''$. ∎

## J. The construction for Theorem 4

The walk has $\kappa=u'=\lambda$ and $u=14\lambda$ sentinels. Take $t'$ as in Lemma 12, and put $\hat{t}=1+t'$. A carrier has height $h=n+u+t'+3$, and a fingerprint has height $a=n+2+u'(u+t'+2)$.

### J.1 Keys and proofs

**The string** holds the keys of the four tools, including the place for $\mathsf{Enc}(\tau)$, and these matrices:

- for level keys, $`N_{j,0},N_{j,1}\in\mathbb{Z}_q^{h\times m}`$ with $`1\le j<d`$, and $`K_j\in\mathbb{Z}_q^{h\times(m+1)}`$ with $1\le j\le d$;
- for the selector, one $`C_k\in\mathbb{Z}_q^{h\times m}`$ for each key bit of (F);
- for fingerprints, $`J_1,\ldots,J_L\in\mathbb{Z}_q^{a\times m}`$.

Let $\mathsf{rt}$ be the (H)-root of the string, $\beta$ and the code. Verify computes it, and never takes it from a prover.

**The level key** of a level $l$ is computed from its bits $l_1,\ldots,l_d$, most significant first. Put $\Sigma_d=0$ and

```math
\Sigma_{j-1}=N_{j,l_j}\mathsf{G}^{-1}(\Sigma_j)+(1-l_j)K_j.
```

At $j=d$ the first term vanishes, which is why the string has no $`N_{d,0}`$ or $`N_{d,1}`$. The key is $(R_l,k_l)=\Sigma_0$, where $k_l$ is the last column.

**The selector** $C(x)$ is computed by evaluating the decider on $x$ under (F), and then running the ciphertext's decryption program backward. Its sinks get the matrices $0$ and $\mathsf{G}$. A state that reads key bit $k$, with successors $U_0$ and $U_1$, gets $U_0+C_k\mathsf{G}^{-1}(U_1-U_0)$.

**A proof** is a pair $(\pi,E)$. The payload $`\pi\in\{0,1\}^L`$ is a row, which one parser, used everywhere, reads as $(l,x,F,\mathsf{body})$. The carrier $`E\in\mathbb{Z}_q^{h\times L}`$ has a column $E[j]$ for each bit. With the key of level $l$, put

```math
\tilde{E}=E+R_l\mathsf{G}^{-1}(E),\qquad\hat{E}=\tilde{E}+k_l\pi,\qquad\mathsf{An}(\tilde{E})=\sum_jJ_j\mathsf{G}^{-1}(\tilde{E}[j]).
```

The matrix $\hat{E}$ is what a proof passes to its parent. For a reader that should stop here, $R_l$ will erase the carrier and $k_l$ will write the payload in its place. For a reader that should go on, both will vanish.

**Prove** sets $l=0$, $E=0$ and $F=0$, and takes the witness as the body.

**Merge** sets $x=\mathsf{IM}(x_1,x_2)$, $l=1+\max_cl_c$,

```math
E=\hat{E}_1+C(x_1)\mathsf{G}^{-1}(\hat{E}_2-\hat{E}_1),
```

and $F=\mathsf{An}(\tilde{E})$. The body is $(x_1,l_1,x_2,l_2,\Pi)$, where $l_1$ and $l_2$ are now the children's levels, and $\Pi$ is a chain proof for the true run of the circuit $\mathsf{Step}[\pi]$ below.

**Verify** tests that $\pi$ names the statement $x$, that $F=\mathsf{An}(\tilde{E})$, and that $\mathsf{Chk}(\pi;\mathsf{rt})$ holds. This predicate is defined on all inputs, runs for a fixed time, and tests that padding is zero. It accepts a leaf if $l=0$, $F=0$ and the body is a witness for $x$. It accepts a merge if $x=\mathsf{IM}(x_1,x_2)$, $l=1+\max_cl_c\le\mathsf{w}(x)$, and $\Pi$ is accepted for $\mathsf{Step}[\pi]$.

**The circuit** $\mathsf{Step}[\pi]$ redoes the merge one column at a time, and then checks the children. Its constants are the level keys of $l$, $l_1$ and $l_2$, the selector $C(x_1)$, the fingerprint $F$, the root of $`(x_c,l_c)_c`$, the key of (H), and $\mathsf{rt}$.

1. Step $j\le L$ takes the children's payload bits $b_c$, their columns $E_c[j]$, and $J_j$ with its path under $\mathsf{rt}$. It computes $`\tilde{E}_c[j]`$, then $`\hat{E}_c[j]`$ using $b_c$, then $E[j]$ and $\tilde{E}[j]$. It adds $J_j\mathsf{G}^{-1}(\tilde{E}[j])$ to a register $\hat{F}$, and $`J_j\mathsf{G}^{-1}(\tilde{E}_c[j])`$ to a register $`\hat{F}_c`$. It pushes $b_c$ onto *stack $c$*, which builds a hash tree over the bits as they stream past.
2. Step $L+1$ tests $\hat{F}=F$.
3. For $c=1,2$, a fixed range of RAM steps tests that the memory under stack $c$ names $`(l_c,x_c,\hat{F}_c)`$ and passes $\mathsf{Chk}(\cdot;\mathsf{rt})$. Each range starts from a work memory that the circuit sets, reads through roots, cannot write the registers or the stacks, and ends by testing its accept bit.

No step holds a whole payload, so the sizes close. Fix $q$ and $n$ from $\lambda$, and require $\log_2T\le\lambda$. Then the circuit and $\Pi$ have size $\mathrm{poly}(\lambda)$, and we can take

```math
L=3(n_0+d)+n_w+a\lceil\log_2q\rceil+|\Pi|.
```

Every proof has $L(1+m)$ bits. For deciders and instance mergers of polynomial size, $T$ and the string are $\mathrm{poly}(\lambda,n_0,n_w,d)$. Completeness is perfect, because all maps are defined on every string and $`l_c\le\mathsf{w}(x_c)<\mathsf{w}(x)`$. No honest algorithm uses $\sigma$ or $\bar{W}$.

Verify's time does not depend on the depth, but it grows with the decider: on a merge, Verify runs $\mathsf{IM}$ and evaluates the decider under (F) to obtain the constant $C(x_1)$. It also reads every $J_j$.

### J.2 What the reduction plants

A *carrier chain* is $`(w_0,\ldots,w_{d-1})`$, with $w_d=0$. Its first dual $w_0$ reads carriers, and the others serve to compare a level $l$ with a threshold $i$, from the most significant bit down. While the bits agree, each dual hands over to the next. The first bit that differs decides.

*Layer $j$* of the string holds $`M_j=(N_{j,0},K_j)`$ and $`N_{j,1}`$, except that layer $d$ holds only $K_d$. The dual $`w_{j-1}`$ is planted on layer $j$. The messages follow one of two *patterns*, $`\mathsf{X}_i`$ for a reader and $`\mathsf{S}_i`$ for a sentinel.

| Bit of the threshold | On $M_j$, used if $l_j=0$ | On $`N_{j,1}`$, used if $l_j=1$ |
|-|-|-|
| $i_j=0$, either pattern | $w_j^{\top}\mathsf{G}$ on $`N_{j,0}`$, and 0 on $K_j$ | 0 |
| $i_j=1$, pattern $`\mathsf{X}_i`$ | 0 on $`N_{j,0}`$, and $(-w_0^{\top}\mathsf{G},\bar{q})$ on $K_j$ | $w_j^{\top}\mathsf{G}$ |
| $i_j=1$, pattern $`\mathsf{S}_i`$ | Free | $w_j^{\top}\mathsf{G}$ |

Layer 1 also holds the matrices $`A_k=C_k-\mathsf{sk}_k\mathsf{G}`$, with message 0, so that each $C_k$ is an encryption of a key bit under $w_0$. A *fingerprint dual for $(w,\gamma)$*, with $\gamma\in\mathbb{Z}^L$, has the message $\gamma_jw_0^{\top}\mathsf{G}$ on $J_j$. From $\mathsf{An}(\tilde{E})$ it reads $w_0^{\top}\tilde{E}\gamma$, up to noise.

**Lemma 15 (level keys and selector).** Let (F) have real keys, and let a carrier chain have either pattern at threshold $i$, with noise at most $B_0$. Put $B_S=d(m+1)B_0$ and $B_C=l_BmB_0$. If $l\ge i$, then $w_0^{\top}(R_l,k_l)$ is within $B_S$ of 0. If $`l<i`$ and the pattern is $`\mathsf{X}_i`$, it is within $B_S$ of $(-w_0^{\top}\mathsf{G},\bar{q})$. Also $w_0^{\top}C(x)$ is within $B_C$ of $`[x\in\mathcal{L}^{*}]w_0^{\top}\mathsf{G}`$.

*Proof.* While $l_j=i_j$, we have $`w_{j-1}^{\top}\Sigma_{j-1}=w_j^{\top}\Sigma_j`$ up to $(m+1)B_0$. At the first bit that differs, up to the same error, the value is 0 if $l_j=1$, and is the message on $K_j$ if $l_j=0$. For $l=i$ we reach $\Sigma_d=0$. At a state of the decryption program, $`w_0^{\top}U=w_0^{\top}U_{\mathsf{sk}_k}`$ up to $mB_0$. ∎

So in the carrier of an honest merge, a chain sees the first child if $x_1$ is false, and otherwise the second. Through honest merges, a reader with threshold $i$ goes down in this way to the first level below $i$, and reads the payload there. $\mathsf{TGen}$ gives (F) real keys and plants one reader $\xi$, with pattern $`\mathsf{X}_1`$ and noise $`D_{2\sigma}`$. $\mathsf{Extract}$ parses $\mathrm{rnd}(\xi_0^{\top}\hat{E})$.

## K. Extraction without an oracle

The noise widths are $\sigma_2=2\sigma\sqrt{u\hat{t}}$ and $\sigma_3=4\sigma_2ut'$. We bound the noise on one column of the string by $B_0$, the noise of one step of the circuit by $B_1$, and that of a whole merge by $B$:

```math
B_0=\sqrt{\lambda(t'\sigma_3^2+\sigma_2^2+4\sigma^2\hat{t}\bar{W})},\qquad B_1=3m(B_S+B_C+B_0),\qquad B=LB_1.
```

The walk has radii $r_i=(\bar{W}+2-i)\sqrt{u}B$, and a step is long above $R=4r_1$. We use Lemma 1 with $\hat{t}$ for $t$ and $r_1$ for $r_0$, so that $\epsilon_W=e^{-31\lambda/40}$ and $\mathrm{far}=(2/5)^{\lambda}$ are at most $2^{-\lambda}$.

**Theorem 4 (mergeable arguments for trapdoor languages).** Take the languages and tools of Section I and the construction of Section J. Let $q\ge 16\hat{t}(R+B)$, for which $q/\sigma=\mathrm{poly}\cdot\bar{W}^{1.5}$ suffices. Then hiding holds with advantage $\varepsilon_L+\varepsilon_F$ plus a statistical term. The probability that $`\mathsf{A}^{*}`$ holds and extraction fails is at most $(\bar{W}+1)\delta_4$, where

```math
\delta_4=(L+4)(u'+1)(u+t'+2)\varepsilon_L+(3L^2+T)\varepsilon_c+\text{a statistical term}.
```

All errors are taken at the attacker's size plus $\mathrm{poly}(\lambda,n_0,n_w,d)$. The reductions are straight-line with classical advice, so the bound holds for quantum attackers if LWE and the tools do.

The proof follows that of Theorem 1, and takes up Sections K.1 to K.3. We count hops in *units* of $(u'+1)(u+t'+2)$, so $\delta_4$ pays for $L+4$ units and $3L^2+T$ moves.

### K.1 The worlds

World $i$, for $1\le i\le\bar{W}+1$, has real keys for (F) and a ternary $\gamma\in\mathbb{Z}^{L\times u'}$, with columns $\gamma_c$. It plants a reader $\xi$ with pattern $`\mathsf{X}_i`$ and noise $`D_{2\sigma}`$, $u$ sentinel chains $\omega$ with pattern $`\mathsf{S}_i`$, and a fingerprint dual $`v_{\alpha c}`$ for each sentinel $\alpha$ and each $\gamma_c$.

The noise of $\omega$ and $v$ remembers the earlier thresholds. For each $`i'<i`$, draw a ternary $`\hat{\rho}_{i'}=(\rho_{i'},P_{i'})\in\mathbb{Z}^{u\times\hat{t}}`$, where $`\rho_{i'}`$ is one column, and let $`j^{*}(i')`$ be the position of the last 0 bit of $i'$. On a column of layer $j$, the noise of $\omega$ starts as $`y\sim D_{\sigma_2}`$. Each $i'$ in turn adds $`\hat{\rho}_{i'}\hat{e}`$ with $`\hat{e}\sim D_{2\sigma}`$ if $`j\le j^{*}(i')`$, and otherwise replaces the noise by $`P_{i'}e`$ with $`e\sim D_{\sigma_3}`$. The noise of $`v_{\cdot c}`$ starts in the same way, and is always added to.

By Lemma 14(a), every such noise is a fresh $y$ plus a known rest. By Lemma 4, an entry exceeds $B_0$ with probability at most $2e^{-\pi\lambda}$. We assume that none does, at a statistical term per use. Each hop or move is an average over the $\hat{\rho}$ and the rests. We fix their worst values among those for which the right inverses $V$ in use exist (there are at most $d+1$), and give these values and the $V$ as advice. This makes the reductions non-uniform: Lemma 12 does not say how to find $V$.

Let $\hat{E}$ belong to the attacker's output. The *view* is $`\pi^{*}=\mathrm{rnd}(\xi_0^{\top}\hat{E})=(l^{*},x^{*},F^{*},\cdot)`$, and $`\mathsf{valid}_i`$ says that $`\mathsf{Chk}(\pi^{*})`$ holds, $`l^{*}<i`$ and $`x^{*}`$ is false. Write $`\omega_0\in\mathbb{Z}_q^{u\times h}`$ for the sentinels' first duals, and $v^{\top}F$ for the matrix of all $`v_{\alpha c}^{\top}F`$. The walk's position is again what the sentinels see, less what they ought to see according to the view. This time a high score is good:

```math
\mathsf{e}_i=\omega_0(\hat{E}-k_{l^{*}}\pi^{*})\gamma-v^{\top}F^{*},\qquad\Phi_i=[\mathsf{A}^{*},\mathsf{valid}_i]\,g_{r_i}(\mathsf{e}_i),\qquad p_i=\mathbb{E}\Phi_i.
```

*The two ends.* In $\mathsf{TGen}$, freeing $\xi$ makes the $C_k$ uniform and independent of $\mathsf{sk}$, and then (F) gives hiding. Planting $\omega$ and then $v$ instead gives world 1, where $`\mathsf{valid}_1`$ means that extraction succeeds. In world $\bar{W}+1$, on $`\mathsf{A}^{*}`$, the top level is already below the threshold. So $`\pi^{*}=\pi`$ by Lemma 15, the position is at most $LmB_0$ because $F=\mathsf{An}(\tilde{E})$, and the score is $`[\mathsf{A}^{*}]`$. The event $`\mathsf{A}^{*}`$ reads no secret but $\tau$, and that world is $2+u+uu'$ hops from $\mathsf{TGen}$. The two ends cost at most $\delta_4$ together, and it remains to show that $`p_{i+1}\le p_i+\delta_4`$.

### K.2 Raising the threshold

Adding the reader to the sentinels is no longer enough, because their pattern has to change from $`\mathsf{S}_i`$ to $`\mathsf{S}_{i+1}`$. Take $i=1011$ and $i+1=1100$ in binary. They agree before position $`j^{*}=j^{*}(i)`$, here 2, and differ at every position from there on. So we bring in $t'$ *refresh chains*, which have the new pattern from the start. Random combinations of them are added to the sentinels up to layer $`j^{*}`$, and replace the sentinels after it. The refresh chains only add further random terms to the walk's step, which Lemma 1 allows.

*H1: plant the new chains.* Plant a reader $\xi'$ with pattern $`\mathsf{X}_{i+1}`$. Plant the refresh chains $z$ with pattern $`\mathsf{S}_{i+1}`$, with noise $`D_{2\sigma}`$ on the layers up to $`j^{*}`$ and $`D_{\sigma_3}`$ after it. Then plant fingerprint duals $v_c^x$ for $(\xi,\gamma_c)$ and $`v_{bc}^z`$ for $(z_b,\gamma_c)$, with noise $`D_{2\sigma}`$. The score $\Phi_i$ reads none of these. This takes $(u'+1)\hat{t}$ hops.

*H2: take a step of the walk.* Draw $\hat{\rho}=(\rho,P)$, on which nothing so far depends. Put

```math
\omega'_j=\omega_j+\rho\xi_j+Pz_j\ \ (j<j^{*}),\qquad\omega'_j=Pz_j\ \ (j\ge j^{*}),\qquad v'_{\cdot c}=v_{\cdot c}+\hat{\rho}(v_c^x;v_{\cdot c}^z).
```

Let $\pi'=(l',x',F',\cdot)$ be the view of $\xi'$, and let $`Z=\hat{E}-k_{l'}\pi'`$. For every output, $`\mathsf{e}_{i+1}=y+\hat{\rho}\eta`$, where

```math
y=\omega_0Z\gamma-v^{\top}F',\qquad\eta=(\xi_0;z_0)Z\gamma-(v^x;v^z)^{\top}F'.
```

Let $\eta_x$ be the first row of $\eta$, the reader's. A *fault* $\mathsf{F}$ occurs if $`\mathsf{A}^{*}`$ and $`\mathsf{valid}_{i+1}`$ hold and $|\eta_x|\le R$, but $`\mathsf{valid}_i`$ fails or $`|y-\mathsf{e}_i|>B`$. By (W2) if $|\eta_x|>R$, and by (W4) otherwise,

```math
\mathbb{E}\Phi_{i+1}\le\mathbb{E}\Phi_i+2^{1-\lambda}+\Pr\mathsf{F}.
```

*H3: free the extra fingerprint duals.* Among the duals, the test $`\Phi_{i+1}`$ reads only $\xi'$, $`\omega'_0`$ and $v'$. On the $J_j$, change basis to $(v',v^x,v^z)$, and apply Lemma 3 for each column and each $c$. Then free $v^x$ and $v^z$, in $u'\hat{t}$ hops. The messages of $v'$ are those for $(\omega',\gamma_c)$.

*H4: free the extra chains.* On the layers up to $`j^{*}`$, change basis to $(\omega',\xi,z)$. On $`M_{j^{*}}`$, where $z$ is free, view it as planted with a known uniform message $\zeta$ and noise $`D_{2\sigma}`$. Apply Lemma 3 on all columns that hold all three families. The messages add up to pattern $`\mathsf{S}_{i+1}`$: before layer $`j^{*}`$ the two thresholds have equal bits, $`N_{j^{*},1}`$ gets $`Pz_{j^{*}}\mathsf{G}`$, and $\omega'$ is free wherever $\omega$ and $z$ were. The exception is $`M_{j^{*}}`$, where $\omega'$ should be free, but has a message in the old $`\omega_{j^{*}}`$ and $`\xi_{j^{*}}`$, plus $P\zeta$.

So free the $t'$ upper chains $`(z_{b,j})_{j<j^{*}}`$. Now $\zeta$ occurs only in that message, and $P$ has rank $u$, so $\omega'$ is free on $`M_{j^{*}}`$ after all. Nothing then reads $\xi$, which is one cyclic chain, or the old $\omega_j$ with $`j\ge j^{*}`$. Free them in $1+u$ hops. On the layers after $`j^{*}`$, change basis to $(Pz,C'z)$, which keeps the pattern. Apply Lemma 14(b), and free the $t'-u$ chains $C'z$, which nothing reads. Restoring the noise distributions gives world $i+1$.

Steps H1, H3 and H4 take $(2u'+1)\hat{t}+2t'+1$ hops in all, which is at most 3 units. Here and below, at most $u+t'+2$ duals share a carrier column, and at most $u'(u+t'+2)+1$ share a fingerprint column, as Lemma 13 requires of the heights $h$ and $a$.

### K.3 Faults are rare

We work in the world after H1. On $\mathsf{F}$, the view $\pi'$ passes $\mathsf{Chk}$, so unless it is a leaf it holds an accepted chain proof. We apply Lemma 11 to $\mathsf{Step}[\pi']$, with $\varsigma$ holding the attacker's output, $\tau$, $\gamma$ and all the duals. A false $J_j$ or a false read of memory is a collision, and a claim that costs $k$ moves holds except with probability $k\varepsilon_c$. Let $X_j=\xi_0^{\top}Z[j]$. Below, $\tilde{E}[j]$ is the column that a step computes, which need have nothing to do with the top carrier.

*Case $`l'<i`$: both readers should stop at $\pi'$.* The level key erases what $\xi$ sees, so $|\xi_0^{\top}\tilde{E}[j]|\le mB_S$ in any step $j$ that passes. The steps therefore keep the invariant $|v^{x\top}\hat{F}|\le jB_1$, and $|v^{x\top}F'|\le B$ at a cost of $L+1$ moves. For a leaf, $F'=0$. If $`\pi^{*}=\pi'`$, then $`\mathsf{valid}_i`$ holds and $`\mathsf{e}_i=y`$, so there is no fault. Otherwise some $|X_j|\ge q/4-1-B_S>2(R+B)$, while $|X\gamma|\le R+B$. This test reads no fingerprint dual, so we free them all, for one unit. Then $\gamma$ is independent of $X$, and (W3) bounds the probability by $2^{-u'}$.

*Case $l'=i$: the reader $\xi$ should stop at a child of $\pi'$.* Let $\mathsf{U}$ be this part of $\mathsf{F}$. Let $`c^{*}=1`$ if $x_1$ is false, and $`c^{*}=2`$ otherwise. Then $`x_{c^{*}}`$ is false and $`l_{c^{*}}<i`$. In any step $j$ that passes, and for $w$ a sentinel or $\xi$, Lemma 15 gives

```math
w_0^{\top}\tilde{E}[j]=w_0^{\top}(\tilde{E}_{c^{*}}[j]+k_{l_{c^{*}}}b_{c^{*}})
```

up to $m(B_S+B_C)$. For $\xi$, this is $`\bar{q}b_{c^{*}}`$, up to $3m(B_S+B_C)$ in all. We show first that the bits $`b_{c^{*}}`$ are those of the view $`\pi^{*}`$, and then that the chain proof vouches for $`\pi^{*}`$.

(a) *Each bit agrees with the view.* Let $Z_j$ say that the bit $`b_{c^{*}}`$ in $S_j$ differs from $`\pi_j^{*}`$. To bound $\Pr_j[\mathsf{U},Z_j]$, we make that bit visible outside mode $j$. Plant a *window* $\vartheta$, which is a fingerprint dual for $\xi$ and the $`j`$th unit vector, and so sees only column $j$. Slide from step 1. The value $\vartheta^{\top}\hat{F}$ is within $kB_1$ of 0 at each step $`k<j`$, and of $`\bar{q}b_{c^{*}}`$ at $k=j$, at a cost of $j+1$ moves. On $Z_j$ it is thus near $`\bar{q}(1-\pi_j^{*})`$. It stays there up to step $L+1$, where $\hat{F}=F'$ makes this an event of $\varsigma$. Sliding that far and returning to mode 0 takes $L+2-j$ moves. Now the window and the top carrier disagree: since $|\xi_0^{\top}k_i|\le B_S$, the difference $Y=X_j-\vartheta^{\top}F'$ has $|Y|\ge q/4-2B>2(R+B)$.

Such a difference should have made $\eta_x$ long. To see this, plant a fingerprint dual $v_c^0$ for $\xi$ and for $\gamma_c$ with entry $j$ set to zero. The vector $`v_c^x-v_c^0-\gamma_{jc}\vartheta`$ has message 0 and noise at most $3B_0$, so its product with $F'$ is at most $B$, at a cost of $L+1$ moves. Then for all $c$,

```math
|\eta_c^0+\gamma_{jc}Y|\le R+B,\qquad\text{where }\eta_c^0=\sum_{k\ne j}\gamma_{kc}X_k-v_c^{0\top}F'.
```

Keep only this test and the bound on $Y$, and free $v$, $v^x$ and $v^z$. Row $j$ of $\gamma$ is then independent of $Y$ and the $\eta_c^0$, and (W3) bounds the probability by $2^{-u'}$. The cost is one unit and $2L+4$ moves.

(b) *The chain proof vouches for the view.* On $\mathsf{U}$, slide from mode 0 with the following invariant. At step $j\le L$, stack $`c^{*}`$ is the true stack of $`\pi_1^{*},\ldots,\pi_j^{*}`$, and $`v^{\top}(\hat{F}-\hat{F}_{c^{*}})`$ is within $j(B_1-B_S)$ of $`\omega_0k_{l_{c^{*}}}\sum_{k\le j}\pi_k^{*}\gamma_{k\cdot}`$. Step $j$ adds an error of at most $m(B_S+B_C)+2mB_0$, so it keeps the invariant unless $Z_j$ holds. At later steps, $\hat{F}=F'$, the registers and stacks are unchanged, and within range $`c^{*}`$ the state is that of the true run on $`\pi^{*}`$ and $`\hat{F}_{c^{*}}`$.

After step $T$ we have $`\mathsf{Chk}(\pi^{*})`$ and $`(l^{*},x^{*},F^{*})=(l_{c^{*}},x_{c^{*}},\hat{F}_{c^{*}})`$, so $`\mathsf{valid}_i`$ holds. Also

```math
y-\mathsf{e}_i=\omega_0(k_{l^{*}}\pi^{*}-k_i\pi')\gamma-v^{\top}(F'-F^{*})
```

is at most $L(B_1-B_S)+LB_S=B$. This contradicts $\mathsf{F}$, so $\Pr\mathsf{U}$ is at most $T$ moves plus the $L$ terms of (a).

The moves total $2L^2+5L+1+T$, which is at most $3L^2+T$ for $L\ge 6$. With Section K.2, the units total $L+4$. This proves Theorem 4. ∎

Lean proves the induction over levels and the bound on faults, with the hops, the moves, the noise bounds and the invariant of the stacks and RAM steps as hypotheses (Section N).

### K.4 One string for every depth

A larger cap needs smaller noise. But the honest string is uniform and has no noise in it, so the reduction can choose $\sigma$ to suit the attacker.

**Corollary 16 (forms of the assumption).** Suppose that the tools are secure.

- (i) If LWE at $(n,q)$ is hard at $\sigma=q\lambda^{-c}$ for every constant $c$, then one string serves every polynomial $\bar{W}$, where $\mathsf{TGen}$ is told $\bar{W}$.
- (ii) That hypothesis implies hardness at $\sigma=q\lambda^{-c(\lambda)}$, for some $c(\lambda)\le\log_2\lambda$ that tends to infinity. With this integer as advice, one $\mathsf{TGen}$ serves every polynomial $\bar{W}$, for all large $\lambda$.
- (iii) At a fixed ratio $q/\sigma=n^c$, sizes grow with the depth. Write the ratio that suffices in Theorem 4 as $`n^k\,\mathsf{P}\,\bar{W}^{1.5}`$, where $k$ is a constant and the polynomial $\mathsf{P}$ does not depend on $n$. The modulus condition holds for $c>k$ and $`n\ge(\mathsf{P}\,\bar{W}^{1.5})^{1/(c-k)}`$, and it fails for $`n<\bar{W}^{1.5/c}`$.
- (iv) The cap $\bar{W}=2^{\lambda}$, for $d>\lambda$, is served by putting $3\lambda$ for $\lambda$ in all parameters, with ratio $2^{2\lambda}$ and with errors below $2^{-2\lambda}$ for LWE and the four tools. This is subexponential hardness, at parameter $\lambda^{O(1)}$.

*Proof.* Theorem 4 accepts any $\sigma$ between the smoothing bound and the bound from the modulus, so (i), (iv) and the first claim of (iii) follow by substitution. The second holds because $R\ge\bar{W}B_0\ge\sigma\bar{W}^{1.5}$. For (ii) we use [Bellare's](https://eprint.iacr.org/1997/004) diagonal argument. Let $N_c$ be a value of $\lambda$ from which on circuits of size $\lambda^c$ have advantage at most $\lambda^{-c}$ at $\sigma=q\lambda^{-c}$. Let $c(\lambda)$ be the largest $c\le\log_2\lambda$ with $N_1,\ldots,N_c\le\lambda$, or 1 if there is none. It tends to infinity, so it exceeds the exponent that any polynomial $\bar{W}$ needs once $\lambda$ is large. ∎

The large modulus stays within the usual theory. [Peikert, Regev and Stephens-Davidowitz](https://eprint.iacr.org/2017/258) (Corollary 5.2) give a quantum reduction from worst-case lattice problems to decision LWE at any modulus, for noise of width at least $2\sqrt{n}$, and Theorem 3.1 of [Peikert](https://eprint.iacr.org/2010/088) makes their continuous noise discrete.

## L. Sizes

### L.1 Theorem 1, around a supposed node proof

These are estimates for a design on paper, which sizes.py in [the page's code](../../code/recursion/merged-sentinels/) computes from Section F.1 ([output](../../code/recursion/merged-sentinels/sizes.out)). Three properties of the node proof enter: its length without the fingerprint, the time $t_X$ of its extractor, and the *slack*, the factor by which $\beta_e$ exceeds its honest value. We take $W=2^{20}$, $\mu=8$, $\sigma=7$ and $\nu\approx 2^{-64}$, and an attacker with $Q=T=2^{64}$ and $b=1/2$. The bound of Theorem 1(c) says something once $2.2(D+1)\varepsilon_1<b/W$. We give half of this room to $\beta$, a quarter to Module-LWE and a quarter to the other terms.

**The wallet proof.** Those other terms fill at most about a hundredth of their quarter, so the bound of (c) comes to about $b/(4W)=2^{-23}$. To conclude soundness, the wallet proof's error at $Q$ queries must be below that. Grover's search finds a challenge in a set of density $\varepsilon$ with probability about $4Q^2\varepsilon$, so the wallet proof needs a round error below about $2^{-153}$. The $2^{-128}$ of profile P1 covers about $2^{51}$ queries.

**The extractor's time.** At $D=64$ the half means $`\beta\le 2^{-31.5}`$. For a reference value of $t_X$, suppose that the node proof is a lattice fold with four rounds, 100 columns and 16 work bits. The extractor in Theorem 1 of [quantum extraction for one lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md) makes $1+400\kappa'$ runs for 100 columns, where $\kappa'$ is the length of the amplification in one fork, about $Q^2/\beta$ up to constants and logarithms. At this error that comes to time $2^{234}$, $2^{237}$ and $2^{241}$ for $D=8$, 64 and 1,024, and at $D=64$ the theorem asks for a round-by-round error of about $2^{-181}$. The paragraph on constants there keeps the formula for $\kappa'$ at any number of columns, and only tightens the condition on collisions. These times count a run as $T$ steps, in the model of Section E. Without quantum RAM they are squared, to $2^{474}$ at $D=64$. The second table shows that the sizes depend little on $t_X$.

At $D=64$ the theorem on the fold also asks that no value of a column's challenge have probability above about $2^{-163}$, against $2^{-133}$ on that page. The fold's own lattices must hold at time $2^{238}$, and by Theorem 2 there the one for views needs a Module-LWE advantage below $2^{-54}$. By the rule below, that is a block size above 1,100, where that page's sets aim at 624 and 863. The node proof's length has to be taken at these values.

**The lattice.** The quarter means $\mathrm{Adv}\le b/(4W\cdot 2.2(D+1)\cdot 8(u+t)u')$, about $2^{-44}$ at $D=64$. This must hold at time $2t_X$, which dominates $T_K+T'$. We read the advantage as the time divided by $2^{0.265\cdot\mathrm{block}}$, the quantum core-SVP cost of the primal attack ([Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092)), and take the least rank that suffices. At the reference times the BKZ block sizes come to between 1,065 and 1,129, against 863 for ML-DSA-87. Each secret has $2^{39}$ to $2^{53}$ scalar samples, and the estimate leaves out the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms, which gain from many samples (see [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046)).

**Sizes.** Shorter proofs take more keys, so we cap the keys per merge, at 0.5 TB for $f=2$ and 2.5 TB for $f=16$. Each row is the shape with the smallest mergeable proof under its cap, on a grid of $d$, $L$, $\mathsf{b}$, $p$ and $\kappa$, at the reference time and with no slack.

| Node proof | $f$ | $D$ | Mergeable proof | Keys per merge | Time for the keys | $d,n,u,u',t,L$ | $\log_2q,\log_2p,\mathsf{b},\kappa$ |
|-|-|-|-|-|-|-|-|
| 150 kB | 2 | 64 | 2.0 MB | 378 GB | 48 s | 256, 37, 64, 8, 199, 1 | 107, 48, 4, 2 |
| 300 kB | 2 | 64 | 3.0 MB | 400 GB | 42 s | 256, 44, 64, 8, 254, 1 | 127, 64, 8, 2 |
| 900 kB | 2 | 64 | 6.7 MB | 497 GB | 58 s | 512, 27, 54, 8, 237, 1 | 154, 80, 16, 1 |
| 300 kB | 2 | 8 | 2.8 MB | 393 GB | 44 s | 256, 41, 48, 7, 254, 1 | 119, 60, 6, 1 |
| 300 kB | 2 | 1,024 | 3.9 MB | 448 GB | 49 s | 512, 22, 82, 12, 162, 1 | 122, 50, 10, 2 |
| 300 kB | 16 | 64 | 3.2 MB | 2.5 TB | 263 s | 256, 45, 64, 8, 275, 1 | 128, 60, 10, 2 |

Depth costs little in proof size: going from 8 levels to 1,024 takes the mergeable proof from 2.8 MB to 3.9 MB. That is because $u$, $u'$, $\log_2q$ and the rank grow only with $\log D$. The key table grows faster, since it has keys for each pair of levels. It has about $2^{58}$ bytes at $D=64$, and $2^{66}$ at $D=1024$. By Lemma 5, the weight cap leaves room for $2^{19.9}$ leaves at $f=2$ and $2^{18.4}$ at $f=16$. The level cap allows at most $f^D$, which is 256 in the row with $D=8$, and merges that add one leaf at a time hit it at $D+1$ leaves.

Under the same cap, varying the node proof's other two properties changes the second row as follows.

| $t_X$ | $2^{128}$ | $2^{192}$ | $2^{237}$ | $2^{300}$ | $2^{474}$ | $2^{237}$ | $2^{237}$ |
|-|-|-|-|-|-|-|-|
| Slack | 1 | 1 | 1 | 1 | 1 | $2^{10}$ | $2^{20}$ |
| Mergeable proof | 2.6 MB | 2.8 MB | 3.0 MB | 3.2 MB | 3.7 MB | 3.5 MB | 4.1 MB |

**Time.** A merge reads up to $2f-1$ keys for the carrier and $f+1$ for fingerprints. Let $q$ be a product of primes of at most 50 bits, the *limbs*, each 1 modulo $2d$, and let keys be expanded in evaluation form. Then each limb of a key's coefficient takes one word of pseudorandom output (cut to the limb's width, and drawn again if it is not below the limb, so that keys are uniform) and one multiply-add per column that it meets. [Our kernel](../../code/recursion/merged-sentinels/carrier_kernel.c) does both in [0.56 ns](../../code/recursion/merged-sentinels/carrier_kernel_times.out), with AES-256 in counter mode on one core of a Xeon 8375C. The times in the table are estimated from this rate. The node proof comes on top of them, with a witness of about $2^{23}$ coefficients in the second row. The key table's seed is public, so taking the output of AES under it for the ideal function of Section D.1 is an assumption about a known key, which the usual security of AES does not imply.

**The verifier** reads one fingerprint key for the top check, which is 104 GB in the second row. If the node proof has it combine the keys with each node's challenges outside the circuit, then it also reads a merge's keys for every live node. The history keeps a digest for each round of each node proof. For the fold above, a digest is fixed in one run and must then resist a search for the time of the reductions. With the value that the page on one fold takes for such a game, this needs digests of 67 bytes at $D=64$. A cut takes 35 bytes: a 32-byte hash, a level and a width.

### L.2 Theorem 4

Theorem 4 is far from any practical size. At $\lambda=128$ it needs $t'=77{,}570$ refresh chains. Each of a chain proof's two roots is at least as long as the block that it binds, and a block holds a whole $J_j$, so $L\ge 2am\log_2q>2^{56}$. The same script gives the following figures for $d=32$ and $l_B=2^{30}$. It takes $L$ at this lower bound, and so does not count the batch proof. Each exponent holds to about one bit for any LWE dimension $n\le h/5$.

| | $\bar{W}=2^{10}$ | $\bar{W}=2^{30}$ |
|-|-|-|
| Ratio $q/\sigma$ | $2^{230}$ | $2^{250}$ |
| Proof, in bytes | $2^{78}$ | $2^{78}$ |
| Fingerprint keys, in bytes | $2^{109}$ | $2^{109}$ |
| Factor on $\varepsilon_L$ | $2^{90}$ | $2^{110}$ |
| Factor on $\varepsilon_c$, without $T$ | $2^{124}$ | $2^{145}$ |
| Statistical term, at least $\bar{W}L2^{-\lambda}$ | $2^{-61}$ | $2^{-41}$ |

Every reduction samples the string, and so runs for more than $2^{111}$ steps. With tools of 128-bit security, the bound is therefore vacuous. The batch argument in Theorem 1 of [batching from LWE](../short-proofs/coinless-lwe-batching.md) has proofs of $2^{199}$ bits already at $2^{17}$ gates, and with it every figure would be far larger.

## M. Comparisons

The closest published construction to Theorem 1 is the multi-hop batch argument of [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236). It extracts one preset leaf, straight-line, from LWE and with no oracle. Its proof grows by $\mathrm{poly}(\lambda)$ bits per level, and its verifier reads the tree. In their hashed variant, for complete trees of a fixed arity and at most $\lambda$ levels, the verifier reads only a hash of the statements, and the growth per level is multiplied by a statement's length. Our mergeable proof has no such growth, but the history keeps at least one digest per live level, so without cuts our total also grows at least linearly with the depth. They go on to batch any polynomial number of leaves by reshaping the tree, keeping a short sequence of proofs like the digits of a binary counter. That covers the range of Lemma 5, and is asymptotically smaller than our proof with its uncut history. What Theorem 1 adds is a graph of adaptively chosen shape, at a loss of $W$, with one proof per merge, any node proof of small knowledge error, and cuts that need no proving.

Two other pages also keep something for each node.

- [One kept symbol per node](kept-symbol-merge-node.md) adds 16 bytes to a node's digests, and list-decodes the bodies of proofs by rewinding. It reaches all the leaves and needs no carrier, but it is classical, and its one concrete node keeps about 400 bytes of digests per merge. Theorem 1 asks only for a knowledge error, and pays for that with megabytes and the factor $W$.
- [Keeled nodes](keeled-escrow-nodes.md) have concrete sizes, and a bound of about 100 bits against classical attackers, given correct circuits. Each node that has been merged into another keeps 14 to 40 kB, where ours keeps only digests.

Theorem 4 has two close relatives, in [self-incriminating recursion](self-incriminating-recursion.md), from circular LWE, and [ranked records](../systems/ranked-records-ledger.md), from LWE at a polynomial modulus. Both give mergeable arguments for trapdoor languages, with a loss that does not depend on the depth, no cap on the weight, and a trapdoor setup that needs no $\bar{W}$. In both, merges with fresh randomness are unlinkable. But their proofs carry encrypted arrays with room for a whole run of the child's verifier and of the decider, and so grow polynomially with the relation and the decider. Here the carrier is linear in the child's length, and a short chain proof stands in for the run of the child's verifier. What Theorem 4 adds is a proof size that is linear in the statement and the witness.

## N. Lean proofs, and the limits of Theorem 4

The [Lean development](../../lean/recursion/merged-sentinels/) proves Lemma 1 (`walk_lemma`, and `random_signs` for (W3)), Lemma 2 (`convolution`), Lemma 12 (`short_right_inverse` and `short_right_inverse_small`) and Lemma 15 (`LevelKeys.patterns`, and `LevelKeys.selector` given the correctness of (F)). It proves the main steps of Lemmas 3, 5, 7, 8, 10, 13 and 14, which its README lists.

It also proves a skeleton of each theorem's induction over levels, in an abstract model without running times. The skeletons take the cryptographic steps as hypotheses, so neither theorem is proved in Lean from its assumptions. That of Theorem 1(b) (`multistep_bound`) uses the potential of Section B and has the constants of Section F.4. That of Theorem 4 (`mainHops_closed`) derives the bound on faults from invariants of single steps. The worlds that are shown to meet their hypotheses have no noise and no attacker. Propositions 2 and 3, Corollary 16 and Theorems 17 and 18 are on paper only.

Our theorems are for ternary coefficients. [Fixed-size merging to a capped depth](capped-fixed-size-merging.md) sketches a walk with Gaussian coefficients in a ring (Lemma W) for a related carrier, which it calls a digest.

Theorem 4 recovers one leaf, chosen by the selector and not by declared probabilities. Its proofs show their witness or their children's statements, which Section O.2 remedies. A system that used it would have to supply three things. The string must come from a source that nobody controls, since the theorem gives no soundness against someone who has planted secrets in it. The cap $\bar{W}$ must be agreed by consensus, since Verify does not check it. We expect that this extractor needs some cap, because the reader picks up noise at every merge on its path, even an honest one. And $`V_{\mathcal{L}}`$ must read the name of the network, since a leaf does not depend on $\mathsf{rt}$ and would otherwise be valid under every string.

## O. Extensions of Theorem 4

The proof of Theorem 4 gives more than its statement. It can follow paths that have nothing to do with false statements, and it survives a change that hides a merge's children. We prove both, and end with two sketches. The symbols are those of Sections I to K.

### O.1 The general form

In Theorem 4, "false" means outside $`\mathcal{L}^{*}`$, and it does two jobs. It steers the carrier, since the selector picks a false child. It is also the property that we trace from the top down to a leaf. Only the first job is done under encryption. The second is done by the reduction, which knows much more, including everything that the attacker has output. So we can give the two jobs to different functions: a *selector* that picks a child, and a predicate that marks some statements as *bad*. All we need is that the selected child of a bad statement is bad.

For example, let a statement be a node of a Merkle tree, together with its height. A merge checks one hash and adds 1 to the height, and only statements of height 0 have witnesses. Let the trapdoor $\tau$ be a path, with one bit for each height, and let the selector follow it. Suppose that the attacker outputs a complete tree, with a proof for its root. Call a statement bad if it is one of the nodes that $\tau$ passes through in that tree. Barring a hash collision, the selected child of a bad statement is bad. So the extractor returns a witness for the leaf at the end of $\tau$.

In general, fix a number $f$ of children and four efficient functions.

- $\mathsf{Base}(x;w)$ says that $w$ is a witness for the leaf statement $x$. It replaces $`V_{\mathcal{L}}`$.
- $\mathsf{Mrg}(x;x_1,\ldots,x_f,\mathsf{aux})$ says that $x$ is a merge of the $x_c$, given an auxiliary string of bounded length. It replaces $\mathsf{IM}$, and as before it must imply $\mathsf{w}(x)>\max_c\mathsf{w}(x_c)$.
- The selector $`c^{*}(\tau,x,x_1,\ldots,x_f,\mathsf{aux})`$ is a circuit that names one child.
- $\mathsf{Bad}(x)$ may also read $\tau$, advice and the attacker's output. It may read no dual, and no trapdoor of (B) or (S).

The construction of Section J changes little. An inner body lists $\mathsf{aux}$ and all $f$ pairs $(x_c,l_c)$. The tool (F) is now assumed for the $f-1$ functions $`[c^{*}(\tau,\cdot)=c]`$ with $c\ge 2$, and $l_B$ is the length of its decryption program. For each such $c$ we build a selector matrix $C^{(c)}$ from that bit, and a merge sets

```math
E=\hat{E}_1+\sum_{c=2}^{f}C^{(c)}\mathsf{G}^{-1}(\hat{E}_c-\hat{E}_1).
```

The noise bound $B_C$ is accordingly multiplied by $f-1$. The step circuit keeps a register, a stack and a range of RAM steps for each child, and the payload has $L=(f+1)(n_0+d)+|\mathsf{aux}|+n_w+a\lceil\log_2q\rceil+|\Pi|$ bits. We may also relax the rule $l=1+\max_cl_c$, and let $\mathsf{Chk}$ accept any level with $`\max_cl_c<l\le\mathsf{w}(x)`$. No honest algorithm runs $\mathsf{Bad}$, so its cost affects neither the string nor the proofs.

**Theorem 17 (general form).** Let $`\mathsf{A}^{*}`$ be any efficient event that implies acceptance, $\mathsf{w}(x)\le\bar{W}$ and $\mathsf{Bad}(x)$, and that reads no dual and no trapdoor of (B) or (S). Suppose that in any world, the attacker, followed by an efficient algorithm that knows $\tau$ and all the duals, has probability at most $\varepsilon_C$ of finding a merge that passes $\mathsf{Mrg}$ in which $x$ is bad and $`x_{c^{*}}`$ is not. Assume the four tools, with (F) as above. Let the modulus condition of Theorem 4 hold at the $B$ of this construction, and take $\delta_4$ at its $L$ and $T$. Then hiding holds as it does there. The probability that $`\mathsf{A}^{*}`$ holds and $\mathsf{Extract}$ does not return a bad $x'$ with a $w'$ for which $\mathsf{Base}(x';w')$ holds is at most

```math
(\bar{W}+1)(\delta_4+\varepsilon_C).
```

The errors are taken at a size that also covers $\mathsf{Bad}$ and $`\mathsf{A}^{*}`$.

*Proof.* Write $\mathsf{Bad}(x)$ for $`x\notin\mathcal{L}^{*}`$ throughout Section K. The hops require that a test not read the duals being switched, and Lemma 11 requires a sampler without the trapdoors of (B) and (S). The restrictions on $\mathsf{Bad}$ and $`\mathsf{A}^{*}`$ give both.

The meaning of a merge is used only in the case $l'=i$, which needs three facts about the child $`c^{*}`$. Its level must be below $i$, and $\mathsf{Chk}$ still tests this. The duals must see that child in $E$, up to $mB_C$, and this follows from Lemma 15 for each $C^{(c)}$. And its statement must be bad. The merge is listed in the view $\pi'$, which the duals decode, so this fails with probability at most $\varepsilon_C$ at each level. ∎

A simple selector needs fewer tools. If it is a branching program in the bits of $\tau$, as in the example, the matrices $C_k$ can encrypt those bits directly, and we need no homomorphic encryption (F). With $f=1$ there is nothing to select, and the $C_k$ go too.

[Self-incriminating recursion](self-incriminating-recursion.md) (Section E.1) is also stated for general predicates $\mathsf{Base}$ and $\mathsf{Mrg}$, with an invariant that merges preserve.

### O.2 Hiding the children

So far a proof hides nothing. A leaf's payload shows its witness, and an inner payload shows its children's statements and levels. The carrier is a deterministic function of the children, so it confirms any guess at them.

The carrier is easy to mask, because it is linear: we add an encryption of zero to each column. Under the uniform string this makes the column nearly uniform, while under a planted string the duals see only a little more noise. To hide the body, we replace it by a proof that a valid body exists.

That takes one more tool, (Z), the outer proof in Section D of [self-incriminating recursion](self-incriminating-recursion.md). It proves that a circuit is satisfiable. Its key is a matrix $A_Z$, with its own dimension and modulus, and a key $k_H$ for a correlation-intractable hash (one for which it is hard to find an input where it agrees with a given circuit). We need two properties.

- It is statistically witness-indistinguishable. For almost every $A_Z$, proofs of one statement from any two witnesses are within statistical distance $`\varepsilon_{\mathrm{WI}}`$ (Lemma 3 there).
- If an LWE secret is planted in $A_Z$, that secret extracts a witness from an accepted proof, except with probability $\varepsilon_Z$, even if the attacker knows the secret (Lemma 4 there).

We add the key of (Z) to the string, along with a matrix $A$ shaped like $A_Z$, a target vector $c_Z$, and a block $`A_0\in\mathbb{Z}_q^{h\times 2m}`$. All of them are uniform and lie under the root $\mathsf{rt}$. The block $A_0$ joins layer 1, with message 0 in every pattern. Then we make three changes.

1. A merge adds $`A_0\mathsf{r}_j`$ to column $j$ of $E$, for a uniform binary $`\mathsf{r}_j`$. Step $j$ of the chain proof takes $`\mathsf{r}_j`$ as a further binary input, and $B_C$ grows by $2B_0$ to cover the noise.
2. At levels $l\ge 1$, the body is replaced by a (Z)-proof of "some body passes the old check for this $(l,x,F)$, or $`c_Z=A\mathsf{r}^{*}`$ for some binary $`\mathsf{r}^{*}`$". The predicate $\mathsf{Chk}$ verifies that proof, and this new $\mathsf{Chk}$ is what the chain proof runs on the children.
3. Prove makes a leaf as before, and outputs a *wrapper* around it, an inner node with that leaf as its only child. Its carrier has the columns $`\hat{E}_1[j]+A_0\mathsf{r}_j`$, with no selector. The old check accepts a wrapper if $l=1$ and its chain proof is accepted for the form of $\mathsf{Step}[\pi]$ with one child, whose listed fields are $l_1=0$ and $x_1=x$. A wrapper uses up one level, so at every inner node the test on levels becomes $l\le\mathsf{w}(x)+1$.

The second branch of the new statement is the *simulation trapdoor* of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates a secret for it, since $c_Z$ is part of the uniform string, and whoever found a preimage $`\mathsf{r}^{*}`$ could forge proofs. For privacy it is enough that one exists.

**Theorem 18 (hidden children).** Make these changes to the scheme of Theorem 4, with parameters that meet its conditions for the cap $\bar{W}+1$ at the new $L$, $T$ and $B_C$. Take $\delta_4$ at these values, and the LWE advantage for the string that includes $A_0$. Completeness is still perfect.

- (a) For all but a negligible fraction of strings, some binary $`\mathsf{r}^{*}`$ has $`c_Z=A\mathsf{r}^{*}`$, and the following holds for any such $`\mathsf{r}^{*}`$. Let $\mathcal{D}(x,l)$ draw a uniform carrier $E$, compute $F$ from $E$ and $l$, and make the (Z)-proof from $`\mathsf{r}^{*}`$. If Prove on a witness, or Merge on accepted proofs, makes a proof of $x$ at level $l$, then that proof is within statistical distance $`L2^{-\lambda}+\varepsilon_{\mathrm{WI}}`$ of $\mathcal{D}(x,l)$.
- (b) An efficient test tells the string of $\mathsf{TGen}$ from a uniform one with at most the advantage given in Theorem 4. Extraction fails on $`\mathsf{A}^{*}`$ with probability at most $(\bar{W}+2)(\delta_4+\varepsilon_Z)+\varepsilon_A$. Here $\varepsilon_A$ is twice the LWE advantage at the parameters of (Z), plus a negligible term.

So a proof cannot be linked to its children, beyond what its statement and level reveal. A simulator that draws a uniform $`\mathsf{r}^{*}`$ and sets $`c_Z=A\mathsf{r}^{*}`$ changes the string by a negligible statistical distance, and samples $\mathcal{D}(x,l)$ efficiently. This gives zero knowledge apart from the level. The strings that $\mathsf{TGen}$ makes are among the exceptions in (a), since their reader can decode a leaf.

*Proof.* A wrapper has $l=1\le\mathsf{w}(x)+1$, and the children of a merge have $`l_c\le\mathsf{w}(x_c)+1\le\mathsf{w}(x)`$. The outer proof is complete for every key, so completeness carries over.

(a) Except for a negligible fraction of strings, $A_Z$ has the first property above and $c_Z$ has a binary preimage $`\mathsf{r}^{*}`$ (Lemma 2 of [self-incriminating recursion](self-incriminating-recursion.md)). Likewise $`A_0\mathsf{r}_j`$ is within $2^{-\lambda}$ of uniform, by the leftover hash lemma, since $`\mathsf{r}_j`$ has at least twice as many bits as a column.

First make the (Z)-proof from $`\mathsf{r}^{*}`$, at cost $`\varepsilon_{\mathrm{WI}}`$. The fingerprint is a function of $E$ and $l$, so the output now depends on the children only through $(x,l,E)$. Then make the $L$ columns of $E$ uniform, at cost $L2^{-\lambda}$. The result is $\mathcal{D}(x,l)$.

(b) $\mathsf{TGen}$ leaves $A_Z$, $A$ and $c_Z$ uniform, and freeing $\xi$ makes $A_0$ uniform with the rest of layer 1. So its string still looks uniform. For the analysis, plant secrets in $A_Z$ and $A$, and make $c_Z$ an encryption of 1 under $A$. Neither $`\mathsf{A}^{*}`$ nor $\mathsf{Extract}$ reads these secrets, so this costs $\varepsilon_A$, once. Every $`A\mathsf{r}^{*}`$ with $`\mathsf{r}^{*}`$ binary decrypts to 0, so the second branch is now false.

Follow Section K, with one more level, and let the tests hold the secret of $A_Z$. The only inner body that the proof opens is that of the view $\pi'$, when it bounds $\mathsf{F}$. We extract this body from its (Z)-proof, which fails with probability at most $\varepsilon_Z$ at each level, and apply Lemma 11 to the chain proof inside it. In a passing step, the mask changes what a dual sees in a column by at most $2mB_0$, which the larger $B_C$ covers. If the body is that of a wrapper and $l'=i$, put $`c^{*}=1`$. Then $`x_{c^{*}}=x'`$ is false and $`l_{c^{*}}=0<i`$, and the first display of Section K.3 holds up to $mB_S+2mB_0\le m(B_S+B_C)$. The rest is unchanged. ∎

The price is size. A (Z)-proof grows polynomially with the circuit that it proves, and that circuit runs $\mathsf{IM}$ and evaluates the decider under (F). So proofs are now polynomial in the length of a statement, where they were linear, and they grow with $\mathsf{IM}$ and the decider. They stay linear in the witness, and do not grow with the time of $`V_{\mathcal{L}}`$.

The level stays visible. Under the rule $l=1+\max_cl_c$, it gives away the depth of the merge graph. With the freer levels of Section O.1, it can instead be a consensus counter such as the block height, which the verifier tests in place of the weight. A wrapper then takes the current count in place of $l=1$. A parent must have a later count than its children, and $\bar{W}$ must cover the counter's range over the life of the system.

Part (a) is for true randomness. With seeded randomness, privacy is computational. The randomness should then come from a pseudorandom function under a secret seed, applied to a nonce and to the whole call: the string and context, the software build, $x$, $l$ and the children. If two merges share their $`\mathsf{r}_j`$, the masks cancel in the difference of their carriers, which again confirms a guess at the children. Two runs of (Z) that share their randomness can reveal both bodies (Proposition 4 of [self-incriminating recursion](self-incriminating-recursion.md)).

### O.3 Two sketches

**Smaller proofs.** In Theorem 4, each bit of the payload costs a column of $h$ residues, most of which make room for the refresh chains. The step $\hat{\rho}\eta$ is a sum over the columns of $\hat{\rho}$, so the chains could be planted, added to the sentinels and freed one at a time on layer 1, which alone sets the height of the carrier. The reader is freed last, because the sentinels' message on $`M_{j^{*}}`$ depends on it until all the chains are in. Next, $t$ readers could share the header and the sentinels, each reading a symbol modulo $p$ as in Section D. A column of about $n+u+2t$ residues would then carry $t$ symbols, and for large $t$ the carrier would be about $2\log_2q/\log_2p$ times as long as the payload. We took $q>2^{\lambda}$ to keep the duals linearly independent, and $\lambda$ extra rows do the same for a small prime $q$. With a cap fixed at setup, such a $q$ and a $p$ that is a large power of the noise bound, a proof that does not hide its children would approach three times the length of its payload, which it holds beside the carrier.

**Reductions without advice.** The reductions take advice because Lemma 12 shows that the short inverse $V$ exists, and does not find it. The other advice in Section K.1 is the $\hat{\rho}$ and the rests of the noise, and a reduction that can find $V$, or does not need it, can sample these itself in extra time $\bar{W}\cdot\mathrm{poly}$. Fix a cap $D$ on the weight at setup, put an independent uniform $(R_l,k_l)$ in the string for each $l\le D$, and let circuits read it through the root. Level keys then have no layers, so Lemma 14 is not needed, and all we ask of $P$ is rank $u$. The price is a string that grows in proportion to $D$.
