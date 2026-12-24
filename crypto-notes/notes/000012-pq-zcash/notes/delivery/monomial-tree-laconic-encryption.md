# Laconic encryption and one-round threshold batch release from a monomial tree

An address that holds a post-quantum public key is long. Could a payer encrypt to a short number instead? Suppose that everyone's keys sit in a public *registry*, and that the payer knows only a digest of it. *Laconic encryption* uses that digest to encrypt to whichever key sits at a given index. The recipient decrypts with their secret key and a public *witness*, which plays the part of a Merkle path.

A second question calls for the same tool. Can transactions stay encrypted until they are mined? Let each be encrypted under a committee's key, for a few time slots, and labeled with a pair: an index, and a *tag* that identifies the transaction. In each slot a block fixes a *batch* of such pairs, and any $k$ of the $N$ members send one message each. Together these messages should open exactly those of the slot's ciphertexts whose pairs are in the batch. We call this *batch release*.

We build both from Module-LWE, on one tree. The usual lattice tree is narrow, because a ciphertext pays for every child at every level. Our nodes have up to 512 children, and a ciphertext pays for just one block of LWE samples per level. Three levels reach $2^{27}$ indices, with ciphertexts of 32.6 kB for laconic encryption and 63.1 kB for batch release with an honest dealer. These sizes are for chosen-plaintext security against an attacker who names the target index before setup.

## The idea

A lattice public key is a vector $\mathrm{pk}=r_0+A_0r_1$ modulo $q$, where $A_0$ is a public matrix and $r_0,r_1$ are short. To encrypt, a sender picks a short secret row $s$, sends $sA_0$ plus noise, and masks the message with $`s\,\mathrm{pk}`$. The recipient multiplies by $r_1$ and gets the mask, nearly. Our sender knows only the digest $y$, and masks with $sy$. So the sender must supply a bridge from $`s\,\mathrm{pk}`$ to $sy$, for the key at one index, without knowing that key.

Take a node with three keys, whose entries lie in the ring $`\mathbb{Z}_q[X]/(X^{256}+1)`$. Let $f(x)=f_0+f_1x+f_2x^2$ be the polynomial whose values at the points $1$, $X$ and $X^2$ are the three keys. To select a key is now to evaluate $f$ at a point $\mu$, which Horner's rule does as $f_0+\mu(f_1+\mu f_2)$.

The digest has to serve every $\mu$ at once, so we run Horner's rule with a public random matrix $B$ standing in for the point. Fix a base $b$ near $\sqrt{q}$. Any vector $w$ is $bh$ plus a short remainder, and its *high digit* $h$ is short too. Where Horner's rule would compute $\mu w\approx b\mu h$, we compute $Bh$:

```math
f_2\approx bh_2,\qquad f_1+Bh_2\approx bh_1,\qquad y=f_0+Bh_1.
```

If $B$ were $b\mu I$, then $y$ would be $f(\mu)$, up to the remainders. Instead each step errs by $(B-b\mu I)h_i$, and the errors collect into one term:

```math
y\approx f(\mu)+(B-b\mu I)\,v,\qquad v=h_1+\mu h_2.
```

This holds at all three points, with the same $y$, and $v$ is the witness. The sender adds a single *index block* $s(B-b\mu I)+e$ for the chosen point, with noise $e$. The recipient multiplies it by $v$ and gets nearly $sy-sf(\mu)$, which is the bridge.

That step multiplies the noise by $v$, so $v$ must be short. With 512 children it involves $\mu^{510}$, and even the point $\mu=2$ would ruin it. This is why the points are monomials: multiplying by $X^a$ only rotates coefficients and flips signs. Since $X^{256}=-1$, there are 512 monomials, and one block selects nine bits of the index. The value $y$ has the same shape as a key, so nodes stack into a tree.

For batch release, the leaves are hashes of the batch's pairs, and the root is cut into a short vector of digits $g$. The committee shares a key $Z$, and a one-time mask $p$ for each slot. What it releases is $p+Zg$. That is linear in the secrets, so each member can compute a share of it without talking to the others. With the release, anyone can strip the committee's key from any of the slot's ciphertexts. This leaves the message masked by nearly $s(y-y')$, where $y'$ is the hash of the ciphertext's own pair. The index blocks bridge that gap just when $y'$ is the leaf at its index, that is, when the pair is in the batch (Section F).

## What it gives and where it stops

These are the ciphertext sizes that we compute for the parameters of Section H.

| Scheme | Indices | Ciphertext |
| --- | --- | --- |
| Laconic encryption | $2^{27}$ | 32.6 kB |
| The same, to 30 registries at once, each of 29 levels | $2^{261}$ | 422 kB |
| Batch release, with an honest dealer | $2^{27}$ | 63.1 kB |
| Batch release, if seven corrupt dealers add parts to the key | $2^{27}$ | 73.2 kB |

The second row is *registration-based encryption*, in which about $2^{30}$ users register keys under 256-bit identities (Corollary 2). Its usual game lets the attacker name the target after setup, and for that game we have a useful bound only for hashed identities and classical queries. In the last two rows, a ciphertext names two slots, and a batch may use 63 of the 512 children of each last-level node. We treat the dealing of the committee's key shares as ideal. For the last row each dealer proves that its parts of the key and of the masks are short, and we estimate that proof at 77 MB per key period (Section G).

We prove that ciphertexts look uniform, in the programmable random-oracle model and against classical or quantum attackers. For laconic encryption (Theorem 1), the attacker builds the registry, provided that the target index is empty or holds an honest key. For batch release (Theorem 2), the attacker corrupts $k-1$ members at the start and then picks one batch per slot, provided that the target pair is not released in the ciphertext's slots. Let $\mathrm{Adv}$ bound the advantage against Module-LWE, and let $Q_H$ count oracle queries. At our parameters the theorems give these bounds.

| Scheme | Attacker's advantage | Failure to decrypt |
| --- | --- | --- |
| Laconic, with one fresh honest key | $`3\,\mathrm{Adv}+Q_H2^{-296}+2^{-135}`$ | $2^{-128}+Q_H2^{-255}$ |
| Batch, with 1,024 slots per key and two per ciphertext | $`78\,\mathrm{Adv}+Q_H2^{-296}+2^{-127}`$ | $`40\,\mathrm{Adv}+2^{-127}+Q_H2^{-254}`$ |

The failure bounds are for an honest sender and, in a batch, for the first opening after encryption, from correct shares. The Module-LWE instances have rank 9 to 11, with $q$ from about $2^{40.7}$ to $2^{49.3}$. Their BKZ block size is 624 or 625 by [the core-SVP estimate](../../code/delivery/monomial-tree-laconic-encryption/size.py), against 624 for ML-DSA-65. The bounds take sampling to be exact and randomness to be fresh (Section A). Deriving a laconic key or a sender's randomness from 32 bytes adds terms of order $Q_H2^{-127}$ against quantum queries, and the latter turns the $2^{-128}$ of the first row into $2^{-127}$ (Sections E and G). Against quantum queries, $\mathrm{Adv}$ is also taken at a size that grows as $Q_H^2$.

Both theorems are *selective*, meaning that the index is named before setup. To let the attacker name it later, we lose a factor of the number of indices (Corollaries 1 and 4), and the sizes above do not allow for that.

The ledger designs in these notes use neither scheme, though [a hidden non-membership lookup](../sets/hidden-non-membership-lookup.md) reuses the tree. Section G looks at what stands in the way. A laconic ciphertext of 32.6 kB would replace an ML-KEM ciphertext of 0.8 to 1.6 kB, so its size would mark its users, and fetching a witness would name the index. In both schemes a message has 191 bits, less than a 256-bit key.

In batch release, members must release once per slot, and all on the same batch, since shares on a second batch gradually reveal our scheme's key (Proposition 2). A single share cannot be checked. The failure bounds cover honest senders only, since nothing checks that a ciphertext is well formed.

There is also a more general barrier: releasing a key does not make the ciphertext available. Suppose that releases are public and do not depend on the ciphertexts, as here. Suppose too that a transaction can be mined before any honest party has seen its ciphertext, and is void unless someone then posts its contents. If the wallet stays silent, and honest parties have no other way to recover the contents, then a miner who alone holds the ciphertext, and whose block stays on the chain, can read the transaction and let it lapse, without corrupting any member (Theorem 3).

## Related work

[Döttling et al.](https://eprint.iacr.org/2023/404) introduced laconic encryption and built it from LWE, on a binary tree. [Dong et al.](https://eprint.iacr.org/2024/897) (Appendix A) sketch a selectively secure scheme whose ciphertext has the shape of ours, with one block $s(A_j-u_jG)+e$ for each bit $u_j$ of the index. Registration-based encryption is due to [Garg, Hajiabadi, Mahmoody and Rahimi](https://eprint.iacr.org/2018/919). Closest to us, [Klooß, Lai, Siemer and Swarnakar](https://eprint.iacr.org/2026/717) make it scale on lattices, with ternary trees and one ciphertext that serves several registries. We borrow the second idea. Their scheme lets the attacker name the index after setup without our loss, and their narrow nodes are much quicker to update. Section H compares the sizes and times. [Zhang, Ding, Malavolta and Döttling](https://eprint.iacr.org/2026/628) report ciphertexts of 0.148 MB for 1,000 users. [Tomita](https://eprint.iacr.org/2026/768) gives another route from LWE, and [Fiore, Kolonelos and de Perthuis](https://eprint.iacr.org/2023/1389) reach large identity spaces by cuckoo hashing.

Our equation for $y$ is a relative of the evaluation identity of [Boneh et al.](https://eprint.iacr.org/2014/356), on which [Quach, Wee and Wichs](https://eprint.iacr.org/2018/409) build laconic function evaluation. The identity also serves in the commitments of [de Castro and Peikert](https://eprint.iacr.org/2022/1368) and of [Waters, Wee and Wu](https://eprint.iacr.org/2024/1401). [Abla, Liu, Wang and Wang](https://doi.org/10.1007/978-3-030-90456-2_6) pack several bits into one encoding of a monomial $X^a$. They test its exponent for equality by a recursion of Horner's form, whose noise stays small because monomials preserve norms. We rely on the same fact, with a polynomial that interpolates keys. We drop low digits as [Chen, Genise and Mukherjee](https://eprint.iacr.org/2019/1029) do. [Albrecht and Lai](https://eprint.iacr.org/2021/202) study interpolation at monomials, and [Cini, Lai and Woo](https://eprint.iacr.org/2025/1691) use it for threshold decryption. Lattice schemes for batch decryption are given by [Xiong and Chen](https://eprint.iacr.org/2025/2158), without a random oracle, and by [Boneh, Laufer and Tas](https://eprint.iacr.org/2025/1254), without slots.

## A. Notation and conventions

**The ring.** Let $\varphi=256$ and $R=\mathbb{Z}[X]/(X^{\varphi}+1)$. Let $q\equiv 1\pmod{512}$ be prime, and $R_q=R/qR$. We identify $R^a$ with $\mathbb{Z}^{a\varphi}$ by coefficients, and $\langle\cdot,\cdot\rangle$ and $\Vert\cdot\Vert_2$ refer to coefficients. The map $`w\mapsto w^{*}`$ sends $X$ to $X^{-1}$ in every entry; multiplication by $`w^{*}`$ is the transpose of multiplication by $w$. Since $X^{\varphi}+1$ has $\varphi$ roots modulo $q$, we have $`R_q\cong\mathbb{Z}_q^{\varphi}`$, and we call the factors *residues*.

**Norms.** Let $\zeta=e^{2\pi i/512}$. Sending $X$ to an odd power of $\zeta$ embeds $R$ in the complex numbers. Let $`\sigma_1,\ldots,\sigma_{128}`$ be such embeddings, one from each conjugate pair. For a matrix $M$ over $R$, we write $\Vert M\Vert$ for the spectral norm of its integer matrix, which equals $\max_k\Vert\sigma_k(M)\Vert$. The vector of all entries of $M$ is $`\mathrm{vec}\,M`$, and $`\Vert M\Vert\le\Vert\mathrm{vec}\,M\Vert`$.

For a vector $w$, then, $\Vert w\Vert^2$ is the largest of the 128 values $\Vert\sigma_k(w)\Vert_2^2$, and by Parseval's identity $\Vert w\Vert_2^2$ is their mean. The failure bound needs something in between. Let $`\Vert w\Vert_{\sharp}^2`$ be the mean of the 14 largest values, so that $`\Vert w\Vert_2\le\Vert w\Vert_{\sharp}\le\Vert w\Vert`$. This $\sharp$-norm is a maximum of Euclidean seminorms, so it obeys the triangle inequality. Lemma 12 shows where the 14 comes from.

**Gaussians.** Put $`\rho_{\Sigma,c}(x)=\exp(-\frac{1}{2}(x-c)^{\top}\Sigma^{-1}(x-c))`$, and let $`D_{S,\Sigma,c}`$ be the distribution on a discrete set $S$ that is proportional to it. The defaults are $c=0$ and $S=\mathbb{Z}^d$. *Width* $s$ means $\Sigma=s^2I$.

At width $\eta=2.37$ and above, a Gaussian on the integers behaves like a continuous one, up to the error $`\varepsilon=4.01e^{-2\pi^2\eta^2}<2^{-157.9}`$. Our Module-LWE instances have width $`s_{*}=3.19`$. Define $s_1$ by $`s_{*}^{-2}+s_1^{-2}=\eta^{-2}`$, and put $`s_0^2=s_{*}^2+s_1^2`$, so that $s_0\approx 4.77$. For $s>s_0$ and an integer $c\ge 1$, let $s'$ solve $`s^{-2}+c\,s^{\prime-2}=s_0^{-2}`$, and put

```math
\mathrm{hw}(s,c)=s'\big/\sqrt{1-\eta^2/s^{\prime 2}}.
```

This is the *hint width*. In Lemma 4 it says how much noise we need in order to reveal $c$ linear functions of a secret of width $s$.

**Closeness.** We write $e^{\pm a}$ for a factor in $[e^{-a},e^a]$. Two distributions are *$`a`$-close* if their ratio is $e^{\pm a}$ at every point, and then their statistical distance is at most $1-e^{-a}\le a$. If distributions $P,P'$ satisfy $`P(x)=\gamma\,P'(x)e^{\pm a}`$ for a constant $\gamma$, then summing gives $\gamma=e^{\pm a}$, so they are $2a$-close.

**Proxies.** A real random vector $\xi$ has (subgaussian variance) *proxy* $\Sigma$ if $\mathbb{E}\exp\langle a,\xi\rangle\le\exp(a^{\top}\Sigma a/2)$ for all $a$. For $d,x>0$, let $\mathrm{u}(d,x)>1$ solve $\frac{d}{2}(u-1-\ln u)=x$. This is the slack that a tail bound needs: in $d$ dimensions, the squared length of a standard normal vector exceeds $\mathrm{u}(d,x)$ times its mean with probability at most $e^{-x}$.

**The assumption.** Let $A$ be uniform in $R_q^{n\times N'}$, and let $s\in R^n$ and $e\in R^{N'}$ have width $`s_{*}`$. Decision Module-LWE asks to tell $(A,sA+e)$ from $(A,\text{uniform})$. We write $\mathrm{Adv}$ for the largest difference of acceptance probabilities over distinguishers of the reduction's size. Each theorem gives the number $N'$ of samples. Transposed instances are the same problem.

**The oracle.** $H$ is a family of independent random functions, one per domain, on whole input strings. The domains *dummy* and *leaf* have range $R_q^n$, while *coin* and *dither* give uniform integers in the ranges needed. Other domains are named where they are used. Inputs are encoded injectively, so that every field can be read back. $Q_H\ge 1$ counts the queries of adversary and challenger together, and a quantum adversary queries in superposition. A reduction simulates random functions by $2Q_H$-wise independent ones, which [Zhandry](https://eprint.iacr.org/2012/076) shows to be a perfect simulation. Evaluating such a function takes time linear in $Q_H$, so against quantum queries the reduction's size is that of the adversary plus a term quadratic in $Q_H$. It is $2Q_H^2$ multiplications in a field at least as wide as the longest input, and the children of a full node take [6.0 to 8.9 MB](../../code/delivery/monomial-tree-laconic-encryption/bounds.out). At $Q_H=2^{64}$ that is more than $2^{154}$ bit operations. The term is linear if $\mathrm{Adv}$ is taken over distinguishers that have a random oracle of their own, as [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) observe. Against classical queries, lazy sampling makes it linear.

Every oracle input starts with a string $\mathrm{pid}$. It names the scheme and its exact specification, all parameters, the rounded test bounds of Section C, and the setup (by the seed of the public matrices, or by a label used for one setup only). For batch release it also names the members, the threshold and the period for which the key lasts.

Public matrices are uniform. If they are expanded from a seed, they are the values of a domain *matrix* at inputs that are fixed before the game. A reduction sets these values at the start, which needs the oracle to be programmable there too. Anyone who knows the seed can query for the matrices, so a target that is chosen once the seed is public counts as named after setup (Corollaries 1 and 4).

**Exact sampling.** We take one-dimensional discrete Gaussians to be sampled exactly, and oracle outputs to be exactly uniform on their ranges. The theorems have no term for either error, and an implementation must add two.

First, if a party's fresh Gaussians are within statistical distance $\nu$ of exact ones, then $\nu$ is added in each world where the party draws them. A reduction can make its own samplers as exact as it needs, at a cost in time only.

Second, a hash gives bits. Suppose that an oracle value consists of $a$ integers, each reduced from a string with $t$ more bits than its range needs. Then the uniform string is at least $1-a2^{-t}$ times as likely as in an oracle whose values are exactly uniform. So Lemma 6 bounds the cost in each world by $2Q_H\sqrt{a2^{-t}}$, or $Q_Ha2^{-t}$ for classical queries. At $t=128$ and rank 9 the quantum bound is [$Q_H2^{-57.4}$ for a dummy and $Q_H2^{-52.4}$ for the coins of a full node](../../code/delivery/monomial-tree-laconic-encryption/bounds.out), far above the $Q_H2^{-296}$ of the theorems. Rejection sampling from an unbounded stream costs nothing: its values are exactly uniform, and a reduction plants a value by overwriting the accepted draws.

## B. Gaussian tools

The security proofs rest on three tools. Module-LWE stays hard when the adversary gets noisy hints about the secret (Lemma 4). A reduction can plant values of a special form in the oracle (Lemma 7). And it can sample short preimages with a trapdoor (Lemma 8). All are of standard kinds. We prove them with explicit constants, because the ciphertext sizes depend on those constants.

### Sums and tails

A Gaussian that is wide beside a lattice's basis gives every coset nearly the same mass. It can also be sampled one coordinate at a time, as in the work of [Gentry, Peikert and Vaikuntanathan](https://eprint.iacr.org/2007/432).

**Lemma 1 (mass and sampler).** Let a full-rank lattice $\Lambda\subset\mathbb{R}^d$ have basis $V$, and let the Gram–Schmidt lengths of $\Sigma^{-1/2}V$ be at most $1/\eta$. There is $\gamma$, depending only on $(V,\Sigma)$, such that for all $u,c$ we have $`\rho_{\Sigma,c}(\Lambda+u)=\gamma e^{\pm d\varepsilon/2}`$, and an efficient sampler outputs $x\in\Lambda+u$ with probability $`\rho_{\Sigma,c}(x)\gamma^{-1}e^{\pm d\varepsilon/2}`$. The hypothesis holds for $\mathbb{Z}^d$ when $\Sigma\succeq\eta^2I$.

*Proof.* For $s\ge\eta$, Poisson summation gives

```math
\sum_ke^{-(k-c)^2/2s^2}=s\sqrt{2\pi}\,\Big(1+2\sum_{j\ge 1}e^{-2\pi^2s^2j^2}\cos 2\pi jc\Big)=s\sqrt{2\pi}\,e^{\pm\varepsilon/2}.
```

Write $\Sigma^{-1/2}V=OT$, with $O$ orthogonal and $T$ upper triangular with diagonal $t_i\le 1/\eta$. For $x=Vk+u$ the exponent is $-\frac{1}{2}\sum_it_i^2(k_i-c_i)^2$, where $c_i$ depends only on $`k_{i+1},\ldots,k_d`$. The sampler draws $k_d,\ldots,k_1$ in turn, $k_i$ with width $1/t_i$ and center $c_i$. Each normalizer is $`\sqrt{2\pi}\,t_i^{-1}e^{\pm\varepsilon/2}`$, which gives the second claim with $\gamma=\prod_i\sqrt{2\pi}/t_i$. Summing over $x$ gives the first. For $\mathbb{Z}^d$, the columns of $\Sigma^{-1/2}$ have length at most $1/\eta$. ∎

Next, a Gaussian that has passed through a matrix can be topped up to any wide enough covariance, as in [Peikert's](https://eprint.iacr.org/2010/088) convolution theorem.

**Lemma 2 (noise rerandomization).** Let $M\in\mathbb{Z}^{b\times a}$, $s'>\eta$, $\Sigma\succ 0$ and $\Vert\Sigma^{-1/2}M\Vert^2s^{\prime 2}\le 1-\eta^2/s^{\prime 2}$. Put $F=\Sigma-s^{\prime 2}MM^{\top}$. Let $y\in\mathbb{Z}^a$ have width $s'$, and let $`f\sim D_{\mathbb{Z}^b,F,c}`$ be independent of it. Then $My+f$ is $a\varepsilon$-close to $`D_{\mathbb{Z}^b,\Sigma,c}`$. If $\Sigma\succeq s^{\prime 2}I$, then $f$ can come from the sampler of Lemma 1, and the result is $(a+b)\varepsilon$-close. In particular, if $s^{\prime-2}+s^{\prime\prime-2}\le\eta^{-2}$, then a sum of Gaussians of widths $s'$ and $s''$ is $\varepsilon$-close per coordinate to one of width $\sqrt{s^{\prime 2}+s^{\prime\prime 2}}$.

*Proof.* We have $F\succeq(\eta^2/s^{\prime 2})\Sigma\succ 0$, so $F\succeq\eta^2I$ when $\Sigma\succeq s^{\prime 2}I$. Completing the square in $y$ gives $`\rho_{s^{\prime 2}I}(y)\rho_{F,c}(x-My)=\rho_{\Sigma,c}(x)\rho_{\Gamma,c'}(y)`$, where $c'$ depends on $x$ and

```math
\Gamma=(s^{\prime-2}I+M^{\top}F^{-1}M)^{-1}=s^{\prime 2}I-s^{\prime 4}M^{\top}\Sigma^{-1}M.
```

The hypothesis says that $\Gamma\succeq\eta^2I$. Sum over $y$ and use Lemma 1. For the last claim take $M=I$, so that $\Gamma^{-1}=(s^{\prime-2}+s^{\prime\prime-2})I$. ∎

Proxies then give us tail bounds in all three norms.

**Lemma 3 (tails).** (a) $`D_{\Lambda,\Sigma}`$ has proxy $\Sigma$ for every lattice $\Lambda$.

(b) If $\xi$ has proxy $\Sigma$ with $\Vert\Sigma\Vert\le p$ and $\operatorname{tr}\Sigma\le dp$, then $`\Pr[\Vert\xi\Vert_2^2\ge\mathrm{u}(d,x)\,dp]\le e^{-x}`$.

(c) If the coefficients of $w\in R^a$ have proxy $pI$, then $`\Vert w\Vert^2<\mathrm{u}(2a,x+\ln 128)\,a\varphi p`$ and $`\Vert w\Vert_{\sharp}^2<\mathrm{u}(28a,x+\ln\binom{128}{14})\,a\varphi p`$, each except with probability $e^{-x}$.

(d) The uniform distribution on $`\{-j,\ldots,j\}`$ with $2j+1\le\Delta$ has proxy $\Delta^2/12$.

*Proof.* (a) Completing the square, $`\mathbb{E}e^{\langle a,x\rangle}=e^{a^{\top}\Sigma a/2}\rho_{\Sigma,\Sigma a}(\Lambda)/\rho_{\Sigma}(\Lambda)`$. By Poisson summation, the numerator is a sum of positive terms times phases, and the denominator is the same sum without the phases.

(b) Let $\gamma$ be standard normal, and let $p_i$ be the eigenvalues of $\Sigma$. For $`2\theta p<1`$,

```math
\mathbb{E}e^{\theta\Vert\xi\Vert_2^2}=\mathbb{E}\,e^{\sqrt{2\theta}\langle\gamma,\xi\rangle}\le\mathbb{E}\,e^{\theta\gamma^{\top}\Sigma\gamma}=\prod_i(1-2\theta p_i)^{-1/2}.
```

The function $-\ln(1-2\theta y)$ is convex and vanishes at 0, so the product is at most $(1-2\theta p)^{-d/2}$. Markov's inequality with $2\theta p=1-1/u$ gives $(ue^{1-u})^{d/2}$.

(c) By Parseval's identity, the map $`w\mapsto(\operatorname{Re}\sigma_kw,\operatorname{Im}\sigma_kw)_k`$ is $\sqrt{\varphi/2}$ times an orthogonal map. So any $j$ embeddings form a vector of $2aj$ reals with proxy $p\varphi/2$. Apply (b), with a union bound over the 128 single embeddings or over the sets of 14.

(d) Put $l=2j+1$. The moment generating function is even, and for $\theta>0$ it is $\sinh(\theta l/2)/(l\sinh(\theta/2))\le\sinh(\theta l/2)/(\theta l/2)\le e^{\theta^2l^2/24}$, because $(2i+1)!\ge 6^ii!$. ∎

### Hints

A *hint* is a linear function of an LWE secret and its error, plus fresh Gaussian noise. [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623) observe that a Gaussian secret is still Gaussian given such hints, only narrower. So Module-LWE stays hard if enough width is left. [Lapiha and Prest](https://eprint.iacr.org/2025/1958) extend this to cosets, and [Hwang et al.](https://eprint.iacr.org/2026/1585) to hints that are chosen adaptively, as ours are. The gain is that the noise need not flood the hint. For laconic encryption to one registry, [its width](../../code/delivery/monomial-tree-laconic-encryption/bounds.out) is about 7 times the bound on the hint's matrix.

**Lemma 4 (adaptive hints).** Let $x=(s,e)\in R^{n+N'}$ have width $s_x>s_0$ and dimension $a=(n+N')\varphi$. An adversary gets $(A,b)$ and makes up to $c$ adaptive requests $(M_i,\Sigma_i)$, where $M_i$ is an integer matrix of at most $a'$ rows, $\mathrm{hw}(s_x,c)\Vert\Sigma_i^{-1/2}M_i\Vert\le 1$ and $\Sigma_i\succeq\mathrm{hw}(s_x,c)^2I$. It receives $M_ix+f_i$ with fresh $`f_i\sim D_{\Sigma_i}`$. Then it distinguishes $b=sA+e$ from a uniform $b$, independent of $x$, with advantage at most $\mathrm{Adv}+(2c(a+a')+a)\varepsilon$. If $x$ consists of $m$ such secrets under one $A$, of total dimension $a$, the first term is $`m\,\mathrm{Adv}`$.

*Proof.* We prepare a noisy copy of the whole secret for each request, before knowing what will be asked. Let $s'$ be as in the definition of $\mathrm{hw}(s_x,c)$. Draw $y_1,\ldots,y_c$ of width $s'$, and put $h_i=x+y_i$. Answer request $i$ by $`M_ih_i+f'_i`$, with $`f'_i`$ from the sampler for $\Sigma_i-s^{\prime 2}M_iM_i^{\top}$. Since $y_i$ is independent of $x$ and of the view before answer $i$, Lemma 2 bounds each change by $(a+a')\varepsilon$. Make this change for both kinds of $b$.

The view now depends on $x$ only through $(b,h_1,\ldots,h_c)$. Given the $h_i$, each coordinate of $x$ has probability proportional to $\exp(-x^2/2s_x^2-\sum_i(h_i-x)^2/2s^{\prime 2})$. That is a Gaussian of width $s_0$ and center $c_0=s_0^2s^{\prime-2}\sum_ih_i$.

On input $`(A,b^{*})`$, the reduction draws its own $x'$ and $y_i$, and sets $h_i=x'+y_i$. It draws $\delta=(\delta_s,\delta_e)$ of width $s_1$ and center $c_0$, and sets $`b=b^{*}+\delta_sA+\delta_e`$. If $`b^{*}`$ has secret $`x^{*}`$, then $`x^{*}+\delta`$ is $a\varepsilon$-close to the conditional distribution, by Lemma 2. If $`b^{*}`$ is uniform, then $b$ is uniform and independent of the $h_i$. For $m$ secrets, the $m$-fold problem reduces to the single one by a hybrid argument. ∎

### Planting

A reduction will need to know how certain oracle values decompose as $`[I\,\Vert\,A']r`$ with $r$ short. It can simply pick $r$ first. The result is very nearly uniform, so nearly that even superposition queries cannot tell.

**Lemma 5 (short representations).** Let $3\le n\le 64$ and $`\sigma_r=160\,q^{1/7}`$, and let $A'$ be uniform in $R_q^{n\times 6n}$. Let $r\in R^{7n}$ have width $\sigma_r$. Except with probability $2^{-n\varphi}$ over $A'$, every value of $`[I\,\Vert\,A']r`$ has probability at least $(1-2^{-600})q^{-n\varphi}$. Also $`\Vert r\Vert\le B_r:=\sigma_r\sqrt{\mathrm{u}(14n,607\ln 2)\,7n\varphi}`$, except with probability $2^{-600}$.

*Proof.* Let $\Lambda$ be the kernel lattice of $`[I\,\Vert\,A']`$ modulo $q$, of dimension $d=7n\varphi$. We first show that its dual is unlikely to have a short vector. The dual is $q^{-1}$ times $`\Lambda'=\{(s,t):t\equiv sA^{\prime*}\}`$, and $`A^{\prime*}`$ is uniform. Let $\gamma=q^{6/7}/34$, and take a nonzero $(s,t)\in\Lambda'$ with all coefficients below $\gamma$ in size. Then $s\ne 0$. Since $q\ge 7681$, there are at most $(2\gamma+1)^{n\varphi}\le(2.02\gamma)^{n\varphi}$ choices of $s$.

Suppose that there are exactly $j$ residues in which all entries of $s$ vanish. Let $J\supseteq qR$ be the ideal of elements that vanish there, of norm $q^j$. By the inequality of means, a nonzero $y\in J$ has $`q^j\le|\mathrm{N}(y)|\le\Vert y\Vert_2^{\varphi}\le(16\Vert y\Vert_{\infty})^{\varphi}`$. So $q^{j/\varphi}\le 16\gamma$, and points of $J$ are at least $q^{j/\varphi}/16$ apart in the maximum norm. The open cube of side $2\gamma$ holds at most $(32\gamma q^{-j/\varphi}+1)^{\varphi}$ of them. The $6n$ entries of $`sA^{\prime*}`$ are independent and uniform on the $q^{\varphi-j}$ classes of $J/qR$. Each therefore has a short lift with probability at most $(32\gamma/q+q^{j/\varphi-1})^{\varphi}\le(48\gamma/q)^{\varphi}$. The union bound over $s$ is $`(2.02\cdot 48^6/34^7)^{n\varphi}<2^{-n\varphi}`$.

Outside that event, every nonzero dual vector has a coordinate of size at least $\gamma/q$. By Lemma 3(a), the Gaussian of width $1/(2\pi\sigma_r)$ on the dual is nonzero with probability at most $`2d\exp(-2\pi^2\sigma_r^2\gamma^2/q^2)<2^{-610}`$, since $\sigma_r\gamma/q=160/34$. By Poisson summation, every coset of $\Lambda$ then has mass $1\pm 2^{-609}$ times a common constant. The last claim is Lemma 3(a) and (c). ∎

The step to quantum queries is a one-way-to-hiding argument, in the manner of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).

**Lemma 6 (sparse changes of an oracle).** Let $(G,G',S,\mathrm{aux})$ be jointly distributed, with $G=G'$ outside the set $S$, and $\Pr[x\in S\mid G,\mathrm{aux}]\le\lambda$ for every $x$. A quantum algorithm with input $\mathrm{aux}$ and $Q_H$ queries tells $G$ from $G'$ with advantage at most $2Q_H\sqrt{\lambda}$. This applies when each oracle's values are independent, and the distribution of $G'(x)$ is at least $1-\lambda$ times that of $G(x)$ at every point.

*Proof.* Defer measurements. Let $\psi_i$ be the state before query $i$ in the run with $G$, and let $\Pi_S$ project on query inputs in $S$. Swapping the queries one at a time shows that the final states differ by at most $\sum_i2\Vert\Pi_S\psi_i\Vert$, and this bounds the difference of acceptance probabilities. As $\psi_i$ depends only on $(G,\mathrm{aux})$, we have $\mathbb{E}\Vert\Pi_S\psi_i\Vert^2\le\lambda$. Now apply Jensen's inequality. For the last claim, write the distribution of $G'(x)$ as a mixture with weight $1-\lambda$ on that of $G(x)$, and put each $x$ in $S$ independently with probability $\lambda$. ∎

**Lemma 7 (planting).** Let $n$ and the uniform $A'$ be as in Lemma 5. On any set of inputs $x$, replace a uniform oracle value $\omega(x)\in R_q^n$ by $`[I\,\Vert\,A']r(x)+o(x)`$. Here $o(x)$ is a fixed offset, and $r(x)$ is an independent draw of width $\sigma_r$, set to 0 if $\Vert r(x)\Vert>B_r$. Even given $A'$ and $o$, the change is detected with advantage at most $\delta_H=Q_H2^{-297}$.

*Proof.* Take $A'$ good for Lemma 5, and $\lambda=2^{-600}$. Consider four distributions of the value: uniform; with $r$ untruncated; with $r$ conditioned on $\Vert r\Vert\le B_r$; and as stated. The second is at least $1-\lambda$ times the first, and at least $1-\lambda$ times the third. The fourth is also at least $1-\lambda$ times the third. Three uses of Lemma 6 give $6Q_H2^{-300}+2^{-n\varphi}$. ∎

### A trapdoor

The last tool is the gadget trapdoor of [Micciancio and Peikert](https://eprint.iacr.org/2011/501), with two digits in the gadget $G'$ and the lowest digit left to the identity block. Whoever knows the short matrix $Y$ can sample Gaussian solutions of $\hat{A}x=w$. Only the proof of batch release uses it, and no party to either scheme holds a trapdoor.

**Lemma 8 (trapdoor sampler).** Let $m'=2(n+1)$, $\beta'\ge 8$, $b'=\lceil q/\beta^{\prime 2}\rceil\ge\beta'$ and $`G'=(b',b'\beta')\otimes I_{n+1}`$. Put $s_g=1.01\eta\beta'$, $s_l=1.01\eta b'$ and $\nu=1-\eta^2/s_g^2$. Let

```math
\hat{A}=[I\,\Vert\,\hat{A}_1\,\Vert\,G'-[I\,\Vert\,\hat{A}_1]Y],
```

with $`\hat{A}_1\in R_q^{(n+1)\times n}`$, $Y\in R^{(2n+1)\times m'}$ and $\Vert Y\Vert\le B_Y$. Let $\Sigma$ have width $\tau'$ on the first $2n+1$ entries and $\tau_2$ on the last $m'$, with $\nu\tau_2^2>s_g^2$ and

```math
\tau^{\prime 2}\ge\tau_b^2:=\nu^{-1}\Big(s_l^2+B_Y^2s_g^2\frac{\nu\tau_2^2}{\nu\tau_2^2-s_g^2}\Big).
```

Let $d_1=(2n+1+m')\varphi$. There is $\gamma$, independent of $w$ and $c$, such that an efficient sampler that knows $Y$ outputs each $x$ with $\hat{A}x=w$ with probability $`\rho_{\Sigma,c}(x)\gamma^{-1}e^{\pm 1.5d_1\varepsilon}`$. Hence every coset has mass $\gamma e^{\pm 1.5d_1\varepsilon}$, and $\mathbb{E}e^{\langle a,x-c\rangle}\le e^{3d_1\varepsilon}e^{a^{\top}\Sigma a/2}$.

*Proof.* First we sample for the gadget alone. The kernel lattice of $`[I\,\Vert\,G']`$ is a direct sum of copies of $`\{y\in\mathbb{Z}^3:y_0+b'y_1+b'\beta'y_2\equiv 0\}`$, which has index $q$. The vectors $(b',-1,0)$, $(0,\beta',-1)$ and $(q,0,0)$ lie in it and have determinant $q$, so they are a basis. Let $\Sigma_g$ have widths $(s_l,s_g,s_g)$. After scaling, the first two squared lengths are $b^{\prime 2}/s_l^2+1/s_g^2$ and $(\beta^{\prime 2}+1)/s_g^2$, both at most $\eta^{-2}$. The vector $(s_l,s_gb',s_gb'\beta')$ is normal to both, so the third Gram–Schmidt length is at most $q/(s_gb'\beta')\le\beta'/s_g$. So Lemma 1 applies, in total dimension $d_2\le d_1$.

Next we map gadget solutions to solutions for $\hat{A}$. Let $E$ embed $R^{n+1}$ as the first entries of $R^{2n+1}$, and let $`T(y_0,y')=(Ey_0+Yy',\,y')`$. Then $`\hat{A}T=[I\,\Vert\,G']`$. The matrix $\nu\Sigma-T\Sigma_gT^{\top}$ has lower block $(\nu\tau_2^2-s_g^2)I\succ 0$, and Schur complement

```math
\nu\tau^{\prime 2}I-s_l^2EE^{\top}-s_g^2YY^{\top}\nu\tau_2^2/(\nu\tau_2^2-s_g^2)\succeq 0.
```

So $\Vert\Sigma^{-1/2}T\Sigma_g^{1/2}\Vert^2\le\nu$. All widths are at least $s_g$, so $\Sigma_p=\Sigma-T\Sigma_gT^{\top}$ and $\Gamma=\Sigma_g-\Sigma_gT^{\top}\Sigma^{-1}T\Sigma_g$ are both $\succeq(1-\nu)s_g^2I=\eta^2I$.

The sampler draws a perturbation $\pi$ for $(\mathbb{Z}^{d_1},\Sigma_p,c)$, and then $y$ for $\Sigma_g$ on the coset $`[I\,\Vert\,G']y=w-\hat{A}\pi`$, both by Lemma 1. It outputs $\pi+Ty$. For a solution $x$ and any integer vector $y$, the pair $(x-Ty,y)$ is a possible draw. So the probability of $x$ is a constant times $`e^{\pm(d_1+d_2)\varepsilon/2}\sum_y\rho_{\Sigma_p,c}(x-Ty)\rho_{\Sigma_g}(y)`$, and the sum is $`\rho_{\Sigma,c}(x)\rho_{\Gamma,c'}(\mathbb{Z}^{d_2})`$ as in Lemma 2. Summing over $x$ gives the mass. The last claim follows as in Lemma 3(a), from the mass at center $c+\Sigma a$. ∎

## C. The monomial tree

A real node adds three things to our example with three keys.

First, a node that is not full interpolates one more value, a hashed *dummy* at the point 0. Without it, a node with a single key would have a constant polynomial, and that key would open ciphertexts to all 511 empty points. With it, the value at any one empty point is uniform, and a reduction can plant what it likes there.

Second, digits are rounded at random, with randomness hashed from the children. They then have mean zero whatever the children are, so a witness grows only as the square root of the degree.

Third, the node tests that its witnesses and remainders are short at all 512 points, and tries a new salt if they are not. So the bounds hold for every registry that has a digest, however it was chosen.

### The construction

**Parameters.** The tree has rank $n$, depth $L$ and index set $`U=\{0,\ldots,511\}^L`$. The points are $\mu_a=X^a$. Each level $j$ has a uniform public matrix $B_j\in R_q^{n\times n}$, an integer $\beta_j$ that bounds the high digits, a base $b_j=\lceil q/\beta_j\rceil$, and a *cap* $D_j\le 511$ on the degree. The squared lengths of a witness and of a remainder are measured against

```math
p_{v,j}=n\varphi D_j(\beta_j^2+1)/4,\qquad p_{\lambda,j}=n\varphi D_jb_j^2/4.
```

In the spectral norm and the $\sharp$-norm, the tests allow a slack of

```math
u_{\circ}=\mathrm{u}(2n,19\ln 2),\qquad u_{\sharp}=\mathrm{u}\Big(28n,12\ln 2+\ln\binom{128}{14}\Big).
```

At rank 9 these factors are 3.80 and 2.18.

**Random rounding.** For an integer $w$ and a modulus $b$, let $`\mathrm{Rd}_b(w)`$ be the pair $(h,l)$ with $w=bh+l$, where $h=\lfloor w/b\rfloor+1$ with probability $(w\bmod b)/b$, and $h=\lfloor w/b\rfloor$ otherwise. Then $l$ has mean 0 and lies in an interval of length $b$.

To split a vector into digits we round twice, first to center it and then to cut it. That is, $`\mathrm{Split}_b`$ takes each coefficient $w\in[0,q)$, lets $\tilde{w}$ be the second component of $`\mathrm{Rd}_q(w)`$, and outputs $`\mathrm{Rd}_b(\tilde{w})`$. Each coefficient has its own randomness, and $bh+l\equiv w\pmod q$.

**A node.** The input at level $j$ is a context $\mathrm{ctx}$, a prefix $\pi$ of length $j-1$, and a list of children $`C=((a_i,y_i))_{i=1..d}`$. The $`a_i\in\{0,\ldots,511\}`$ are distinct and in order, and the values $y_i$ lie in $R_q^n$. We require $\min(d,511)\le D_j$.

1. Interpolate. If $d\le 511$, let $y_0=H(\text{dummy},\mathrm{ctx},\pi,C)$ and $D=d$, and let $`f=\sum_{i\le D}f_ix^i`$ satisfy $f(0)=y_0$ and $`f(\mu_{a_i})=y_i`$. If $d=512$, let $D=511$ and drop the point 0.
2. Run Horner's rule, for $\mathrm{salt}=1,\ldots,512$, with randomness $H(\text{coin},\mathrm{ctx},\pi,C,\mathrm{salt})$. Put $w_D=f_D$, and for $i=D,\ldots,1$ put $`(h_i,l_i)=\mathrm{Split}_{b_j}(w_i)`$ and $`w_{i-1}=f_{i-1}+B_jh_i`$. Over $R$, the witness at $\mu$ is $v(\mu)=\sum_i\mu^{i-1}h_i$, and the remainder is $\lambda(\mu)=\sum_i\mu^il_i$.
3. Take the first salt that passes four *node tests* at all 512 monomials $\mu$: $`\Vert v\Vert^2\le u_{\circ}p_{v,j}`$, $`\Vert v\Vert_{\sharp}^2\le u_{\sharp}p_{v,j}`$, $`\Vert\lambda\Vert^2\le u_{\circ}p_{\lambda,j}`$ and $`\Vert\lambda\Vert_{\sharp}^2\le u_{\sharp}p_{\lambda,j}`$. The node's value is that salt's $w_0$. If no salt passes, output $\bot$.

**The tree.** Let $\mathrm{val}:U\to R_q^n$ be a partial map. The nodes are the root and all proper prefixes of indices in its domain. The children of a node are its extensions that are nodes or, at level $L$, indices in the domain. The digest $\mathrm{Tree}(\mathrm{ctx},\mathrm{val})$ is the value $y$ of the root, or $\bot$ if any node outputs $\bot$. A change at one index recomputes only the $L$ nodes on its path.

For $u\in U$, let $v_j$ and $\lambda_j$ be $`v(\mu_{u_j})`$ and $`\lambda(\mu_{u_j})`$ at the node $`(u_1,\ldots,u_{j-1})`$, and zero if there is no such node. We write $y^{\circ}$ for the value at the end of this path. If $\mathrm{val}(u)$ is defined, then $y^{\circ}=\mathrm{val}(u)$. Otherwise the path leaves the tree at its deepest node, the *exit node*, at a level $j$ where $u_j$ is not a child. Then $`y^{\circ}=f(\mu_{u_j})`$, for that node's $f$.

### Its two properties

The equation from our example now holds exactly, with one term per level. At an empty index, the dummy controls the value at the end of the path.

**Lemma 9 (path identity).** Differences of distinct elements of $`\{0,\mu_0,\ldots,\mu_{511}\}`$ are units of $R_q$, so $f$ exists and is unique. If $y\ne\bot$, then for every $u\in U$, with $\lambda=\sum_j\lambda_j$,

```math
y=y^{\circ}+\sum_j(B_j-b_j\mu_{u_j}I)v_j-\lambda.
```

At an exit node, $y^{\circ}=\ell_0y_0+\sum_i\ell_iy_i$, where the $\ell_i$ depend only on the points and $u_j$, and $\ell_0$ is a unit.

*Proof.* Every root of $X^{\varphi}+1$ modulo $q$ has order 512, so $X^a-X^{a'}$ and $X^a$ are nonzero in every residue. Within one node, $Bh_i=(B-b\mu I)h_i+\mu(w_i-l_i)$. Hence

```math
\mu^{i-1}w_{i-1}=\mu^{i-1}f_{i-1}+(B-b\mu I)\mu^{i-1}h_i+\mu^iw_i-\mu^il_i.
```

The sum over $i$ telescopes to $w_0=f(\mu)+(B-b\mu I)v(\mu)-\lambda(\mu)$. If $u_j$ is a child, then $`f(\mu_{u_j})`$ is its value, and we induct along the path. An exit node has $d\le 511$, so it has a dummy, and the Lagrange weight of the point 0 is $`\ell_0=\prod_i(\mu_{a_i}-\mu_{u_j})/\mu_{a_i}`$. ∎

The tests would be of little use if an adversary could make them fail, and so leave a registry without a digest.

**Lemma 10 (tests pass).** For every node input, $B_j$ and $y_0$, each salt passes with probability at least $1/2$. An algorithm with $Q_H$ queries, counting those that evaluate its answer, finds a node input with output $\bot$ with probability at most $Q_H2^{-255}$.

*Proof.* Take the random choices in the order in which they are used, so that each $w_i$ is fixed by earlier ones. Given the past, $\tilde{w}$ has mean 0 and range $q$, and then $l$ has mean 0 and range $b$. By Hoeffding's lemma, $l$ has conditional proxy $b^2/4$, and $h=(\tilde{w}-l)/b$ has conditional proxy $(q^2/b^2+1)/4\le(\beta^2+1)/4$. Multiplication by a monomial is a signed permutation of coefficients. So, peeling off conditional expectations from the last choice to the first, $v(\mu)$ has proxy $D_j(\beta_j^2+1)/4$ and $\lambda(\mu)$ has proxy $D_jb_j^2/4$. By Lemma 3(c) with $e^{-x}=2^{-12}$, the $4\cdot 512$ tests fail with total probability at most $1/2$.

Call an input's table of 512 random strings *bad* if no salt passes. Given the other oracle domains, this has probability at most $2^{-512}$. Let $G$ be the oracle with every table conditioned on being good. If we flag each input independently with its probability of being bad, and give flagged inputs a bad table, we get the real oracle. So Lemma 6 gives $2Q_H2^{-256}$. ∎

### Making the tests exact

Two parties who disagree on a test compute different digests, so the tests use only integers. Replace $\operatorname{Re}\zeta^i$ and $\operatorname{Im}\zeta^i$ by the nearest multiples of $2^{-64}$. Each computed $\sigma_k(w)$ is then off by at most $`2^{-65}\sqrt{2\varphi}\,\Vert w\Vert_2`$, so both norms are computed within a factor $1\pm 2^{-60}$. A test against a bound $\mathcal{B}$ accepts if the computed norm is at most $(1+2^{-60})\mathcal{B}$. So it accepts whenever the true norm is at most $\mathcal{B}$, and only if the true norm is below $(1+2^{-58})\mathcal{B}$. Any certified estimate that places the true norm outside this gap decides the test, and saves the integer computation.

The test compares scaled squared integers. For this, each $\mathcal{B}^2$ is first rounded up to a multiple of $2^{-32}$ and listed in $\mathrm{pid}$. As $\mathcal{B}>1$, that moves $\mathcal{B}$ by a factor below $1+2^{-32}$. Every bound that we derive from a test includes this factor and $1+2^{-58}$. We omit both from the formulas, and the sets of Section H allow a relative error of $10^{-9}$ for them.

## D. Encoding, rounding and the failure bound

Two economies shorten the ciphertexts. An error-correcting code lets the decryption noise come closer to $q/4$, and rounding drops the low bits that this noise would drown anyway. Both complicate the failure bound, because the noise coefficients are not independent and an adversary chooses the registry.

**Messages.** A message $`\mathsf{m}\in\{0,1\}^{191}`$ is encoded by the binary BCH code of length 255 that corrects 8 errors. The ring element $\tilde{\mathsf{m}}\in R_q$ has $(q-1)/2$ times the code bits as its coefficients 0 to 254. Decoding reads 0 where the centered coefficient is below $q/4$ in size, and 1 elsewhere. So a bit is wrong only if the noise there has size at least $q/4-1$.

**Dithered rounding.** We round a coefficient by sending only the cell in which it falls. A public random shift, the *dither*, makes the rounding error random even if the coefficient is not.

For an odd step $\Delta$, let $`N_{\Delta}`$ be the least odd integer that is at least $q/\Delta$. The excess $`N_{\Delta}\Delta-q`$ is even and at most $2\Delta-2$. Cut $[0,q)$ into $`N_{\Delta}`$ cells of length $\Delta$, with the last two shortened by even amounts. All lengths are then odd, so every cell has a midpoint. A ciphertext holds a fresh 256-bit seed, and $H(\text{dither},\text{seed})$ gives a uniform $`\delta\in\mathbb{Z}_q`$ for each coefficient $c$. The sender sends the cell of $c+\delta$, and the receiver uses $\bar{c}=\text{midpoint}-\delta$. A ring element takes $`\lceil 32\log_2N_{\Delta}\rceil`$ bytes.

The error $\bar{c}-c$ has size below $\Delta/2$. If $c$ and $\delta$ are independent and one of them is uniform, then $c+\delta$ is uniform and independent of the other. Either way, the error given the cell is uniform and centered, with proxy $\Delta^2/12$ by Lemma 3(d). A *uniform ciphertext* is the rounding of uniform ring elements.

Once the oracle is fixed, there are only $2^{256}$ dithers, and an adversary might choose inputs that suit many of them badly. The next lemma says that it can do little more than double the failure probability. Think of $F$ as that probability, and of $\omega$ as the adversary's choice.

**Lemma 11 (seeds).** Let $F(\delta;\omega)\in[0,1]$, with $\omega$ a string of at most $2^{40}$ bits, and let $\bar{F}(\omega)$ be its mean over uniform $\delta$. Except with probability $2^{-2^{55}}$ over the dither domain, for all $\omega$, the average of $F(H(\text{seed});\omega)$ over seeds is at most $2\bar{F}(\omega)+2^{-200}$.

*Proof.* As $2^F\le 1+F$, the sum $\Sigma$ over the $n_0=2^{256}$ seeds has $\mathbb{E}2^{\Sigma}\le e^{n_0\bar{F}}$. So $\Pr[\Sigma\ge 2n_0\bar{F}+2^{56}]\le 2^{-2^{56}}$. Take a union bound over the fewer than $2^{2^{41}}$ strings $\omega$. ∎

**Nine errors at once.** Decoding fails only if nine noise coefficients are large together. We cannot multiply nine probabilities, but we can add the nine coefficients, with the signs that make them all positive. Their sum is one linear form in the noise, and it must exceed nine times the threshold. A linear form is just what a proxy controls.

A *pattern* $\chi\in R$ records such a choice: it has nine coefficients $\pm 1$ among positions 0 to 254, and zeros elsewhere. Part (a) below bounds a pattern's effect on a fixed vector, such as a witness. Part (b) handles products of two random vectors.

**Lemma 12 (patterns).** There are $`\binom{255}{9}2^9<2^{62.4}`$ patterns $\chi$.

(a) For a row $x$ and a column $w$, we have $`\langle\chi,xw\rangle=\langle\chi w^{*},x\rangle=\langle\chi x^{*},w\rangle`$, and $`\Vert\chi w^{*}\Vert_2\le 3\Vert w\Vert_{\sharp}`$.

(b) If $x\in R^a$ has proxy $\sigma^2I$, $w$ is fixed with $`\Vert w\Vert_{\sharp}\le C`$, and $`y=81\theta^2\tau^2\sigma^2<1`$, then

```math
\ln\mathbb{E}\exp\Big(\theta\langle\chi,xw\rangle+\frac{1}{2}\theta^2\tau^2\Vert\chi x^{*}\Vert_2^2\Big)\le\Psi_{\theta}(a,\tau,\sigma,C):=-\frac{a\varphi}{18}\ln(1-y)+\frac{9\theta^2\sigma^2C^2}{2(1-y)}.
```

*Proof.* Let $\omega_k=|\sigma_k(\chi)|^2$. These values are at most 81, and their mean is 9.

(a) We have $`\Vert\chi w^{*}\Vert_2^2=9\sum_k\frac{\omega_k}{9\cdot 128}\Vert\sigma_k(w)\Vert_2^2`$. The weights sum to 1, and each is at most $`9/128<1/14`$. So the weighted sum is at most the mean of the 14 largest values.

(b) The quadratic term is $\frac{1}{2}x^{\top}\Lambda x$, where $\Lambda$ has the eigenvalues $\theta^2\tau^2\omega_k$, each $2a$ times. Let $`\alpha=\theta\chi w^{*}`$, and let $\gamma$ be standard normal. The expectation is $\mathbb{E}e^{\langle\alpha+\Lambda^{1/2}\gamma,x\rangle}\le\mathbb{E}e^{\sigma^2\Vert\alpha+\Lambda^{1/2}\gamma\Vert_2^2/2}$. In the eigenbasis, this equals

```math
\prod_i(1-\sigma^2\Lambda_i)^{-1/2}\exp\frac{\sigma^2\alpha_i^2}{2(1-\sigma^2\Lambda_i)}.
```

By convexity, $-\ln(1-y\omega/81)\le-(\omega/81)\ln(1-y)$, and $a\sum_k\omega_k/81=a\varphi/18$. Part (a) bounds $\Vert\alpha\Vert_2$. ∎

## E. Laconic and registration-based encryption

### The scheme

One ciphertext can serve the same index in $\mathsf{B}\ge 1$ registries, because the index blocks do not depend on the digest. Plain laconic encryption is the case $\mathsf{B}=1$. All caps are $D_j=511$, so every partial map is allowed.

- *Setup.* Draw uniform $A_0,B_1,\ldots,B_L\in R_q^{n\times n}$.
- *Keys.* Draw $r_0,r_1\in R^n$ of width $`s_{*}`$. The public key is $\mathrm{pk}=r_0+A_0r_1$, and the secret key is $r_1$.
- *Registries.* Registry $i\le\mathsf{B}$ is a partial map $`\mathrm{Reg}_i:U\to R_q^n`$. Its digest is $`y_i=\mathrm{Tree}(i,\mathrm{Reg}_i)`$, and its witness for $u$ is $(v_1,\ldots,v_L)$. Both are public and deterministic.
- *Encryption* of $`(\mathsf{m}_i)_{i\le\mathsf{B}}`$ to $u$. Refuse if some $y_i=\bot$. Otherwise draw fresh rows $s,e_0,\ldots,e_L\in R^n$ of width $s_s$, and fresh $e_i^D\in R$ of width $s_D$. Put $c_0=sA_0+e_0$, $`c_j=s(B_j-b_j\mu_{u_j}I)+e_j`$ and $`c_i^D=sy_i+e_i^D+\tilde{\mathsf{m}}_i`$. Round these with steps $\Delta_0$, $\Delta_j$ and $\Delta_D$.
- *Decryption* of component $i$. Decode $`\bar{c}_i^D-\bar{c}_0r_1-\sum_j\bar{c}_jv_j`$.

By the path identity, the two subtracted terms add up to nearly $sy_i$. Most of a ciphertext is its index blocks $c_j$. Of our 32.6 kB, the three of them take 9.7 kB each.

### Security and correctness

In the *security game*, the adversary names $`u^{*}`$ before setup and before any query. It gets the public matrices and $K$ honest keys, and outputs registries and messages. Each $`\mathrm{Reg}_i(u^{*})`$ must be undefined or an honest key, and no honest key may sit at $`u^{*}`$ in two registries. All other entries are arbitrary. The adversary then gets the real ciphertext (the *real world*) or a uniform one (the *uniform world*). If encryption refuses, it gets $\bot$ in both. Its advantage is the difference of its acceptance probabilities.

In the *correctness game*, an adversary with unbounded time and $Q_H$ oracle queries sees the matrices and an honest $\mathrm{pk}$. It outputs $u$, registries, messages and an $i$ with $`\mathrm{Reg}_i(u)=\mathrm{pk}`$. It wins if encryption refuses or component $i$ decrypts wrongly.

The theorem asks that the noise on the message be wide enough to cover a hint as long as a witness and its remainder.

**Theorem 1 (laconic encryption).** Let $3\le n\le 64$, $s_s>s_0$, $N'=(L+7)n+\mathsf{B}+K$, $d_s=(n+N')\varphi$ and

```math
B_v=\Big(u_{\circ}\sum_jp_{v,j}+u_{\circ}\big(\sum_jp_{\lambda,j}^{1/2}\big)^2\Big)^{1/2}+B_r+1.
```

Suppose that $s_D\ge\mathrm{hw}(s_s,\mathsf{B})B_v$.

(a) The advantage in the security game is at most $(2K+1)\mathrm{Adv}+2\delta_H+(2\mathsf{B}+3)d_s\varepsilon$, for Module-LWE with $N'$ samples.

(b) If the inputs of encryption and decryption fit in $2^{40}$ bits, the correctness game is won with probability at most $2\delta_1+2^{-199}+Q_H2^{-255}$. Here

```math
\delta_1=\binom{255}{9}2^9\exp\Big(-9\theta\Theta+\frac{9}{2}\theta^2V+\Psi_{\theta}(n,\varsigma_0,s_{*},0)\Big)
```

for any $\theta>0$ with $`9\theta\varsigma_0s_{*}<1`$, where $\Theta=q/4-1-\Delta_D/2$, $\varsigma_0^2=s_s^2+\Delta_0^2/12$ and

```math
V=s_D^2+s_s^2\Big(2^{12}+\sum_j(u_{\sharp}p_{\lambda,j})^{1/2}\Big)^2+\sum_j(s_s^2+\Delta_j^2/12)u_{\sharp}p_{v,j}.
```

Since the reduction knows $`u^{*}`$ in advance, it can shift the public matrices so that the index blocks are plain LWE samples. The path identity then writes each $c_i^D$ in terms of LWE samples and a hint. One of those samples never appears in the ciphertext, and it masks the message. It is the sample for the honest key or, at an empty index, for a column that the reduction plants through the dummy.

*Proof of (a).* Rounding is applied last in both worlds, so we ignore it.

*Step 1: uniform keys.* The game never uses the secret keys. So replace the $K$ public keys by uniform vectors, in both worlds. This costs $`2K\,\mathrm{Adv}`$.

*Step 2: shifting and planting.* Draw uniform $`B_j^{*}`$ and set $`B_j=B_j^{*}+b_j\mu_{u_j^{*}}I`$, which leaves the distribution unchanged. Draw a uniform $A'\in R_q^{n\times 6n}$ and uniform columns $`a_1,\ldots,a_{\mathsf{B}}`$. Call a dummy input $(i,\pi,C)$ *critical* if it is a well-formed node input with $i\le\mathsf{B}$ and describes an exit node for $`u^{*}`$, that is, if $`\pi=(u_1^{*},\ldots,u_{j-1}^{*})`$ and $`u_j^{*}`$ is not a point of $C$. On such an input, define $H=\ell_0^{-1}(\omega-\sum_k\ell_ky_k)$, with the weights of Lemma 9 and the $y_k$ read from $C$. This makes $y^{\circ}=\omega$, and it is uniform if $\omega$ is. Now plant $`\omega=[I\,\Vert\,A']r+a_i`$ by Lemma 7, in both worlds, at a cost of $2\delta_H$. The planted oracle is a fixed function of the query, so nothing is reprogrammed during the game.

*Step 3: hints.* Apply Lemma 4 to

```math
A=[A_0\,\Vert\,B_1^{*}\,\Vert\cdots\Vert\,B_L^{*}\,\Vert\,A'\,\Vert\,a_1,\ldots,a_{\mathsf{B}}\,\Vert\,\mathrm{pk}_1,\ldots,\mathrm{pk}_K],
```

with samples $b=(c_0,c_j,c',c_i^a,c_k^{\mathrm{pk}})$ and errors named alike. If $`\mathrm{Reg}_i(u^{*})=\mathrm{pk}_k`$, then Lemma 9 gives

```math
c_i^D=c_k^{\mathrm{pk}}+\sum_jc_jv_j+\tilde{\mathsf{m}}_i+\Big[-s\lambda-\sum_je_jv_j-e_k^{\mathrm{pk}}+e_i^D\Big].
```

If $`\mathrm{Reg}_i(u^{*})`$ is undefined, write the exit node's planted vector as $r=(r',r'')$. Then

```math
c_i^D=c_i^a+c'r''+\sum_jc_jv_j+\tilde{\mathsf{m}}_i+\Big[s(r'-\lambda)-\sum_je_jv_j-e'r''-e_i^a+e_i^D\Big].
```

Each bracket is a hint with noise $e_i^D$. By the node tests and the triangle inequality, its column has norm at most $B_v$, for every registry. With $c=\mathsf{B}$ and $a'=\varphi$, Lemma 4 makes $b$ uniform at a cost of $\mathrm{Adv}+(2\mathsf{B}+3)d_s\varepsilon$. Now $c_0$ and the $c_j$ are uniform, and each $c_i^D$ holds a uniform term of its own that appears nowhere else. So the ciphertext is uniform. ∎

*Proof of (b).* Lemma 10 bounds the probability of refusal. Write $\xi$ for rounding errors. By Lemma 9, the decoded element is $`\tilde{\mathsf{m}}_i+\xi_D+\mathcal{N}`$, with

```math
\mathcal{N}=e_i^D+s(r_0-\lambda)-(e_0+\xi_0)r_1-\sum_j(e_j+\xi_j)v_j.
```

A failure needs nine coefficients of $\mathcal{N}$ of size at least $\Theta$, so $\langle\chi,\mathcal{N}\rangle\ge 9\Theta$ for some pattern $\chi$. Let $\omega$ be all inputs of encryption and decryption modulo $q$, and let $F(\delta;\omega)$ be the failure probability over the sender's Gaussians. The seed is fresh, so Lemma 11 lets us take $\delta$ uniform. Then $e_i^D$, $s$, the $e_j$ and the $\xi_j$ are independent, with proxies from Lemma 3. If $\Vert r_0\Vert\le 2^{12}$, then Lemma 12(a), the node tests and Markov's inequality give

```math
\bar{F}\le\sum_{\chi}\exp\Big(-9\theta\Theta+\frac{9}{2}\theta^2V+\frac{1}{2}\theta^2\varsigma_0^2\Vert\chi r_1^{*}\Vert_2^2\Big),
```

whatever the registry. Average over $r_1$ by Lemma 12(b). By Lemma 3(c), $\Vert r_0\Vert>2^{12}$ has probability below $2^{-1000}$. This term, the $2^{-200}$ of Lemma 11 and its exception add up to less than $2^{-199}$. ∎

**Many keys.** The number of samples in Theorem 1 grows with the number of honest keys, but it need not. Suppose that at most one registry may hold an honest key at $`u^{*}`$, as is automatic for $\mathsf{B}=1$. Then $K$ may be replaced by 1 in $N'$, at an extra cost of $K2^{-597}$. After Step 1, plant the keys too: set $`\mathrm{pk}_k=[I\,\Vert\,A']r_k+a_0`$, with one more uniform column $a_0$ and with $r_k$ as in Lemma 7. By Lemma 5, this moves each key's distribution by at most $2^{-599}$ in each world. The formula for an undefined $`\mathrm{Reg}_i(u^{*})`$ then applies, with $a_0$ and $r_k$.

**Many ciphertexts and opened keys.** The game has one challenge, opens no secret key, and shows no outcome of a decryption. Let there be $n_c$ challenges instead, with all their indices named at the start and each with registries that obey the rule. Do Step 1 once, and then make the ciphertexts uniform one at a time, producing the others from public data. The bound becomes $`2K\,\mathrm{Adv}+n_c(\mathrm{Adv}+2\delta_H+(2\mathsf{B}+3)d_s\varepsilon)`$.

Step 1 discards all secret keys, so it cannot answer a request to open one. Let the adversary open honest keys before and after its one challenge, but never a key that sits at $`u^{*}`$, and let at most one registry hold a key there. For each of the $K+1$ cases (key $k$ sits at $`u^{*}`$, or none does), a reduction to the game with one honest key draws the other keys itself and counts acceptance only in its case. So the advantage is at most $K+1$ times the bound of Theorem 1(a) for one key. We prove nothing if outcomes of decryption are visible.

**Seeded keys.** The theorem assumes fresh keys, each used under one setup. A secret must never serve two setups, because under $`A_0\ne A'_0`$ the difference $`\mathrm{pk}-\mathrm{pk}'=(A_0-A'_0)r_1`$ has no noise. A wallet that derives its keys therefore draws $(r_0,r_1)$ by a fixed integer sampler from $H(\text{keygen},\text{seed},\text{key number})$, whose input starts with $\mathrm{pid}$. Suppose that $K$ uniform 256-bit seeds are used only inside oracle inputs. Apply Lemma 6, with $S$ the inputs that hold a seed and $\lambda=K2^{-256}$. It makes the keys fresh at a cost of $2Q_H\sqrt{K}2^{-128}$, or $Q_HK2^{-256}$ for classical queries. This term is added to Theorem 1(a), and to Corollary 1 below, once for each world.

### An adaptive index

A real attacker may pick its target after seeing the setup. The reduction can then guess the target. If indices are hashes of identities, it need only guess which query names the target.

**Corollary 1 (adaptive index).** Under the hypotheses of Theorem 1, let the adversary name $`u^{*}`$ only with the registries. Then its advantage is at most

```math
2K\,\mathrm{Adv}+|U|(\mathrm{Adv}+2\delta_H)+(1+|U|\delta_H)(2\mathsf{B}+3)d_s\varepsilon.
```

If indices are hashes $H(\text{id},\cdot)$ of identities and queries are classical, the same bound holds with $Q_H$ in place of $|U|$, plus $Q_H^2/|U|$. Here registries assign keys to identities, and the rule of the game need hold only for the identity that the adversary names.

*Proof.* Do Step 1. Guess $u$ uniformly, let $\mathcal{E}$ be the event that $u$ is named, and count acceptance only on $\mathcal{E}$. This divides the advantage by $|U|$. Steps 2 and 3 apply with $u$. The Gaussian changes in Lemma 4 touch only $b$ and the hints, which are produced after $\mathcal{E}$ is decided. So they cost their distance times $\Pr[\mathcal{E}]\le 1/|U|+\delta_H$.

For identities, first exclude collisions among those queried, which have probability at most $Q_H^2/2|U|$ in each world. The challenger hashes every identity in the registries, so without a collision the rule holds at the target's index. Then guess which new query is the target, and answer it by a uniform $u$ drawn at the start. ∎

The first bound suits shallow trees. At $L=3$ it loses a factor of $2^{27}$ and holds for quantum queries. But the game assumes that no malicious key sits at the target index, and our shallow tree cannot ensure that for hashed identities. About $2^{27}$ hashes find a second identity with a given user's index, and an attacker who registers it first reads everything sent to that user.

So hashed identities need a deep tree. The second bound is meant for that case, and loses a factor of $Q_H$ instead. At $|U|=2^{27}$ its collision term makes it vacuous from $Q_H=2^{13.5}$ on. At $L=29$, where $|U|=2^{261}$, that term is $2^{-5}$ after $2^{128}$ queries. The term $`Q_H\,\mathrm{Adv}`$ gives out sooner. If we model $\mathrm{Adv}$ as running time divided by $2^{182}$, the classical core-SVP cost $2^{0.292\cdot 624}$, it reaches 1 near $Q_H=2^{91}$.

At $L=29$ the first bound says nothing unless $`\mathrm{Adv}<2^{-261}`$, whether queries are classical or quantum. So on deep trees we prove security only for a selective index in two cases: against quantum attackers, and against any attacker if an identity serves as its own index, unhashed. Adaptivity does not come free in general: [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/336) show that encodings of a similar shape reveal their secret if the input is chosen after setup and, unlike our indices, is long enough to spell out a whole matrix. Section J asks whether changing the secret along the path can reduce our loss.

### Registration-based encryption

Each new key changes every witness in its registry. The remedy of Garg, Hajiabadi, Mahmoody and Rahimi keeps the users in $\mathsf{B}$ registries of doubling size, which merge like the digits of a binary counter. Döttling et al. turn laconic encryption into registration-based encryption in this way, and Klooß et al. let one ciphertext serve all the registries. For our scheme the arrangement is as follows. A public *curator*, which holds no secret, counts the registrations so far in $`t<2^{\mathsf{B}}`$. Number the bits of $t$ from 1. Registry $i$ holds $2^{i-1}$ keys if bit $i$ is set, and is the empty map otherwise.

- *Registration* of $(u,\mathrm{pk})$. Refuse if some registry holds $u$, or if $t=2^{\mathsf{B}}-1$. Otherwise let $i$ be the lowest empty registry. Move the entries of all lower registries and the new entry into it, add 1 to $t$, and publish $t$ and the digests $`y_1,\ldots,y_{\mathsf{B}}`$. The curator keeps the nodes of every registry that it has built.
- *Encryption* of $\mathsf{m}$ to $u$. Read $t$ and all $\mathsf{B}$ digests from one state of the curator, so that at most one registry behind the ciphertext holds a key at $u$. Send $t$ and the ciphertext of $(\mathsf{m},\ldots,\mathsf{m})$ to $u$ under those digests.
- *Update.* The curator returns the number $t_0$ of the registration of $u$, and the witness for $u$ in each registry that has held it.
- *Decryption.* For $t\ge t_0$, let $i$ be the highest bit in which $t$ and $t_0-1$ differ. Ask for an update if the witness for registry $i$ is missing, and then decrypt component $i$.

Registration is static: a key is never replaced or deleted. The games are those of Garg et al. (Definitions 3.3 and 3.7), in which the curator follows these rules. So a sender must read authentic digests, a recipient must test a fetched witness (Proposition 3), and nobody but its owner may register an index. The adversary registers any keys at other indices, and may once have the challenger register a fresh honest key at the target $`u^{*}`$. In the security game it then gets $t$ and a real or uniform ciphertext to $`u^{*}`$, which may also be unregistered. Their game shows the setup before the target is named, so the bounds below for a target named later are the ones that apply to it, and twice such a bound covers their two messages. In the correctness game it has messages encrypted to the registered target at any times, and has them decrypted later in any order.

**Corollary 2 (registration-based encryption).** Assume the hypotheses of Theorem 1, with $K=1$.

(a) If $`u^{*}`$ is named before setup and before any query, the advantage in the security game is at most the bound of Theorem 1(a). If it is named later, the first bound of Corollary 1 holds. If users register identities that are hashed to indices, and queries are classical, the second bound holds. If the target's identity is hashed and is named before setup and before any query, the bound is that of Theorem 1(a) plus $2Q_H|U|^{-1/2}$, or plus $Q_H/|U|$ for classical queries.

(b) All of $n_c$ ciphertexts decrypt correctly, except with $n_c$ times the probability in Theorem 1(b). The target asks for at most $\mathsf{B}$ updates.

(c) Beside the fixed setup matrices, the public parameters are $t$ and $\mathsf{B}$ digests, and an update has at most $\mathsf{B}$ witnesses. The first $t$ registrations evaluate at most $t\mathsf{B}L$ nodes, apart from the $\mathsf{B}$ roots of empty maps.

*Proof.* At count $t$, registry $i$ holds the registrations numbered $t'+1$ to $t'+2^{i-1}$, where $t'$ is $t$ with bits 1 to $i$ cleared. This holds by induction on $t$. So registration $t_0\le t$ sits in registry $i$ exactly if bit $i$ of $t$ is set, bit $i$ of $t_0-1$ is not, and their higher bits agree. That is the $i$ of decryption. Then $t'$ is also $t_0-1$ with bits 1 to $i$ cleared, so the registry's contents, digest and witness depend only on $t_0$ and $i$, and a user has at most $\mathsf{B}$ witnesses in all.

(a) The curator is deterministic and public, so a reduction to Theorem 1 runs it. It registers the game's one honest key if the adversary asks for that, and hands in the registries as they stand at the challenge, with the message repeated. No index is in two registries, so $`u^{*}`$ holds the honest key in one of them or is empty in all. For hashed identities, a key under another identity sits at $`u^{*}`$ only after a collision, and the second bound of Corollary 1 pays for excluding those. The curator and the challenger of Theorem 1 evaluate the same trees, and the proof of that theorem may run them as one algorithm, so these queries count once.

If the hashed identity is named first, the reduction draws $`u^{*}`$ uniformly, names it, and answers the hash of that identity by it. Let $\mathcal{E}$ be the event that another identity with hash $`u^{*}`$ is registered before the challenge. It has the same probability in both worlds, and rejecting on $\mathcal{E}$ changes the advantage by at most that probability. Under an oracle whose other values avoid $`u^{*}`$ it is impossible, so Lemma 6 with $\lambda=1/|U|$ gives the added term.

(b) For one ciphertext, run the curator in the same way, make the other ciphertexts from public data, and hand in the registries at the time of encryption. The witness that decryption uses is the one for those registries. Take a union bound. Every update that decryption asks for brings a new witness.

(c) A registry with $2^{i-1}$ keys has at most $2^{i-1}L$ nodes, and each key is in at most $\mathsf{B}$ of the registries built. ∎

The cost in (c) is an average. A single registration can rebuild a registry of $`2^{\mathsf{B}-1}`$ keys, so in the terms of Garg et al. the registration is weakly efficient (their Definition 3.5). Such a merge reuses nothing. The registry number is the context of every node, because the proof of Theorem 1 plants a column $a_i$ for each registry, so all $L$ levels of every key are computed again. At $L=29$ an identity of 256 bits can serve as its own index, but then only the selective bound says anything. Against quantum queries, the added term for a hashed identity named first is $Q_H2^{-129.5}$ at $L=29$ and $Q_H2^{-12.5}$ at $L=3$. With hashed identities, a user whose index is already taken is refused, which needs a collision and has probability at most $Q_H^2/2|U|$ for classical queries.

## F. One-round threshold batch release

### Why it works

In laconic encryption the sender knows the digest. Here it cannot, because the batch does not exist yet. It knows only its own leaf, a hash $h$ of the slot, index and tag. So it masks the message with $sh$, and sends the index blocks as before. If its pair later turns up in a batch with root $y$, anyone can use the witness to trade the mask $sh$ for $sy$. It remains for the committee to remove $sy$, with one message that works for every sender's $s$.

We cut $y$ into a short vector of digits $g$, so that $y\approx Gg$ for a fixed matrix $G$ of place values. The committee publishes a key $P\approx AZ$ and, for each slot, a vector $w\approx Ap$. Here $A$ is a public matrix, and $Z$ and $p$ are short secrets. The sender picks a second short row $t$ and sends, up to noise,

```math
c_A\approx tA,\qquad c_P\approx tP+sG,\qquad c^D\approx tw-sh+\tilde{\mathsf{m}}.
```

The block $c_P$ is ready for any batch, since $c_Pg\approx tPg+sy$. By the path identity, $\sum_jc_jv_j\approx sy-sh$. So $s$ cancels:

```math
c^D+c_Pg-\sum_jc_jv_j\approx t(w+Pg)+\tilde{\mathsf{m}}.
```

With $c_A$, this is an ordinary ciphertext for the public key $w+Pg$. The secret key is the release $z=p+Zg$, and subtracting $c_Az$ leaves the message. If the pair is not in the batch, the path ends at some other value $y^{\circ}$, and the mask $s(y^{\circ}-h)$ stays.

Why does a release not give away $Z$? Without $p$, releases would be linear equations in $Z$, and would soon determine it. With a fresh Gaussian $p$ in each slot, a release is only a hint, in the sense of Lemma 4.

There is one difficulty. The vector $w$ is published before $g$ is known, so a reduction must later produce a hint that agrees with it. It does so with the trapdoor of Lemma 8, and $A$ has a second block $A_2$ just to hold that trapdoor. This block costs 13.0 kB of our 63.1 kB, and we do not know whether the scheme is secure without it.

### The scheme

The scheme is a threshold form of batched identity-based encryption, which [Agarwal, Fernando and Pinkas](https://doi.org/10.1007/978-3-032-01881-6_3) introduced. The committee has $`N<q`$ members and threshold $k$. One key lasts for a *key period* of slots $`T\in\{1,\ldots,Q\}`$, and a *window* is a run of $\mathsf{w}$ consecutive slots in it. Tags have 256 bits.

A batch $S$ is a set of pairs (index, tag) that has distinct indices and respects the caps $D_j$. The application goes through the submitted pairs in a canonical order. It keeps the first tag per index and, where $`D_j<511`$, the first $D_j$ children per node. A pair that is dropped gets no release. Our games let the adversary choose the batch, so they cover any such rule.

**Public data.** Let $m=2n$ and $m'=2(n+1)$. Draw uniform $B_1,\ldots,B_L$ and a uniform $`A=[A_1\,\Vert\,A_2]`$, with $A_1\in R_q^{n\times n}$ and $A_2\in R_q^{n\times m'}$. For an integer $\beta_0$, put $b_0=\lceil q/\beta_0^2\rceil$ and $G=(b_0,b_0\beta_0)\otimes I_n$. For a vector $p=(p_0,p_1,p_2)\in R^{n+n+m'}$, write $`p_{12}=(p_1,p_2)`$.

**Ideal dealing.** A committee would make its secrets by adding up parts from several dealers, some of them corrupt. We model this by a trusted process that lets the adversary add any short part of its own.

1. The process draws honest parts $E^h,Z^h\in R^{n\times m}$ of width $s_K$ and, for each slot, $p_T^h$ of widths $(\tau,\tau,\tau_2)$. It shows $P^h=E^h+A_1Z^h$ and $`w_T^h=p_{T,0}^h+Ap_{T,12}^h`$.
2. The adversary hands in corrupt parts $E^c$, $Z^c$ and $p_T^c$, which are checked on their own. They are set to zero unless $\Vert\mathrm{vec}(E^c,Z^c)\Vert\le C_K$, and $`\Vert\mathrm{vec}(p_T^c)_{T\in W}\Vert\le C_p`$ for every window $W$, and $`\Vert p_{T,i}^c\Vert_{\sharp}\le C_i`$ for every $T$ and $i=0,1,2$.
3. Let $E$, $Z$ and $p_T$ be the sums of the honest and corrupt parts. The process publishes $P=E+A_1Z$ and $`w_T=p_{T,0}+Ap_{T,12}`$. Member $i$ gets Shamir shares $`[Z]_i`$ and $`[p_{T,12}]_i`$, which are the values at $i$ of random polynomials of degree below $k$ over $R_q$.

An honest dealer is the case in which all the bounds $C$ are zero. Honest parts are drawn afresh for each $\mathrm{pid}$, and our proof does not cover parts expanded from a seed. As with laconic keys, using them again under other matrices would show $`(A_1-A'_1)Z`$ without noise.

**Digest.** The leaves are $h(T,u,\mathrm{tag})=H(\text{leaf},T,u,\mathrm{tag})$, and the root is $`y=\mathrm{Tree}(T,u\mapsto h(T,u,\mathrm{tag}_u))`$, over the pairs $`(u,\mathrm{tag}_u)`$ of $S$. We cut $y$ into three digits and drop the lowest. With randomness $H(\text{coin},\text{root},T,y,\mathrm{salt})$, let $`(\bar{h},\lambda_0)=\mathrm{Split}_{b_0}(y)`$, $`(g'',g')=\mathrm{Rd}_{\beta_0}(\bar{h})`$ and $g=(g',g'')$. Then $Gg=y-\lambda_0$.

As in a node, we test that the digits are short. Put $p_g=m\varphi(\beta_0+1)^2/4$, $`p_{\lambda,0}=n\varphi b_0^2/4`$, $`x_{\circ}=10\ln 2`$ and $`x_{\sharp}=3\ln 2+\ln\binom{128}{14}`$. The digest is the $g$ of the first of 512 salts for which

```math
\Vert g\Vert^2\le B_g^2:=\mathrm{u}(2m,x_{\circ})p_g,\qquad\Vert g\Vert_{\sharp}^2\le S_g^2:=\mathrm{u}(28m,x_{\sharp})p_g,
```

```math
\Vert\lambda_0\Vert^2\le B_{\lambda}^2:=\mathrm{u}(2n,x_{\circ})p_{\lambda,0},\qquad\Vert\lambda_0\Vert_{\sharp}^2\le S_{\lambda}^2:=\mathrm{u}(28n,x_{\sharp})p_{\lambda,0}.
```

It is $\bot$ if $y=\bot$ or no salt passes.

Lemma 10 covers this step too, because $\lambda_0$ has proxy $b_0^2/4$ as before, and $g$ has proxy $(\beta_0+1)^2/4$. To see the second, take one coefficient, and let $\tilde{w}$ be its centered value inside $\mathrm{Split}$. For any reals $a_1$ and $a_2$,

```math
a_1g'+a_2g''=\frac{a_2}{b_0\beta_0}\tilde{w}-\frac{a_2}{b_0\beta_0}\lambda_0+\Big(a_1-\frac{a_2}{\beta_0}\Big)g',
```

and four times the proxy of this sum is at most $a_2^2(\beta_0^2+1)+(a_1\beta_0-a_2)^2\le(\beta_0+1)^2(a_1^2+a_2^2)$. So each of the four tests fails with probability at most $1/8$.

**Encryption.** The sender names a pair $(u,\mathrm{tag})$ and a set $W$ of *target slots* inside one window. It draws fresh rows $t,e_A$ of width $s_t$, rows $s,e_j$ of width $s_s$, a row $e_P$ of width $s_P$, and elements $e_T$ of width $s_D$. It puts

```math
c_A=tA+e_A,\qquad c_P=tP+sG+e_P,\qquad c_j=s(B_j-b_j\mu_{u_j}I)+e_j,
```

```math
c_T^D=tw_T-s\,h(T,u,\mathrm{tag})+e_T+\tilde{\mathsf{m}}\quad(T\in W).
```

It rounds the two blocks of $c_A$ with steps $`\Delta_{A1}`$ and $`\Delta_{A2}`$, and the rest with $\Delta_P$, $\Delta_j$ and $\Delta_D$.

**Release.** Member $i$ computes $g$ from $(T,S)$, refuses on $\bot$, and sends the share $`[z]_i=[p_{T,12}]_i+([Z]_ig,0)`$. Any $k$ correct shares interpolate to $`z=p_{T,12}+(Zg,0)`$.

**Check.** Anyone can test the combined $z$. Put $z_0=w_T+Pg-Az$, and accept if the centered representatives have $\Vert(z_0,z)\Vert_2\le B_z$, for the bound given below.

**Decryption.** Decode $`\bar{c}_T^D+\bar{c}_Pg-\bar{c}_Az-\sum_j\bar{c}_jv_j`$, where $(v_1,\ldots,v_L)$ is the witness for $u$ in the batch's tree.

### What we prove

In the *security game*, the adversary names $`u^{*}`$ and at most $k-1$ corrupt members, before setup and before any query. It takes part in the dealing and gets the corrupt members' shares. At any time, but only once per slot, it may ask for all honest shares on a batch $S_T$ of its choice. At one point it names $`(W,\mathrm{tag}^{*},\mathsf{m})`$ and gets a *challenge ciphertext*, which is either the real one for $`(W,u^{*},\mathrm{tag}^{*})`$ or a uniform one. No $S_T$ with $T\in W$, earlier or later, may contain $`(u^{*},\mathrm{tag}^{*})`$, though other tags may sit at $`u^{*}`$. Releases do not read ciphertexts, so the game has no decryption oracle.

The *correctness game* runs in the same way, with the real ciphertext, until the adversary asks for a batch $`S_T\ni(u^{*},\mathrm{tag}^{*})`$ with $T\in W$. This request comes after the ciphertext, may depend on it, and ends the game. The adversary wins if the digest is $\bot$ or decryption with $z$ is wrong. So the game covers an honest sender's first opening, in a slot that is released after encryption.

The parameters must meet four conditions, and to state them we need bounds on lengths. Let $x=130\ln 2$ and $x_Q=x+\ln Q$. For $a$ ring elements of width 1, Lemma 3 gives the tail bounds $\mathrm{fr}(a,x)=\sqrt{\mathrm{u}(2a,x+\ln 128)a\varphi}$ in the spectral norm and $\mathrm{eu}(a)=\sqrt{\mathrm{u}(a\varphi,x_Q)a\varphi}$ in the Euclidean norm. We bound the key by $B_K$, the trapdoor by $B_Y$, a window's masks by $B_p$, a hint about $s$ by $B_v$, and a release by $B_z$:

```math
B_K=s_K\,\mathrm{fr}((2n+1)m,x)+C_K,\qquad B_Y=s_{*}\mathrm{fr}((2n+1)m',x),
```

```math
B_p=\sqrt{\tau^2\mathrm{fr}(2n\mathsf{w},x_Q)^2+\tau_2^2\mathrm{fr}(m'\mathsf{w},x_Q)^2}+C_p,
```

```math
B_v=\Big(u_{\circ}\sum_jp_{v,j}+\big(B_{\lambda}+\sum_j(u_{\circ}p_{\lambda,j})^{1/2}\big)^2\Big)^{1/2}+2B_r+2^{22},
```

```math
B_z=\sqrt{\tau^2\mathrm{eu}(2n)^2+\tau_2^2\mathrm{eu}(m')^2}+\sqrt{C_0^2+C_1^2+C_2^2}+B_KS_g.
```

Fix the parameter $\beta'$ of Lemma 8, take $\tau_b$ and $d_1$ from there, and put $\tau_a=\mathrm{hw}(s_K,Q)B_g$. The conditions are these.

- (C1) The noise on $c_P$ and the $c_T^D$ covers a hint about $t$: $\mathrm{hw}(s_t,1)^2(B_K^2/s_P^2+B_p^2/s_D^2)\le 1$.
- (C2) A mask is wide enough both to hide the key and for the trapdoor sampler: $\tau^2\ge\tau_a^2+\tau_b^2$, and $\beta'$ and $\tau_2$ meet the conditions of Lemma 8.
- (C3) The noise on the $c_T^D$ also covers the hints about $s$: $s_D^2\ge\tau^2+\mathrm{hw}(s_s,\mathsf{w})^2B_v^2$.
- (C4) A release is short beside the modulus: $`48s_{*}B_z\le q`$.

**Theorem 2 (batch release).** Let $3\le n\le 64$, $\mathsf{w}\le n$ and $s_t,s_s,s_K>s_0$, and assume (C1) to (C4). Let $\mathrm{Adv}$ refer to Module-LWE with $N'=(L+6)n+14\mathsf{w}$ samples. Put $d_K=(2n+1)m\varphi$, $d_s=(n+N')\varphi$,

```math
\varepsilon_1=(Q(2d_K+9d_1)+d_K)\varepsilon,\qquad\varepsilon_2=(6d_1+(2\mathsf{w}+2)d_s)\varepsilon.
```

(a) The advantage in the security game is at most

```math
(2+2m+2m')\mathrm{Adv}+2\delta_H+5\cdot 2^{-130}+2\varepsilon_1+\varepsilon_2.
```

(b) If $`q,Q<2^{64}`$, the correctness game is won with probability at most

```math
(2+m+m')\mathrm{Adv}+\delta_H+Q_H2^{-255}+5.6\cdot 2^{-130}+\varepsilon_1+\varepsilon_2+2\mathsf{w}e^{3d_1\varepsilon}\delta_2.
```

Here, for any $\theta>0$ at which Lemma 12(b) defines the three terms $`\Psi_{\theta}`$,

```math
\delta_2=\binom{255}{9}2^9\exp\Big(-9\theta\Theta+\frac{9}{2}\theta^2V+\Psi_{\theta}(n,\tau,s_t,C_0)+\Psi_{\theta}(n,\tau,\varsigma_1,C_1)+\Psi_{\theta}(m',\tau_2,\varsigma_2,C_2)\Big),
```

where $`\varsigma_i^2=s_t^2+\Delta_{Ai}^2/12`$, $\Theta=q/4-1-\Delta_D/2-\Theta_K$, $\Theta_K=(\varsigma_1\sqrt{\mathrm{u}(\varphi,132\ln 2)\varphi}+1)B_KS_g/3$ and

```math
V=s_D^2+(s_P^2+\Delta_P^2/12)S_g^2+s_s^2\Big(S_{\lambda}+\sum_j(u_{\sharp}p_{\lambda,j})^{1/2}\Big)^2+\sum_j(s_s^2+\Delta_j^2/12)u_{\sharp}p_{v,j}.
```

(c) Except with probability $3\cdot 2^{-130}$, the honest $z$ passes the check for all slots and batches. An adversary that holds all shares finds $z\ne z'$ that both pass for one $(T,g)$ with probability at most $`1.4\,\mathrm{Adv}`$.

### Proof of security

The proof first gets the committee out of the way. Once $c_A$ is uniform, it supplies one more row of $A$, and $c_P$ and $c_T^D$ contain the matching new rows of $P$ and $w_T$. Games 1 to 5 show that these rows act as one-time pads, except that each release in a target slot reveals one value $V_T$. That value looks like the last part of a laconic ciphertext, and Games 6 and 7 hide it as in Theorem 1.

*Proof of (a).* We ignore rounding, as before. We may assume exactly $k-1$ corrupt members, since extra shares only help. Their shares are uniform and independent of the secrets. The release shares of a slot lie on a polynomial of degree below $k$, with value $z$ at 0 and known values at the $k-1$ corrupt points. So the honest shares can be computed from $z$, and we need only simulate $z$. Put $`z_T^c=p_{T,12}^c+(Z^cg,0)`$ and $`h_T=h(T,u^{*},\mathrm{tag}^{*})`$. We start in the real world.

*Game 1: $c_A$ is uniform.* Let $x_t=(t,-e_A)$ and $`c_A=(c_{A1},c_{A2})`$, and stack the key as $\mathsf{K}=(E;Z;0)$. Then $`tP=c_{A1}Z+x_t\mathsf{K}`$ and $`tw_T=c_Ap_{T,12}+x_tp_T`$. So one hint, with matrix $`[\mathsf{K}\,\Vert\,(p_T)_{T\in W}]`$ up to signs and with widths $(s_P,s_D)$, yields $c_P$ and the $c_T^D$. The reduction knows all keys, and answers releases itself.

By Lemma 3(c), except with probability $3\cdot 2^{-130}$ over the honest parts, $\Vert\mathsf{K}\Vert\le B_K$ and the masks of every window have norm at most $B_p$. This event depends neither on $W$ nor on the world. Then (C1) is the hypothesis of Lemma 4. Here and below, the lower bounds on widths in Lemmas 2 and 4 follow from our conditions, since all norm bounds exceed 1. The cost is $\mathrm{Adv}+5d_1\varepsilon+3\cdot 2^{-130}$.

Now $a=(a_1,a_2)=c_A-tA-e_A$ is uniform and independent of $x_t$. Substituting,

```math
c_P=tP+sG+a_1Z+e_P,\qquad c_T^D=tw_T-sh_T+\tilde{\mathsf{m}}+ap_{T,12}+e_T.
```

Draw $a$ at the start, set $c_A=a+tA+e_A$, and let $`\hat{A}_i`$ be $A_i$ with $a_i$ added as a last row.

*Game 2: a trapdoor.* Set $`\hat{A}_2=G'-[I\,\Vert\,\hat{A}_1]Y`$, with $Y$ of width $`s_{*}`$, so that $`\hat{A}=[I\,\Vert\,\hat{A}_1\,\Vert\,\hat{A}_2]`$ is as in Lemma 8. Each column is a Module-LWE instance with $n+1$ samples, so this costs $m'\mathrm{Adv}$. Redrawing $Y$ until $`\Vert\mathrm{vec}\,Y\Vert\le B_Y`$ costs $2^{-130}$.

*Game 3: masks are sampled late.* The new row needs noise of its own, which we take from the ciphertext's. Split $e_P=e'+e''$ with widths $s_K$ and $\sqrt{s_P^2-s_K^2}$, and $e_T=e_T^a+e_T^b$ with widths $\tau$ and $\sqrt{s_D^2-\tau^2}$. By Lemma 2 this costs at most $d_1\varepsilon$. Draw $e_T^a$ for every slot. The extended secrets are $\hat{K}=(E^h;e';Z^h)$ and $`\hat{p}_T=(p_{T,0}^h,e_T^a,p_{T,12}^h)`$. Their images are $`\hat{P}=[I\,\Vert\,\hat{A}_1]\hat{K}=(P^h;\alpha)`$ and $`\hat{w}_T=\hat{A}\hat{p}_T=(w_T^h;\alpha_T)`$, whose last rows are the pads:

```math
c_P=tP+sG+\alpha+e''+a_1Z^c,\qquad c_T^D=tw_T-sh_T+\tilde{\mathsf{m}}+\alpha_T+e_T^b+ap_{T,12}^c.
```

A release is $`z=\hat{z}_{12}+z_T^c`$, where $`\hat{z}=\hat{p}_T+(\hat{K}g,0)`$. Before its release, $`\hat{p}_T`$ is used only through $`\hat{w}_T`$, because the dealing tests no honest part. By Lemma 8, $`\hat{w}_T`$ is $3d_1\varepsilon$-close to uniform, so we draw it uniformly. Let $\Sigma$ be the covariance of $`\hat{p}_T`$, with widths $\tau$ and $\tau_2$. Given everything else, $\hat{z}$ is the Gaussian of covariance $\Sigma$ and center $(\hat{K}g,0)$ on the coset $`\hat{A}\hat{z}=\hat{w}_T+\hat{P}g`$.

We sample it in two steps instead. Draw the hint $\mathsf{k}=\hat{K}g+f$, with $f$ of width $\tau_a$. Then run the sampler of Lemma 8 with widths $(\sqrt{\tau^2-\tau_a^2},\tau_2)$ and center $(\mathsf{k},0)$, as (C2) allows. Summing over $f$ coordinate by coordinate, as in Lemma 2, the probability of $\hat{z}$ is a constant times $`\rho_{\Sigma}(\hat{z}-(\hat{K}g,0))e^{\pm 2d_1\varepsilon}`$. So for every $g$ it is $4d_1\varepsilon$-close to the Gaussian. Over all slots, the two changes cost $7Qd_1\varepsilon$.

*Game 4: $\hat{P}$ is uniform.* Now $\hat{K}$ is used only in $\hat{P}$ and in at most $Q$ hints $\hat{K}g+f$, each with a matrix of norm $\Vert g\Vert\le B_g$. The reduction computes $`\hat{A}_2`$ from $`\hat{A}_1`$ and $Y$. Lemma 4 with $m$ secrets costs $`m\,\mathrm{Adv}+(2Q(d_K+d_1)+d_K)\varepsilon`$.

*Game 5: the same distribution, drawn in another order.* The rows $\alpha$ and $\alpha_T$ are now all uniform. Draw $c_P$ uniformly, and let it define $\alpha$. Of these rows, a release needs only $\nu_T=\alpha_T+\alpha g$, the last entry of $`\hat{w}_T+\hat{P}g`$. Eliminating $\alpha$ and $\alpha_T$ gives $c_T^D=\nu_T+\kappa_T+V_T$, where

```math
\kappa_T=t(w_T+Pg)-c_Pg+e''g+az_T^c,\qquad V_T=s(y-\lambda_0-h_T)+\tilde{\mathsf{m}}+e_T^b.
```

In each slot, whichever of $c_T^D$ and $\nu_T$ is needed first is uniform, being padded by the unused $\alpha_T$. The other is needed only if $T\in W$ is released, and then this equation gives it. So $s$ enters only the $c_j$ and at most $\mathsf{w}$ values $V_T$.

*Game 6: planting.* Shift $`B_j=B_j^{*}+b_j\mu_{u_j^{*}}I`$. The reduction does not know $`\mathrm{tag}^{*}`$ or $W$ in advance, so it plants every leaf at $`u^{*}`$. It arranges that the difference of any two tags' leaves contains a uniform column. Draw a uniform $A'$ and uniform $`A''_0,\ldots,A''_{\mathsf{w}-1}\in R_q^{n\times 14}`$. Let $\varrho(\mathrm{tag})\in\mathbb{Z}^{14}$ be 1 followed by the 13 digits of the tag in base $2^{20}$. For all $T$ and all tags, plant

```math
h(T,u^{*},\mathrm{tag})=[I\,\Vert\,A']r+A''_{T\bmod\mathsf{w}}\,\varrho(\mathrm{tag}).
```

On critical dummy inputs, defined as in Theorem 1 but with a slot $T\le Q$ as the context, plant $`\omega=[I\,\Vert\,A']r`$. Lemma 7 costs $\delta_H$, and nothing is programmed after the start.

For a released $T\in W$, with $i=T\bmod\mathsf{w}$, we get $`y^{\circ}-h_T=[I\,\Vert\,A']\bar{r}+A''_i\bar{\varrho}`$. Here $\bar{r}=(r',r'')$ has norm at most $2B_r$. The vector $\bar{\varrho}$ is $`\varrho(\mathrm{tag})-\varrho(\mathrm{tag}^{*})`$ if a tag sits at $`u^{*}`$, and $`-\varrho(\mathrm{tag}^{*})`$ if none does, so its norm is below $2^{22}$. With $c'=sA'+\epsilon'$ and $`c''_i=sA''_i+\epsilon''_i`$, for errors of width $s_s$, Lemma 9 gives

```math
V_T=\sum_jc_jv_j+c'r''+c''_i\bar{\varrho}+\tilde{\mathsf{m}}+\Big[s(r'-\lambda-\lambda_0)-\sum_je_jv_j-\epsilon'r''-\epsilon''_i\bar{\varrho}+e_T^b\Big].
```

*Game 7: the rest is uniform.* The brackets are at most $\mathsf{w}$ adaptive hints, of norm at most $B_v$. By (C3), Lemma 4 makes the $c_j$, $c'$ and $`c''_i`$ uniform, at a cost of $\mathrm{Adv}+(2\mathsf{w}+2)d_s\varepsilon$. Since $`(u^{*},\mathrm{tag}^{*})\notin S_T`$, some entry of $\bar{\varrho}$ is nonzero, and it is a unit because (C4) forces $q>2^{20}$. The slots of a window have distinct $i$, so each $`c''_i`$ is hidden and used once. Each $V_T$ is therefore uniform given the rest. In this game $c_P$ and the $c_j$, $c_T^D$ and $\nu_T$ are all uniform and independent, and $c_A=a+tA+e_A$.

*The uniform world.* Draw $t$, $e_A$, $e'$ and the $e_T^a$ here too, and write the uniform $c_A$ as $a+tA+e_A$. Apply Games 2, 3 (without the split) and 4, and then the planting. This reaches Game 7, as $\alpha_T$ makes $\nu_T$ uniform. It costs $(m+m')\mathrm{Adv}+2^{-130}+\varepsilon_1+\delta_H$. ∎

### Proof of correctness

It may seem odd that a failure bound needs Module-LWE. The reason is that the adversary picks the batch after seeing the ciphertext. If it could see the sender's noise, it could try to aim $g$ and the witness at it. So we move to Game 7, where the view says nothing about $s$ or the noise on the index blocks. The trapdoor is still in place there, and the batch may depend on $t$ and $e_A$. For the term in which those meet $g$, we allow for the worst $g$, and that allowance is $\Theta_K$.

*Proof of (b).* Lemma 10 covers the case $\bot$. A wrong decryption can be tested efficiently from the view, and Games 1 to 7 used the rule on $S_T$ only to call $V_T$ uniform. So it suffices to bound that event in Game 7.

In the last slot $T$ we have $y^{\circ}=h_T$, so $\bar{r}=0$ and $\bar{\varrho}=0$. Write $`\hat{z}=(\hat{z}_0,\hat{z}_{*},\hat{z}_{12})`$, where $`\hat{z}_{*}`$ belongs to the added row. The coset equation gives $`\nu_T=\hat{z}_{*}+a\hat{z}_{12}`$ and $`w_T+Pg-Az=z_0=\hat{z}_0+p_{T,0}^c+E^cg`$. Write $\xi$ for rounding errors, and let $\bar{x}=(t,-e_A-\xi_A)$, in blocks $`\bar{x}_0,\bar{x}_1,\bar{x}_2`$. Let $\psi=\hat{z}-(\hat{K}g,0)$, which plays the part of the honest mask. Let $\mathsf{K}'$ be the sum of $(E^c;Z^c)$ and $\hat{K}$ without its row $e'$. The decoded element is $`\tilde{\mathsf{m}}+\xi_D+\mathcal{N}_1+\mathcal{N}_2+\mathcal{N}_3+\mathcal{N}_4`$, where

```math
\mathcal{N}_1=\psi_{*}+\bar{x}(\psi_0,\psi_{12}),\qquad\mathcal{N}_2=e_T^b+(e''+\xi_P)g-s(\lambda+\lambda_0)-\sum_j(e_j+\xi_j)v_j,
```

```math
\mathcal{N}_3=\bar{x}p_T^c,\qquad\mathcal{N}_4=((\bar{x}_0,\bar{x}_1)\mathsf{K}'+e')g.
```

We take the first two terms together. Let $\mathcal{F}$ consist of the oracle, $\hat{A}$, $Y$, $\hat{K}$, $\bar{x}$, $c_T^D$ and the view up to the choice of $S_T$. All earlier $`V_{T'}`$ were uniform, and $c_P$ and the $c_j$ are uniform and were shown only as cells. So, given $\mathcal{F}$, the variables $s,e_j,e'',e_T^b,\xi_P,\xi_j$ are independent and keep their proxies. Given these too, $\psi$ is the fresh $f$ plus the sampler's offset from its center. By Lemmas 3(a) and 8, it has proxy $\Sigma$ up to a factor $e^{3d_1\varepsilon}$, on any coset. By Lemma 12(a) and the tests, every pattern $\chi$ has

```math
\mathbb{E}\big[e^{\theta\langle\chi,\mathcal{N}_1+\mathcal{N}_2\rangle}\mid\mathcal{F}\big]\le e^{3d_1\varepsilon}\exp\Big(\frac{9}{2}\theta^2V+\frac{1}{2}\theta^2\big(\tau^2\Vert\chi\bar{x}_0^{*}\Vert_2^2+\tau^2\Vert\chi\bar{x}_1^{*}\Vert_2^2+\tau_2^2\Vert\chi\bar{x}_2^{*}\Vert_2^2\big)\Big).
```

For the fourth term, assume that $`\Vert\mathrm{vec}\,\hat{K}\Vert\le B_K-C_K`$, which fails with probability at most $2^{-130}$. Let $\mathcal{E}$ be the event $`\Vert(\bar{x}_0,\bar{x}_1)\mathsf{K}'\Vert_2>\varsigma_1\sqrt{\mathrm{u}(\varphi,132\ln 2)\varphi}\,B_K`$. Outside $\mathcal{E}$ we have $`\langle\chi,\mathcal{N}_4\rangle\le 9\Theta_K`$, by Lemma 12(a) and $\Vert e'\Vert_2\le B_K$. A failure then needs $`\langle\chi,\mathcal{N}_1+\mathcal{N}_2+\mathcal{N}_3\rangle\ge 9\Theta`$ for some pattern. Write $`M_{\chi}`$ for the right side of the last display. By Markov's inequality, the failure probability given $\mathcal{F}$ is at most

```math
\Phi=\min\Big(1,\ \mathbf{1}_{\mathcal{E}}+\sum_{T\in W}\sum_{\chi}e^{-9\theta\Theta+\theta\langle\chi,\bar{x}p_T^c\rangle}M_{\chi}\Big).
```

It remains to average $\Phi$. It depends on the fresh $t$, $e_A$ and seed, and on $\omega=(\hat{A},\mathsf{K}',W,p_W^c)$, which is fixed before them and fits in $2^{40}$ bits. Apply Lemma 11 to the mean of $\Phi$ over $t$ and $e_A$, so that at a factor of 2 we may take the dither to be uniform. Then the blocks of $\bar{x}$ are independent, with proxies $s_t^2$, $\varsigma_1^2$ and $\varsigma_2^2$. The bounds $C_i$ hold in every slot, so Lemma 12(b) bounds the mean of the double sum by $\mathsf{w}e^{3d_1\varepsilon}\delta_2$. The vector in $\mathcal{E}$ has a proxy of norm at most $\varsigma_1^2B_K^2$ and trace at most $\varphi\varsigma_1^2B_K^2$, so $\Pr[\mathcal{E}]\le 2^{-132}$ by Lemma 3(b). The constants add up to $(3+1+1+0.5)2^{-130}+2^{-199}$. ∎

*Proof of (c).* The honest release has $(z_0,z)=p_T^h+p_T^c+\mathsf{K}g$. Lemma 3(b) and (c) bound the honest parts, and then $\Vert\mathsf{K}g\Vert_2\le B_KS_g$.

Two releases that pass would give a short kernel vector of $`[I\,\Vert\,A]`$, and that tells LWE samples from uniform ones. Take an instance $(A,b)$, and run the adversary on $A$ with keys of our own, without using $b$. Let $\delta=z-z'\ne 0$ and $`\delta_0=z_0-z'_0`$, so that $\delta_0+A\delta=0$ and $\Vert(\delta_0,\delta)\Vert_2\le 2B_z$. Accept if such a pair appears and the constant coefficient of $b\delta$ is below $q/8$ in size.

If $b=sA+e$, this is a coefficient of $e\delta-s\delta_0$, with proxy $`(2s_{*}B_z)^2\le(q/24)^2`$. Given a pair, we then accept with probability at least $1-2e^{-4.5}$. If $b$ is uniform, then $b\delta$ is uniform in a nonzero ideal. The ideal is closed under multiplication by $X$, so the constant coefficient is a nonzero linear form on it, and is uniform. The gap exceeds $0.72$. ∎

### Many ciphertexts, and an adaptive index

In use there are many senders, and each hashes its message to a key that encrypts the transaction. Some of their pairs are released and some are not.

**Corollary 3 (many ciphertexts, classical queries).** Under the hypotheses of Theorem 2, let $n_c$ ciphertexts carry independent uniform messages $`\mathsf{m}_i`$, used as keys $`H(\text{key},\mathsf{m}_i)`$, with all indices named at the start. Allow a release on any batch, once per slot. Consider the event that a classical adversary queries some $`\mathsf{m}_i`$ while no released $S_T$ with $T\in W_i$ holds $`(u_i,\mathrm{tag}_i)`$. Its probability is at most $n_c$ times the sum of $Q_H2^{-191}$ and the bound of Theorem 2(a), where $Q_H$ counts the queries of all parties in this game.

*Proof.* Fix $i$. The reduction makes the other ciphertexts itself, uses a random key for $i$, and stops before a release that holds pair $i$ in one of its target slots. It forwards every release that comes before ciphertext $i$. If one of them turns out to hold pair $i$ in a target slot when that ciphertext is requested, the event can no longer begin for $i$, and the reduction stops without asking for a challenge. It accepts if $`\mathsf{m}_i`$ was queried before it stopped, by the adversary or for another key. With a uniform ciphertext, the view is independent of $`\mathsf{m}_i`$ until that query. Take a union bound over $i$. ∎

If the index is adaptive, we guess it as before. Only the last two games pay for the guess.

**Corollary 4 (adaptive index).** Under the hypotheses of Theorem 2, let the adversary name $`u^{*}`$ only when it asks for the challenge ciphertext. Then its advantage in the security game is at most

```math
(1+2m+2m')\mathrm{Adv}+|U|(\mathrm{Adv}+2\delta_H)+5\cdot 2^{-130}+2\varepsilon_1+(1+|U|\delta_H)\varepsilon_2.
```

*Proof.* Games 1 to 5, and Games 2 to 4 of the uniform world, do not use $`u^{*}`$ before it is named. After them, guess $u$ as in Corollary 1, and stop unless the adversary names $`u^{*}=u`$. Games 6 and 7 apply with $u$. The $c_j$ and the $V_T$ are needed only after $`u^{*}`$ is named, so the Gaussian changes of Game 7 cost their distance times $1/|U|+\delta_H$. ∎

For correctness with an adaptive index we have only the plain guessing argument, which multiplies the whole bound of Theorem 2(b) by $|U|$.

## G. What the schemes do not give

### Three ways to misuse them

The theorems assume that senders use fresh randomness, that members release on one batch per slot, and that recipients decrypt with the true witness. Our schemes need all three.

A sender might hope to save work by keeping its secret row. But two index blocks under the same $s$ differ by a multiple of $s$, from which the random matrix has canceled.

**Proposition 1 (randomness serves once).** Let two ciphertexts under one setup share $s$ and differ in $u_j$. Suppose that $`4b_j\Vert s\Vert_{\infty}+b_j<q`$ and that the errors of $`\bar{c}_j-\bar{c}'_j`$ are below $b_j/2$, as holds for all our sets [except with probability below $2^{-1000}$](../../code/delivery/monomial-tree-laconic-encryption/bounds.out). Then anyone can compute $s$. Laconic messages open at once, and batch messages open under any release of a slot in $W$.

*Proof.* Let $\mu$ and $\mu'$ be the two points. The difference $`\bar{c}_j-\bar{c}'_j`$ is $b_j(\mu'-\mu)s$ plus the errors, without wrapping around modulo $q$. Rounding gives $(\mu'-\mu)s$, and $\mu'-\mu$ is a unit. Then $`\bar{c}_i^D-sy_i`$, or $`\bar{c}_T^D+\bar{c}_Pg-\bar{c}_Az-s(Gg-h)`$ for the ciphertext's leaf $h$, is $\tilde{\mathsf{m}}$ plus a part of the ordinary decryption noise. ∎

As a precaution, an implementation can derive all its randomness from 32 fresh bytes together with $\mathrm{pid}$, the digests or slot keys, the index, the tag and the message. These bytes are used only inside oracle inputs. By Lemma 6 with $\lambda=2^{-256}$, this adds $Q_H2^{-127}$ per ciphertext to Theorems 1(a), 2(a) and 2(b), or $Q_H2^{-256}$ for classical queries. Both exceed the $Q_H2^{-296}$ of the two security bounds, and a string of $t$ bits makes them $2Q_H2^{-t/2}$ and $Q_H2^{-t}$. In Theorem 1(b), a second use of Lemma 11, for the new domain, turns $2\delta_1+2^{-199}$ into $4\delta_1+2^{-197}$. Theorem 2 also has all target slots named at encryption, so a sender who wants more slots should encrypt afresh.

The second misuse is easier to fall into. A member's share of the key is hidden by its share of the slot's mask. But once a *quorum* of $k$ members has released, everyone's share of that mask is used up.

**Proposition 2 (shares on a second batch add up).** Suppose that in some slot $k$ members release on $g$, and member $i$ releases on $g^{\dagger}\ne g$. Then $`[Z]_i(g^{\dagger}-g)`$ is public. After $m$ such slots whose differences form an invertible matrix, $`[Z]_i`$ is public. Once this has happened to $k-c$ honest members, at any times in the key period, $c$ corrupt members know $Z$. They can then compute the release of every batch for every released slot.

*Proof.* The $k$ shares determine the polynomial, and hence member $i$'s share on $g$. Subtract it from the share on $g^{\dagger}$. From $k$ shares of $Z$, interpolate $Z$. Then $`p_{T,12}=z-(Zg,0)`$. ∎

At rank 9 we have $m=18$, in a key period of 1,024 slots. Member $i$ need not even release twice: it is enough to disagree with the quorum. That can happen when a member is cloned or restored, when the chain reorganizes, or when two implementations differ on a test. One honest share on a second batch already takes us outside Theorem 2. Section J asks whether further masks could protect a member in the minority.

The third misuse concerns a recipient who fetches its laconic witness from a server. If it does not test the witness, our scheme is open to a reaction attack, of the kind that [Fluhrer](https://eprint.iacr.org/2016/085) gives for reused Ring-LWE keys. Here is a sketch. By altering $v_j$, the server adds a shift of its choice to the decoded element. Any visible reaction to success or failure then lets it read off $`\bar{c}_0r_1`$, and enough such products give $r_1$. A re-encryption check does not help, because the ciphertext is honest. The remedy is to test the witness against the path identity.

**Proposition 3 (witness check).** Let $`B_w^2=u_{\sharp}\sum_jp_{v,j}+u_{\sharp}(\sum_jp_{\lambda,j}^{1/2})^2`$. Let $\lambda'$ be the centered representative of $`\mathrm{pk}+\sum_j(B_j-b_j\mu_{u_j}I)v_j-y`$, and accept the witness if $\Vert(v_1,\ldots,v_L,\lambda')\Vert_2\le B_w$. The true witness passes. If $`48s_{*}B_w\le q`$ and $u$ is named before setup, an adversary finds two distinct accepted witnesses for one $(y,\mathrm{pk},u)$ with probability at most $`1.4\,\mathrm{Adv}`$, for Module-LWE with $Ln$ samples. If instead the adversary names an identity at the end, and $u$ is its hash $H(\text{id},\cdot)$, the bound is $`1.4\,Q_H\mathrm{Adv}`$ for classical queries and $1.4(2Q_H+1)^2\mathrm{Adv}$ for quantum ones.

*Proof.* The true witness passes by Lemma 9, the node tests and $`\Vert\cdot\Vert_2\le\Vert\cdot\Vert_{\sharp}`$. For uniqueness, shift $`B_j=B_j^{*}+b_j\mu_{u_j}I`$. The difference of two witnesses gives a nonzero kernel vector of $`[I\,\Vert\,B_1^{*}\,\Vert\cdots\Vert\,B_L^{*}]`$, of norm at most $2B_w$. Argue as in Theorem 2(c).

For a hashed identity, draw a uniform $u$ at the start and shift by it. The shifted matrices are uniform and independent of $u$. With classical queries, count the hash of the named identity as a query, guess which new query it is, and answer that query by $u$. The simulation is perfect, and the guess is right with probability at least $1/Q_H$. With quantum queries, apply the measure-and-reprogram theorem of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282) (Theorem 2) for each choice of the matrices, with $u$ as the reprogrammed value and acceptance of both witnesses at index $u$ as the predicate. A pair then appears with at least $(2Q_H+1)^{-2}$ times the adversary's probability. ∎

All our laconic sets meet the condition, with $`48s_{*}B_w/q\le 0.47`$. An index that is named late and is not a hash costs a factor of $|U|$, which leaves no bound at $L=29$. So on a deep tree the check is covered for an adaptive target only if identities are hashed, and the sets of Section H do not allow for any of these factors. The digest $y$ must itself be authentic, and the test does nothing against malicious senders.

### Wrong shares and corrupt dealers

In batch release, the check of Section F works because the combined $z$ is short. A single share is not short, so the check cannot tell us which member lied. The shares do form a Reed–Solomon codeword of dimension $k$, so with $c$ wrong shares and $n_s$ missing ones, unique decoding works when $N-n_s\ge k+2c$. Otherwise one searches for a subset that passes the check, which Theorem 2(c) makes sound.

A distributed dealing has to enforce the bounds $C_K$, $C_p$ and $C_i$ on the corrupt parts. A proof of Euclidean length does not give them. A vector's spectral norm can be $\sqrt{128}\approx 11$ times its Euclidean length, while our bounds for one part are only [1.4 to 2.4 times](../../code/delivery/monomial-tree-laconic-encryption/bounds.out) its typical Euclidean length. But both of our norms can be certified by quadratic equations over $R$. For a vector $w$ over $R$, let $`\Gamma(w)=\sum_iw_i^{*}w_i`$, so that $`\sigma_k(\Gamma(w))=\Vert\sigma_k(w)\Vert_2^2`$. The bound $\Vert w\Vert^2\le M$ says that $M-\Gamma(w)$ is nonnegative in every embedding, and so it is nearly of the form $`\alpha^{*}\alpha`$. The mean of the 14 largest values is bounded in the same way, by a threshold and the excesses over it.

**Lemma 13 (norm certificates).** Let $M$ be a positive integer and $\mathcal{B}=\sqrt{M}$.

(a) Consider $\alpha,\delta\in R$ with $`\Gamma(w)+\alpha^{*}\alpha+\delta=M`$ and $\Vert\delta\Vert_2\le 16\mathcal{B}+725$. They exist if $\Vert w\Vert\le\mathcal{B}$, and only if $\Vert w\Vert\le\mathcal{B}+91$.

(b) Consider $\alpha,\alpha',\delta\in R$ with $\Vert\delta\Vert_2\le 875\mathcal{B}+14280$ and

```math
7\,\Gamma(w)+7\alpha^{*}\alpha+\delta=7M-64\Vert\alpha'\Vert_2^2+7\alpha^{\prime*}\alpha'.
```

They exist if $`\Vert w\Vert_{\sharp}\le\mathcal{B}`$, and only if $`\Vert w\Vert_{\sharp}\le\mathcal{B}+189`$.

*Proof.* Put $x_k=\sigma_k(\Gamma(w))$. For any reals $`y_1,\ldots,y_{128}\ge 0`$ there is an element $\tilde{\alpha}$ with real coefficients and $\sigma_k(\tilde{\alpha})=\sqrt{y_k}$. Rounding it gives $\alpha=\tilde{\alpha}+e\in R$ with $\Vert e\Vert_2\le 8$ and $\Vert e\Vert\le 8\sqrt{128}$. A product has $\Vert ab\Vert_2\le\Vert a\Vert\,\Vert b\Vert_2$, so $`\Vert\alpha^{*}\alpha-\tilde{\alpha}^{*}\tilde{\alpha}\Vert_2\le 16\Vert\tilde{\alpha}\Vert+725`$. In both equations the values $\sigma_k(\delta)$ are real, and their squares add up to $128\Vert\delta\Vert_2^2$.

(a) Take $y_k=M-x_k\le M$. Conversely, $x_k\le M+\sqrt{128}\,\Vert\delta\Vert_2\le(\mathcal{B}+91)^2$.

(b) Let $t$ be the 14th largest $x_k$, and $`y'_k=\max(x_k-t,0)`$. The mean of the $`y'_k`$ is $`\frac{7}{64}(\Vert w\Vert_{\sharp}^2-t)\le\frac{7}{64}M`$, and it equals $\Vert\tilde{\alpha}'\Vert_2^2$. Put $`y_k=M-\Vert w\Vert_{\sharp}^2+t+y'_k-x_k`$, which lies in $[0,M]$. Then $\tilde{\alpha}$ and $\tilde{\alpha}'$ solve the equation with $\delta=0$. Rounding changes $`\alpha^{*}\alpha`$ by at most $16\mathcal{B}+725$, and $`\alpha^{\prime*}\alpha'`$ by at most $2\Vert\tilde{\alpha}'\Vert_2\Vert e'\Vert+725\le 60\mathcal{B}+725$. It changes $\frac{64}{7}\Vert\alpha'\Vert_2^2$ by at most $49\mathcal{B}+586$. These add up to less than $125\mathcal{B}+2040$. Conversely, average the equation over the 14 embeddings with the largest $x_k$. The mean of $|\sigma_k(\alpha')|^2$ over them is at most $\frac{128}{14}\Vert\alpha'\Vert_2^2$, and that of $|\sigma_k(\delta)|$ at most $\sqrt{128/14}\,\Vert\delta\Vert_2$. So $`\Vert w\Vert_{\sharp}^2\le M+378\mathcal{B}+6169\le(\mathcal{B}+189)^2`$. ∎

A dealer publishes the images $E+A_1Z$ and $`p_{T,0}+Ap_{T,12}`$ of its part. It proves in zero knowledge that it knows a preimage with one certificate for the key, one for each window and three for each slot. It sets each $\mathcal{B}$ below the bound for one part by the slack of the lemma, and certifies twice the key, which halves that slack. The proof system of [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) (Theorem 5.3) covers all that the statement needs: quadratic equations with the map $`w\mapsto w^{*}`$, equations on single coefficients, and exact Euclidean bounds. The equations must hold over the integers. So the dealer also commits to the quotients by $q$, works modulo a larger prime, and excludes a wrap-around by that system's approximate bound on the whole witness.

[A script](../../code/delivery/monomial-tree-laconic-encryption/certificates.py) builds the certificates for a part drawn at the widths of our last batch set, and checks them in integers. An honest part misses one of the certified bounds with probability below $2^{-127}$. By the formulas of that paper, with a masking width for each block of the witness, the script also [estimates](../../code/delivery/monomial-tree-laconic-encryption/certificates.out) a modulus of 116 bits and a proof of 77 MB for 1,024 slots. The same dealer sends 389 MB of shares to ten members.

A proof does not make a part random. Seven honest parts add up to about $\sqrt{7}$ times the length of one, but seven corrupt dealers can all deal the same vector. So with one honest dealer and seven others, each tested separately, the bounds must allow for a factor of 7. The certificates enforce the norm checks of the ideal dealing. Theorem 2 still takes it as given that the shares match the parts, and that the corrupt parts are handed in (Section J).

### Batch release in a ledger

A transaction has a linkable part $x_0$, such as the nullifiers that mark its notes as spent. A ledger would use batch release to hide $x_0$ until the transaction is mined. The wallet sends out a *seal*, which stands for the transaction in a block and puts its pair in the batch, and a ciphertext of $x_0$. After the release, someone decrypts and posts $x_0$. The ciphertext is large, so we would like to keep it off chain. But then a miner who alone holds it may be able to read $x_0$ and still let the transaction lapse. This barrier does not depend on the encryption scheme.

**Theorem 3 (sole holder).** A wallet emits a seal $\mathrm{sg}$ and a ciphertext $\mathrm{ct}$, and is then silent. The adversary is the only other party that sees $\mathrm{ct}$, and it may mine. Suppose that:

- (i) mining $\mathrm{sg}$ needs neither $\mathrm{ct}$ on chain nor an honest message that depends on it;
- (ii) honest releases appear in public, and are functions of the keys and the chain;
- (iii) on every chain that holds $\mathrm{sg}$, the releases and $\mathrm{ct}$ give $x_0$, except with probability $e_0$;
- (iv) a seal is void unless $x_0$ is posted.

Let the adversary mine $\mathrm{sg}$ and pass $\mathrm{ct}$ to nobody. Let $m_0$ be the probability that $\mathrm{sg}$ does not reach the chain on which members release, and $d_0$ the probability that honest parties post $x_0$ from $\mathrm{sg}$, the chain and their keys alone. Then, with no corrupt member, the adversary learns $x_0$ of a void transaction with probability at least $1-m_0-e_0-d_0$.

*Proof.* The strategy is possible by (i). If $\mathrm{sg}$ reaches the chain, the releases appear by (ii), and open $\mathrm{ct}$ by (iii). No honest view holds $\mathrm{ct}$, so $x_0$ is posted with probability $d_0$. Use (iv) and a union bound. ∎

The hypotheses show the ways around this. A ledger can put the ciphertext on chain, or have honest parties acknowledge it before the seal can be mined. It can raise $d_0$ by letting them recover $x_0$ with a key shared earlier, or it can let an unopened seal stand.

Our scheme would constrain such a ledger in several more ways.

- The tag must be the same for every minable version of a transaction, so it cannot cover the fee or other fields that may change.
- A transaction gets no release if its index is already taken, or if its last-level node is already at the cap. With a cap of 63, that many earlier pairs in its node shut a known index out.
- A release on a false digest could open any ciphertext for that slot. So members must read block bodies, unless the header commits to the tags.
- A malicious sender can have a seal mined whose ciphertext opens to nothing useful. A ledger that must exclude this has each sender prove the ciphertext well formed, at a cost on top of our sizes. The ciphertext and its proof then go to every candidate miner, or to the parties who acknowledge the ciphertext.
- Theorem 2 allows at most $n$ target slots, which is nine at our rank, and our sizes are for two. A window that spans two key periods needs a second $c_P$, and lies outside the theorem.

What batch release buys is that a member's message does not grow with the batch. If members can work on each ciphertext, there are smaller options than our 63.1 kB. A sender can encrypt a share to each of ten members under ML-KEM. With a 32-byte share and a 16-byte tag beside each ciphertext, that takes 8.2 kB with ML-KEM-512 and 16.2 kB with ML-KEM-1024. [The timelocks of note 000001](../../../000001-threshold-ml-dsa/ideas/seeds/timelocks.md) work this way, with keys announced for each view, and a release there opens every ciphertext for its view. [Wang et al.](https://eprint.iacr.org/2025/1000) send keys to 1,024 recipients in about 35 kB. [Hwang et al.](https://eprint.iacr.org/2026/1585) give one-round threshold encryption to 32 members in 19 to 44 kB with chosen-plaintext security, and also a chosen-ciphertext secure variant.

### Laconic encryption in a ledger

Here the aim is a *handle*, a short name for an address, which would be its index. The payer's first message then takes 32.6 kB, where an ML-KEM ciphertext takes at most 1.6 kB. A payer who could look up an ordinary key privately, by its index, would keep the short ciphertext.

Someone must also keep the registry. With all $2^{27}$ keys it holds 1.6 TB, and we estimate that rebuilding its $2^{18}$ nodes takes 17.5 core-hours, at the 0.24 s that [a full node takes](../../code/delivery/monomial-tree-laconic-encryption/laconic-time.out) in our prototype. Every registration changes every witness in its registry, and a recipient needs the witness for the digest that the sender used.

A handle is safe to give out only once its registration is final. If a reorganization of the chain empties the index, later payments to it are unreadable, and nothing tells the payer so. If a malicious key then fills the index, its holder reads the payments made from then on, since a ciphertext goes to whichever key the sender's digest has at that index.

Finally, neither scheme suits a *stateless* party, one whose [files are only a cache](../../goals.md#r39) and may be lost or copied. A member holds dealt shares, and must remember the slots in which it has released. A laconic wallet can recover from just its seed and a registry on chain. But if it does not hold that registry it must fetch a witness, which names its index, and the large ciphertext marks the scheme's users in any case.

## H. Parameters

The sets below meet the conditions of the theorems. [A script](../../code/delivery/monomial-tree-laconic-encryption/bounds.py) checks this, and computes the error terms and sizes of this section at the values shown. An even step $\Delta$ in a table stands for the odd number just below it, and sizes include the 32-byte seed of the dither.

At rank $n$, the modulus is the largest prime $q\equiv 1\pmod{512}$ below $2^{4.3n+2}$. This rule keeps the Module-LWE instances about equally hard. By [the core-SVP estimate](../../code/delivery/monomial-tree-laconic-encryption/size.py), their block sizes are 625, 624 and 624 at ranks 9, 10 and 11, against 624 for the LWE instance of ML-DSA-65. The estimate is for the primal attack. It allows as many samples as the theorems give at each rank with $K=1$, up to $39n$, and the block sizes are the same with $2n$.

### Laconic sets

There is a shallow tree and a deep one, each with one registry and with enough registries for registration-based encryption.

| Set | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- |
| Indices $\vert U\vert$ | $2^{27}$ | $2^{27}$ | $2^{261}$ | $2^{261}$ |
| Depth $L$ | 3 | 3 | 29 | 29 |
| Registries $\mathsf{B}$ | 1 | 27 | 1 | 30 |
| Rank $n$ | 9 | 10 | 10 | 11 |
| $\beta_j$ | 927,000 | $4.23\cdot 10^6$ | $8.58\cdot 10^6$ | $3.08\cdot 10^7$ |
| $s_s$ | 7.2 | 13.4 | 7.3 | 13.7 |
| $s_D$ | $4.35\cdot 10^{10}$ | $7.51\cdot 10^{11}$ | $9.4\cdot 10^{11}$ | $2.09\cdot 10^{13}$ |
| $\Delta_0$ | $6.61\cdot 10^8$ | $7.94\cdot 10^9$ | $3.72\cdot 10^9$ | $8.22\cdot 10^{10}$ |
| $\Delta_j$ | 135 | 413 | 95 | 509 |
| $\Delta_D$ | $1.56\cdot 10^{10}$ | $5.11\cdot 10^{12}$ | $3.02\cdot 10^{10}$ | $1.15\cdot 10^{13}$ |
| Failure term $2\delta_1$ | $2^{-128.6}$ | $2^{-128.9}$ | $2^{-128.2}$ | $2^{-128.2}$ |
| Ciphertext, in bytes | 32,589 | 41,202 | 361,289 | 421,840 |

With $K=1$, the last term of Theorem 1(a) is below $2^{-135}$ in every set. The sizes are for a selective index, and allow for neither the factor $|U|$ nor the factor $Q_H$ of Corollary 1. Registration-based encryption adds 4 bytes for the count $t$.

At rank 9 a ring element takes 1,303 bytes before rounding, so a key or a digest takes 11.7 kB. At a full node, a coefficient of the witness has standard deviation about $\beta_j\sqrt{511/6}$. In the first set that is about 25 bits of entropy, so we estimate a typical witness at 7.2 kB per level, or 22 kB in all. In the fourth set we estimate 270 kB, with about three full nodes on the path and the rest nearly empty.

Most of that need not be fetched. Below the last node on its path that has a second child, a recipient computes the nodes from its own key, index and registry number. With $2^{29}$ hashed identities in a registry this usually leaves four levels, or about 41 kB. An attacker can add levels, by registering identities whose indices share a prefix with the recipient's. Each further level costs 512 times as many classical hashes, and $2^{63}$ of them reach level 8. With Grover's search, about $2^{63}$ quantum queries reach level 15. A path of 29 full nodes would take 308 kB.

The fourth set has the scale of the scheme of [Klooß, Lai, Siemer and Swarnakar](https://eprint.iacr.org/2026/717), with $2^{30}$ users and 256-bit identities. Theirs does more: it allows an adaptive index without loss, programs no oracle and carries 256-bit messages. Ours carries 191 bits, and is sized by the failure bound of Theorem 1(b) with its error-correcting code. So the sizes are not like for like, though they show what a wide node is for. They report a ciphertext of 7.0 MB at 128-bit security, with 162 ternary levels, while our 422 kB has 29 levels of 14.2 kB.

Other costs go the other way. Our sender needs 30 digests, which take 521 kB against their 0.34 MB. They report 33 ms for an update, while a path of just three full nodes takes 0.7 to 0.9 s in our prototype. The largest merge builds a registry of $2^{29}$ keys, with [about $1.4\cdot 10^{10}$ nodes](../../code/delivery/monomial-tree-laconic-encryption/bounds.out), nearly all with one child. The sparse digest of Section I takes 0.9 ms per pair for about two steps of Horner's rule, so we estimate 1,700 core-hours for this merge at the speed of rank 9.

### Batch sets

All five sets have rank $n=9$, windows of $\mathsf{w}=2$ slots and $Q=1024$ slots per key. The cap is 63 at the last level and 511 above it.

The bounds on the corrupt parts are $\kappa$ times the tail bounds for one honest part. That is, $C_K$ and $C_p$ are $\kappa$ times the first terms of $B_K$ and $B_p$. For a block of $a$ ring elements in the mask, $C_i$ is $\kappa\sqrt{\mathrm{u}(28a,x_Q+\ln\binom{128}{14})a\varphi}$ times the block's width. So $\kappa=0$ is an honest dealer. The value $\kappa=\sqrt{7}$ admits a sum of seven independent, honestly drawn parts, as from dealers who follow the protocol but leak what they know. And $\kappa=7$ admits any seven parts that each meet the bounds for one, as the certificates of Lemma 13 ensure.

| Set | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| Depth $L$ | 2 | 3 | 4 | 3 | 3 |
| $\kappa$ | 0 | 0 | 0 | $\sqrt{7}$ | 7 |
| $\beta_0$ | 237 | 282 | 331 | 252 | 177 |
| $\beta'$ | 444 | 435 | 436 | 866 | 1,220 |
| $\beta_j$ for $`j<L`$ | $1.16\cdot 10^6$ | $1.41\cdot 10^6$ | $1.63\cdot 10^6$ | $1.44\cdot 10^6$ | $1.86\cdot 10^6$ |
| $\beta_L$ | 525,000 | 754,000 | $1.14\cdot 10^6$ | 743,000 | $2.06\cdot 10^6$ |
| $s_t$ | 6.6 | 6.2 | 5.8 | 7.0 | 8.0 |
| $s_s$ | 7.9 | 7.9 | 8.0 | 7.6 | 6.0 |
| $s_K$ | 5.4 | 5.4 | 5.4 | 6.5 | 7.9 |
| $\tau$ | $2.3\cdot 10^7$ | $2.39\cdot 10^7$ | $2.41\cdot 10^7$ | $7.93\cdot 10^6$ | $5.24\cdot 10^6$ |
| $\tau_2$ | 1,090 | 1,070 | 1,070 | 2,590 | 18,000 |
| $s_P$ | 132,000 | 114,000 | 97,800 | 399,000 | $1.12\cdot 10^6$ |
| $s_D$ | $3.85\cdot 10^{10}$ | $4.37\cdot 10^{10}$ | $4.91\cdot 10^{10}$ | $4.64\cdot 10^{10}$ | $6.22\cdot 10^{10}$ |
| $`\Delta_{A1}`$ | 67 | 57 | 47 | 29 | 5 |
| $`\Delta_{A2}`$ | $1.51\cdot 10^6$ | $1.35\cdot 10^6$ | $1.13\cdot 10^6$ | 126,000 | 2,197 |
| $\Delta_P$ | $1.1\cdot 10^7$ | $8.04\cdot 10^6$ | $6.03\cdot 10^6$ | $8.1\cdot 10^6$ | $3.65\cdot 10^6$ |
| $\Delta_j$ for $`j<L`$ | 89 | 63 | 45 | 55 | 13 |
| $\Delta_L$ | 559 | 337 | 187 | 309 | 35 |
| $\Delta_D$ | $1.72\cdot 10^{10}$ | $1.3\cdot 10^{10}$ | $9.15\cdot 10^9$ | $1.1\cdot 10^{10}$ | $1.06\cdot 10^9$ |
| Ciphertext, in bytes | 52,298 | 63,116 | 74,279 | 65,755 | 73,194 |

Every set meets (C1) to (C4), and has $`2\mathsf{w}\delta_2<2^{-130.1}`$ and $`\varepsilon_1<2^{-129.9}`$. In Theorem 2(a) and (b), the multiples of $\mathrm{Adv}$ are 78 and 40. In each, the remaining terms that do not grow with $Q_H$ add up to less than $2^{-127}$.

In the second set, the three index blocks take 29.3 kB of the 63.1 kB, and the committee's blocks $c_A$ and $c_P$ take 33.3 kB. The public key $P$ takes 211 kB, and each slot's $w_T$ takes 11.7 kB. A member sends 37.8 kB per slot, and stores 39 MB of shares per key period.

## I. What the prototypes show

We wrote [two prototypes](../../code/delivery/monomial-tree-laconic-encryption/) in scalar Rust, to check the algebra and measure the noise. Both test norms in floating point, draw noise by rounding a normal variable, and leave ciphertexts unpacked, so the times below omit packing. The theorems assume exact tests and exact sampling, so they do not cover the prototypes.

The laconic prototype builds the three nodes on one path, for the first laconic set. A node has 1 to 512 children, which are random, equal or zero. The path identity holds in every case, and also with a planted dummy. No salt is ever retried: the largest squared norms are 2.55 and 1.30 times $`p_{v,j}`$ or $`p_{\lambda,j}`$, where the tests allow 3.80 and 2.18. The threshold $q/4$ lies at 7.3 to 8.4 standard deviations of the decryption noise, and no bit comes out wrong, though this prototype omits the BCH code. It draws the dither from a running hash stream and removes it during encryption, so its decryption time omits expanding the seed. The other three laconic sets are computed and not run.

The batch prototype runs Section F at all five sets, with 7 of 10 members. One process deals and plays every member, and it draws the corrupt parts honestly, either seven independent ones or one part seven times. Ciphertexts open in both target slots, on a path of full nodes and in a sparse batch. Here $q/4$ lies at 6.7 to 8.1 standard deviations, and the code never has an error to correct. Ciphertexts to pairs outside the batch do not open.

An honest release has norm 0.45 to 0.87 times $B_z$. Six shares fail the check, as do seven with one altered, and so does the release of another slot. The prototype also tries two of the misuses of our scheme from Section G. With $s$ used twice (Proposition 1), every unreleased message that it tries opens. With four corrupt members, and three honest ones releasing on a second batch in 18 slots (Proposition 2), it recovers $Z$ in every set.

These are the times for [the first laconic set](../../code/delivery/monomial-tree-laconic-encryption/laconic-time.out) and [the second batch set](../../code/delivery/monomial-tree-laconic-encryption/batch-time.out), on one core of a Xeon Platinum 8488C.

| Scheme | Operation | Time |
| --- | --- | --- |
| Laconic | Encrypt | 1.0 ms |
| Laconic | Decrypt, given the witness | 0.5 ms |
| Laconic | Update a path of three nodes with 511 or 512 random children | 0.7 to 0.9 s |
| Batch | Encrypt | 2.1 ms |
| Batch | Compute a share, given $g$ | 0.05 ms |
| Batch | Combine seven shares and check | 0.65 ms |
| Batch | Decrypt, given $g$, $z$ and the witness | 1.3 ms |

A member's real work is the digest. A batch of 7,500 random pairs has about 7,900 nodes, most of them with one child, and even such a node takes [17 ms](../../code/delivery/monomial-tree-laconic-encryption/node_tests.out) to test at all 512 points. The digest then takes 19 ms per pair, against 0.8 ms without node tests.

Fortunately a small node need not visit the points. In both norms $\Vert v(\mu)\Vert\le\sum_i\Vert h_i\Vert$ at every monomial, and likewise for $\lambda$. If these sums pass the tests, so does the node, and the digest is the same. On random nodes, this shortcut reaches as far as 11 children at cap 63, and 30 at cap 511. With it, the digest takes 0.9 ms per pair for 7,500 pairs, and 1.7 ms per pair for 60,000.

## J. Open questions

**Can changing the secret along the path reduce the loss for an adaptive index?** Our reductions guess the whole index at once, because one secret $s$ serves all its blocks. A ciphertext can instead switch to a new secret $s'$ partway down the tree. Take a further public matrix $A$ and a digit base $b'$. Write a value as $x\equiv b'h+l$, with $h$ and $l$ tested to be short, and let it enter the tree as $Ah$. One more block, $sA-b's'+e$, then connects $sAh$ to $s'x$:

```math
sAh=(sA-b's'+e)h+s'(x-l)-eh.
```

With a switch after every few levels, could a reduction guess the index one group of levels at a time, even against quantum queries?

**Can a laconic ciphertext name more than an index?** A leaf could be a key in this switched form plus a hash $H(i,u,\mathrm{tag})$ of its registry number, its index and a tag, such as the user's identity. The hope is that a malicious key, placed at the same index under another tag, would read nothing. Privacy would then not depend on identities having distinct indices, and the tree could be shallower, though an attacker who found an identity with a user's index could still shut that user out. Would a re-encryption check then give chosen-ciphertext security?

**Can a merge keep the nodes that did not change?** If the registry number entered only the root, a merge could keep every subtree whose keys all come from one of the merged registries. Theorem 1 would then fail for arbitrary registries, because two of them could share an exit node, and so a mask. The curator's registries hold disjoint indices, but the reduction would have to plant a value at an exit node without knowing its registry. Do the planted vectors of distinct exit nodes still give independent masks?

**Can masks protect a member who releases on the wrong batch?** Let each member add to its share a further mask that depends on $(T,g)$, so that a quorum's shares on $g$ say nothing of its mask on $g^{\dagger}$. For decoding to work, the masks on one batch must be shares of zero, of degree below $k$. They would enlarge the dealing. [Quorum-blind masks](../signing/quorum-blind-masks.md) do a related job, letting Shamir shares combine only if they were released for the same context.

Two quorums in one slot would still reveal $Z(g^{\dagger}-g)$, but a high threshold rules those out. Take $N=5f+1$ members, with $f$ corrupt, and $k=3f+1$. If each honest member releases once per slot, two quorums would need $4f+2$ honest members, one more than there are. And since $N=k+2f$, unique decoding corrects the $f$ wrong shares whenever all honest members release on one batch. Do the bounds of Theorem 2 carry over to such a committee?

**Does a distributed dealing realize the ideal one?** Beside the certificates of Lemma 13, a dealer must show that its shares match its part, as in the verifiable sharing of [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397). A simulator must also extract the corrupt parts, with up to $k-1$ corrupt members and, for quantum attackers, without rewinding. Can this be done at about the cost of sending the shares?
