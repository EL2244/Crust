# Lattice signatures with rerandomizable keys, unlinkable over many messages

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, authorizes a spend by a signature under a [rerandomized key](../../03-keys.md): the account's curve key plus a random shift. A *device* that holds the seed signs. Its *host*, the untrusted computer that drives it, proves in zero knowledge that the shifted key belongs to the owner of the funds. Between them they show [approval and ownership](../../goals.md#r3), and they can [sign and prove in either order](../../goals.md#r6). A uniform shift hides the account even from an observer with unlimited computation. Can a lattice key do the same?

A shift wide enough to hide a Module-LWE key leaves the signer with a long secret, and every signature must then hide that secret too. The usual rejection sampling would do so at the price of large signatures. Our signer instead answers each challenge bit with a small integer of the same parity, and uses its freedom in choosing that integer to hide the secret under much less noise.

In the resulting scheme, a shifted key signs any number of messages. Key and signature take 7,992 bytes, against 7,219 for ML-DSA-87, which has no shift and whose key includes the 32-byte seed of its own matrix. With true randomness, keys and signatures are statistically unlinkable. Forgery by a classical host reduces, in the random-oracle model, to Module-LWE as in FIPS 204 and to a Module-SIS instance of our own. We specify what the host's proof must show, and assume a proof system that shows it.

## 1. The idea and the results

### Shifting a lattice key

An account's key is $t=f(s)$, where $f(x)=Ax_1+x_2$, the matrix $A$ is shared by all users, and the secret $s$ is short. The host knows $t$ but not $s$. It picks a shift $r$, computes $t+Ar$, and rounds away a remainder $e$. The result is again a key:

```math
rk=t+Ar-e=f(x),\qquad x=(s_1+r,\ s_2-e).
```

The device recomputes $r$ and $e$, and signs with $x$. The host's proof, which we call the *link*, shows that $rk$ came from the owner's key by a bounded shift, without showing that key. It reads neither the message nor the signature.

How wide should $r$ be? If it is as short as $s$, the shift is a Module-LWE sample, and hides the account under that assumption. We prove this for our [twice-shifted key](either-order-under-recursion.md). To hide the account statistically, as a curve does, $r$ needs enough entropy for the leftover hash lemma. Ours has coefficients up to 192, where those of $s$ are at most 2.

With so wide a shift, one can make an ordinary lattice signature with $s$ and then add $cr$, where $c$ is the challenge. Our [shift-after-sign signature](shift-after-sign-signature.md) and [key shift under a standard verifier](stock-verifier-key-shift.md) do this. But the distribution of each signature then depends on $r$, so their privacy proofs cover only one or two messages per shifted key.

The usual rejection step would remove that dependence, by drowning $cx$ in a random *mask*. The mask grows with $\Vert cx\Vert$, and the signature with it. At ML-DSA-87's block sizes, with a free choice of modulus and no loss for rewinding, [we estimate](../../code/keys/rerandomisable-lattice-signatures/alternatives.py) 26 kB with uniform masks and 16 kB with unimodal Gaussian ones.

The bimodal masks of [BLISS](https://eprint.iacr.org/2013/383) and [HAETAE](https://eprint.iacr.org/2023/624) are narrower. Take a challenge of weight 128, with signs chosen as [Ducas](https://eprint.iacr.org/2014/874) does, and our pass rate of one in 2.75. The mask then needs a standard deviation of $\sqrt{128/(2\ln 2.75)}=8.0$ steps along the line described below, where ours needs 1.13. That is [2.8 more bits](../../code/keys/rerandomisable-lattice-signatures/bounds.py) on each coefficient, if all widths scale together, and the longer signature needs a larger modulus and module. Getting down to 8 kB takes a more refined step.

### Answering with a parity

Take a single challenge bit. The signer draws a Gaussian mask $y=(y_0,y')$, in which $y_0$ is one small integer, and commits to $`f(y')-y_0\,rk`$. Since $f(x)=rk$, adding $(1,x)$ to $y$ leaves this value unchanged. So the signer knows a whole line of openings, one for each value of the first coordinate. It answers the bit $c$ by revealing a short point $z$ of that line whose first coordinate $z_0$ has parity $c$. Anyone who could give both an even and an odd answer could subtract them, and would hold a short preimage of an odd multiple of $rk$.

The direction of the line is the secret, so $z$ must not betray it. Suppose that no parity were required, and that the signer simply redrew its point from the Gaussian restricted to the line. The result would be distributed exactly as $y$ was, whatever the direction. Requiring a parity lets the direction show only because the even and odd points of a line have unequal mass. But the masses are nearly equal, even for a narrow Gaussian. At a standard deviation of 1.13 steps along the line, the even points hold between 49.8% and 50.2%, wherever the center falls. The signer cancels this bias by failing about four times in a thousand, and more often when it is asked for the lighter class.

For a challenge of 256 bits, $y_0$ becomes a polynomial with 256 coefficients, and the directions are the 256 rotations $X^i(1,x)$. The signer takes one such step along each in turn, which we call a *sweep*. The failures accumulate, so that about one sweep in 2.7 survives. But the mask is only as wide as each step needs: its coefficients have standard deviation below $1.64\Vert x\Vert$, with no factor $\Vert c\Vert$.

A small device does not have to get these probabilities right at every step. It works from 32-bit tables, and records the probabilities that it actually used. One high-precision rejection at the end, the *exact test*, then cancels the errors of all the tables at once.

### What we prove

**Unlinkability** (Theorem 5). An observer with unlimited computation holds every secret key, and tries to tell which accounts are behind the shifted keys that it sees. Say that there are $2^{30}$ account keys, and that it sees $2^{64}$ shifted keys and asks for $2^{64}$ signatures. If shifts and masks use true randomness, its advantage, averaged over the keys, is at most $2^{-75}$. This holds for all but a fraction $2^{-128}$ of the shared parameters.

In practice the randomness is expanded from short secrets, which an unlimited observer can search. With secrets of 64 bytes and the expanding hashes as random oracles, this adds a term that is $2^{-90}$ at $2^{128}$ quantum queries (Theorem 5′). Both figures cover keys and signatures from a device that is not reset or cloned. Whatever the links or the messages reveal comes on top.

**Unforgeability** (Theorem 9). The natural forger is the host. It chooses shifts and messages, can reset or clone the device, and may learn other users' seeds. Suppose that it signs a message that an account's device never tried to sign, under a key that it can link to that account. Subtracting $z_0$ times the shift turns this into a longer signature under the account's own key. Rewinding the host to get two of these, or *forking*, gives a Module-SIS solution.

The theorem is argued on paper, *given witnesses*: it takes the link's witness as handed over. It covers classical attackers in the random-oracle model, and also uses Module-LWE, collision resistance and a PRF. Appendix A gives a quantum bound for one of its terms, under further assumptions, for a host that opens no seed and makes fewer than about $2^{123}$ queries.

The reduction is not tight. Forking loses a square root. The Module-LWE and PRF terms grow with the number of keys, and the Module-SIS terms with the number of seeds that the host learns. Theorem 10 moves that last loss onto a search Module-LWE instance of our own, by modeling more hashes as random oracles. So we give the reduction and the sizes of its instances, rather than a number of bits. Section 7 illustrates what the bounds give under one model of the solvers.

Because the reduction multiplies the host's shift by $z_0$, the link puts a cap on the shift's Euclidean norm. Our Module-SIS instance then has norm $0.278q$, for ML-DSA's modulus $q$. That gives block size 909 by the core-SVP estimate, the same as for ML-DSA-87 (Section 7).

### What it costs

The closest alternative is our [one-message signer](../signing/device-shift-signer.md), which shifts a signature of ML-DSA-87's sizes after making it. Like this scheme, it is statistically unlinkable if the randomness that it derives by hashing is replaced by uniform bits, and the hashing adds a term in the observer's queries.

| | This scheme | One-message signer | ML-DSA-87 |
|-|-|-|-|
| Messages per key | any number | one | any number |
| Key and signature | 7,992 bytes | 7,232 bytes | 7,219 bytes, 32 of them the matrix's seed |
| Matrix | shared | shared | one per key |
| Signing | needs fresh randomness | must be deterministic | either |
| Masks | Gaussian | uniform, at half width | uniform |
| Verifier | our own | ML-DSA's equation, with other bounds | standard |
| Forgery rests on Module-LWE and | our Module-SIS instance, by forking | SelfTargetMSIS at ML-DSA-87's sizes, without rewinding | SelfTargetMSIS |
| Lattice part of the link's witness | 65 kbit | 77 kbit | no link |

The final row totals the bits in the key's high part, in the shift and in the remainder. Per coefficient these are 17, 9 and 10 bits for this scheme, and 12, 13 and 14 on the one-message signer's larger module.

The columns are not proved secure at a common level. The one-message signer's reduction covers quantum attackers, and leads to the problems behind ML-DSA rather than to ML-DSA itself. It too has losses for the numbers of keys and of seeds that the host learns.

This scheme is the slower of our two. On an emulated Cortex-M4, [our firmware](../../code/keys/rerandomisable-lattice-signatures/device) signs in 35 million cycles on average if it computes its successful attempt twice as a check against faults, and in 52 million if it runs every attempt twice. [The one-message signer's firmware](../../code/shared/shifted-key-device) takes 17 million with every attempt run twice. Faults can still reveal our signer's key (Section 8). It must also run in fixed time, and both host and device need fresh randomness.

The link is a further cost. We assume that it is extractable, hiding and *exact*, meaning that it proves its norm bounds with no slack. [A hash-based link](../../code/keys/either-order-signing/link) for two keys takes 37 kB, and the page on [signing and proving in either order](either-order-signing.md) places it in a payment.

### Where the pieces come from

[Gärtner](https://eprint.iacr.org/2024/2052) makes compact signatures by sweeping over the vectors $X^is$, with a rejection step whose output distribution is exact. Under our wide shift, [we estimate](../../code/keys/rerandomisable-lattice-signatures/alternatives.py) that this step would give 8.3 kB, close to our 8.0. Our sweep is a pass of sequential Gibbs sampling, which [Wang and Ling](https://eprint.iacr.org/2019/660) discuss for lattice Gaussians, and the weight in the exact test is that of sequential Monte Carlo. The signer has the same outline as our [lattice proof with field challenges](../commitments/field-challenge-stateless-balance.md), which resamples in the coset of the challenge with Klein's sampler. What lets the sweep run on 32-bit tables is a one-sided bound: its output distribution never exceeds the target (Theorem 1).

[Alkeilani Alkadri et al.](https://eprint.iacr.org/2020/1149) rerandomize lattice keys by narrow shifts, and point out in their footnote 6 that wider secrets would hide the key statistically. Our Theorem 4 gives a leftover hash lemma for that purpose at ML-DSA's modulus, for shifts that must also pass norm tests. The forgery proof adapts the multi-user reduction of [Kiltz, Masny and Pan](https://eprint.iacr.org/2016/191), which is what keeps the number of keys out of its Module-SIS terms. Section 9 covers other related work.

## 2. Definitions

### The ring and the problems

Let $R=\mathbb{Z}[X]/(X^n+1)$ with $n$ a power of two, and let $q\equiv 1\pmod{2n}$ be prime. Then $`R_q\cong\mathbb{F}_q^n`$, and we call the $n$ factors *slots*. For a set $S$ of slots, $I_S\subseteq R$ is the ideal of elements that vanish on $S$. It has index $q^{|S|}$.

We write $\Vert\cdot\Vert$ for the Euclidean norm of the coefficients, and $`a^{*}=a(1/X)`$. The spectral norm $`\Vert a\Vert_{sp}=\max_{\zeta^n=-1}|a(\zeta)|`$ bounds how far multiplication by $a$ can stretch a vector: $`\Vert ax\Vert\le\Vert a\Vert_{sp}\Vert x\Vert`$, and in particular $`\Vert a\Vert\le\Vert a\Vert_{sp}`$.

The centered interval of width $N$ is $\mathcal{B}(N)=[-N/2,N/2)\cap\mathbb{Z}$. For $\gamma W=q-1$, a residue $u$ has the high part $\mathrm{Hi}(u)=\lfloor(u+\gamma/2)/\gamma\rfloor\bmod W$ and the low part $`\mathrm{Lo}(u)=u-\gamma\,\mathrm{Hi}(u)`$, centered. Two distributions are *within* $d$ if their statistical distance is at most $d$.

The problem $`\mathsf{MLWE}_{k,\ell,\eta}`$ is to tell $(A,As_1+s_2)$ from uniform, for uniform $A\in R_q^{k\times\ell}$ and $s$ with coefficients uniform on $[-\eta,\eta]$. Its *search* form asks for $s$. The problem $`\mathsf{MSIS}_{k,m,\beta}`$ is to find $a\ne 0$ with $`[M\,|\,I]a=0`$ and $\Vert a\Vert\le\beta$, for uniform $M\in R_q^{k\times m}$.

### The algorithms

- $\mathsf{KeyGen}$ derives from a seed and an index a secret $s$, an account key $t$, and a binding commitment $ak$ to the high part of $t$.
- $\mathsf{Rand}(t,\mathrm{ob};\theta)$ is run by the host on a uniform 64-byte string $\theta$, for the *object* $\mathrm{ob}$ that is being spent, such as a note (a coin). It gives $t_1$, the rounded form in which the shifted key is published. Except with a small probability $`e_{\mathrm{cap}}`$ (Section 4), it also gives a witness for the link's relation $\mathcal{L}(ak,t_1)$.
- $\mathsf{Sign}(s,\mathrm{ob},\theta,M)$ is run by the device. It gives a signature $sig$ on the message $M$, with challenges from a hash $H$.
- $\mathsf{Ver}(t_1,M,sig)$ checks the signature.

Both $\mathsf{Rand}$ and $\mathsf{Sign}$ loop until they succeed. An attempt of $\mathsf{Rand}$ is a *try*, and an attempt of $\mathsf{Sign}$ is a *trial*.

As specified, the scheme uses *seeded randomness*. The shift is expanded from $\theta$ and a *context*, which names the key and the object. The trials' randomness is hashed from, among other things, a secret key $K_0$, a digest of the device's firmware and a fresh value $\text{rnd}$ (Section 4). With *true randomness*, each try and each trial instead gets independent uniform bits, and $\mathsf{Sign}$ is given the shift $r$ that $\mathsf{Rand}$ used.

### The unlinkability game

**Game U.** The game has a secret bit $b$. An observer with unlimited computation holds the parameters, the whole table of $H$, and all secret keys, with their seeds, their $K_0$ and the openings of $ak$. It sees none of the randomness of $\mathsf{Rand}$ or $\mathsf{Sign}$, and cannot reset or clone a device. Up to $q_c$ times, it names two keys $(i_0,i_1)$ and an object. It receives a $t_1$ made from key $i_b$, with the number of tries. At any time it may ask for a signature on any $M$ under any $t_1$ that it has received, and it sees the number of trials too. For the context, $\mathsf{Sign}$ is handed the object that was fixed at $\mathsf{Rand}$, and the device supplies the key's name itself. Finally the observer guesses $b$.

The game may also show links. The observer then names a set of commitments that includes those of both keys, and the link proves only that $\mathcal{L}(ak,t_1)$ holds for some $ak$ in the set. Links use true randomness of their own. We measure their hiding in either of two ways, and leave both errors as parameters.

- $`e_{wi}`$ bounds the distance between links made from any two witnesses for the same $t_1$ and set, for every fixed hash table.
- $`e_{zk}`$ is for a link whose random oracle $H'$ is separate from all other hashes. It bounds the distance from an efficient simulator that gets only $t_1$ and the set, and may program $H'$. The bound is for every adaptively chosen witness, and for $`q_{H'}`$ queries to $H'$ in all, those of simulators included.

### The forgery game

**Game E.** The parameters are uniform, and keys come from $\mathsf{KeyGen}$ on independent uniform seeds. The host may name a key $i$ at any time, and gets $t_i$ and the opening of $ak_i$. It may *open* a seed, which means that it learns the seed. It may call $`\mathsf{Sign}_i`$ on any $\theta$, object and $M$, may choose all of $\text{rnd}$, and may reset and clone devices. A trial that begins logs $(i,M)$ and is completed at once, and its query to $H$ is counted. The host sees nothing inside a trial, only its output or that there is none.

The host wins with a triple $`(t_1,M^{*},sig^{*})`$ that verifies and a witness for $\mathcal{L}(ak_i,t_1)$, if the seed of $i$ is unopened and $`(i,M^{*})`$ is not logged. All our bounds also hold if the log records $(i,t_1,M)$.

The signature here is *in the clear*: the verifier reads it, rather than a proof about it. The game does not cover a leak of one $s_i$ or $K_0$ without its seed.

In the bounds, $N'$ counts every key that can be named, that is, seeds times indices. The time $T$ is that of the whole game: the host, the devices or their simulator, the keys, the tables of the oracles and the test of the host's output. Distinguishers run in time about $T$, and solvers that rewind in about $2T$. The error $`e_{cr}`$ bounds collisions in $ak$, in the message digest $\mu$, in the hashes that derive randomness, in firmware digests and in key names. The error $`e_{prf}`$ bounds the effect of replacing one seed's outputs by uniform bits.

### What a protocol must add

Neither game covers the device's check on the spent object. For the signature to authorize a spend privately, the surrounding protocol must ensure four things.

1. $M$ names the one object that is spent, and the device recomputes that name.
2. The link and the signature are checked against the same $t_1$.
3. The link ties $ak$ to that object's owner.
4. The name in $M$ is itself unlinkable, even given the seeds.

The first and the last are compatible only if the name depends on an input that the observer lacks.

## 3. A sweep sampler for cosets

The sampler needs nothing of the ring, so we state it for any lattice. Its task is to move a Gaussian point along secret directions until its first $\lambda$ coordinates have prescribed parities, and to leave no trace of the directions.

Let $Y=\mathbb{Z}^{\lambda}\times Y'$ be a lattice with a positive definite form $\langle\cdot,\cdot\rangle$, and write $y_0\in\mathbb{Z}^{\lambda}$ for the first block of $y$. Put $\rho(y)=e^{-\langle y,y\rangle/2}$, and let $D=\rho/\rho(Y)$ be the discrete Gaussian. The directions $`v_1,\ldots,v_{\lambda}\in Y`$ have the unit vectors as their first blocks, and all have $\langle v_i,v_i\rangle=V\le V_0$. The challenge is any function $`c:Y\to\{0,1\}^{\lambda}`$ with $c(y+v_i)=c(y)$ for every $i$. Starting from $y$, we want a point $z\in y+\sum\mathbb{Z}v_i$ with $z_0\equiv c(y)\pmod 2$, and with the entries of $z_0$ in a finite set $J\subset\mathbb{Z}$.

A *line* in direction $i$ is a set $y+\mathbb{Z}v_i$. It has a unique point $o$ with $`o_{0,i}=0`$. With $a=\langle o,v_i\rangle$, the mass $\rho(o+jv_i)$ of its $j$-th point is proportional to

```math
g(j)=e^{-V(j+a/V)^2/2}.
```

The integral of $g$ is $E=\sqrt{2\pi/V}$. By Poisson summation, the even and the odd $j$ each get at most a little more than half of that:

```math
\sum_{j\text{ of one parity}}g(j)\le\frac{E(1+\varepsilon_0)}{2},\qquad\varepsilon_0=2\sum_{u\ge 1}e^{-\pi^2u^2/(2V_0)}.
```

The sampler works from three kinds of table. They may be crude approximations, provided that their entries are known exactly and obey one-sided bounds. Fix $\varepsilon\ge\varepsilon_0$, $\eta_K\ge 0$ and $\nu_0\ge 1$.

- The *mask* comes from a distribution $\varpi$ on $Y$, with $D\le\nu_0\varpi$ on its support.
- The *forward step* has, for each $(a,V)$, weights $h(j)\ge 2g(j)/((1+\varepsilon)E)$ for $j\in J$. They sum to at most 1 on each parity class.
- The *backward step* has, for each $(a,V)$, a distribution $K$ on $\mathbb{Z}$ with $K(j)\le(1+\eta_K)g(j)/E$. It is evaluated but never sampled.

The backward step is there to make the final test computable. Ordinary rejection sampling would need the probability of arriving at $z$, which is a sum over all starting points. So we compare paths instead. Imagine drawing $z$ from the distribution that we want, and undoing the sweep by choosing each earlier coordinate from $K$. The probability of any one path is a simple product, both forward and backward, and the test uses their ratio.

**Trial.**

1. Draw $y\sim\varpi$, and put $c=c(y)$ and $y^0=y$.
2. For $i=1,\ldots,\lambda$, let $`j=y^{i-1}_{0,i}`$, and take the tables of the line through $y^{i-1}$ in direction $i$. Draw $j'\in J$ with $j'\equiv c_i\pmod 2$, each with probability $h(j')$, and fail with the remaining probability. Put $y^i=y^{i-1}+(j'-j)v_i$, and record $K(j)$ and $h(j')$.
3. Put $z=y^{\lambda}$. Pass with probability $w/W_0$, or with a probability that is lower by at most $\eta_s$, where

```math
w=\frac{D(z)\prod K(j)}{\varpi(y)\prod h(j')},\qquad W_0=\nu_0\Big(\frac{(1+\eta_K)(1+\varepsilon)}{2}\Big)^{\lambda}.
```

The theorem says that a trial's output lies under a target that does not mention the directions, and it bounds how much of the target is missed. Square brackets denote 1 if the condition holds and 0 otherwise.

**Theorem 1 (the sweep).** Let $m(z)$ be the probability that a trial passes with $z$. Then

```math
m(z)\le\mathcal{T}(z):=D(z)\,[z_0\in J^{\lambda}]\,[z_0\equiv c(z)]/W_0
```

for every $z$, and

```math
\sum_z\big(\mathcal{T}(z)-m(z)\big)\le d:=D(Y\setminus\operatorname{supp}\varpi)+\eta_s.
```

*Proof.* The function $c$ is constant on a path $y^0,\ldots,y^{\lambda}=z$, and only step $i$ changes the coordinate $`y_{0,i}`$. Give the path the backward mass

```math
\tau=W_0\mathcal{T}(z)\prod_iK_i(y^{i-1}),
```

where $K_i$ is read on the line through $y^i$ in direction $i$. Each $K_i$ is a distribution on its line, so $\tau$ sums to $W_0\mathcal{T}(z)$ over the paths that end at $z$.

A path with $\tau>0$ that starts in the support of $\varpi$ is proposed with probability $p=\varpi(y^0)\prod h>0$, and $\tau/p=w$. At each step the bounds on the tables give

```math
\frac{K(j)}{h(j')}\le\frac{(1+\eta_K)(1+\varepsilon)}{2}\cdot\frac{\rho(y^{i-1})}{\rho(y^i)}.
```

The product telescopes, and with $D\le\nu_0\varpi$ it gives $w\le W_0$. So the path passes with mass $\tau/W_0$, less the error of the test. Summing over paths gives $m\le\mathcal{T}$.

The test loses at most $\eta_s$ in all. The rest of the missing mass is on paths that start outside the support, and to bound it we show that the backward process stays under a Gaussian. Let $\tau_i$ be the marginal of $y^i$ under $\tau$, and let $P_i(y)$ say that the first $i$ coordinates of $y_0$ have the parities $c(y)$. Then $`\tau_i\le C_iD\,[P_i]`$ holds at $i=\lambda$ with $`C_{\lambda}=1`$. If it holds at $i$, then

```math
\tau_{i-1}(y)=K_i(y)\sum_{\text{line}}\tau_i\le C_i\,\frac{(1+\eta_K)(1+\varepsilon)}{2}\,D(y)\,[P_{i-1}(y)],
```

because the sum runs over one parity class, and the earlier parities are constant on the line. Hence $\tau_0\le W_0D$, and the paths that start outside the support account for at most $D(Y\setminus\operatorname{supp}\varpi)$ of $\mathcal{T}$. $\square$

*Remarks.*

- (a) The target $\mathcal{T}$ depends on the function $c$, but not on the $v_i$.
- (b) If $c$ is uniform and independent of $y$, averaging over it gives $m\le p_0D(\cdot\mid J)$. Here $D(\cdot\mid J)$ is $D$ conditioned on $z_0\in J^{\lambda}$, and $p_0=2^{-\lambda}D[z_0\in J^{\lambda}]/W_0$. A trial then passes with probability at least $p_0-d$. With accurate tables and a wide $J$, we have $p_0\approx(1+\varepsilon)^{-\lambda}$, which is $1/2.7$ at $V_0=0.79$ and $\lambda=256$.
- (c) Errors in the entries of $K$, $h$ and $\varpi$ that respect the bounds cost only acceptance rate, since $d$ depends on the tables only through the support of $\varpi$. The inner products $a$ must be exact, however, since $K$ has to be a function of the line.
- (d) The signer may fail on any set of starting points, and the mass of that set under $D$ adds to $d$.
- (e) The theorem says nothing of the step at which a trial fails, so a signer must not reveal it.

## 4. The scheme

All users share a uniform $(A,b_0)\in R_q^{k\times(\ell+1)}$, which has no trapdoor. The extra column $b_0$ is an offset on the keys, and the proof of Theorem 4 uses it. There are four widths: $N$ for the shift, an even $\delta$ for rounding the shifted key, $\delta_h$ for rounding the account key, and $\gamma$ for rounding the signer's commitment. Section 7 gives all the values, among them $n=256$, $(k,\ell)=(6,10)$, $N=384$ and $\delta=512$.

The sampler runs with $\lambda=n$ on $Y=R\times R^{\ell}\times R^k$. Its Gaussian has width $\sigma_0$ on the first block and $\sigma$ on the others:

```math
\langle y,y'\rangle=\frac{y_0\cdot y'_0}{\sigma_0^2}+\frac{y_1\cdot y'_1+y_2\cdot y'_2}{\sigma^2}.
```

The mask distribution $\varpi$ has independent coefficients. The challenge hash $H(\mu,w_1)$ outputs $n$ bits. Further hashes $`F_{sr}`$, $`F_{sa}`$ and $`F_{co}`$, together written $`F_{\bullet}`$, derive the randomness. They have 512-bit outputs, are separate from $H$, and are never evaluated inside a proof.

**KeyGen.** From the seed and index, derive a 64-byte key $K_0$, and $s=(s_1,s_2)$ with coefficients uniform on $[-\eta,\eta]$. So $\Vert s\Vert\le B_s=\eta\sqrt{(\ell+k)n}$. Put

```math
t=f(s)+b_0=\delta_ht_{hi}+t_{lo},
```

with the coefficients of $`t_{lo}`$ in $\mathcal{B}(\delta_h)$, and let $ak$ commit to $`t_{hi}`$.

**Rand.** Derive $`sr=F_{sr}(\theta,\text{context})`$, where the context names the key and the spent object. Expand $sr$ to a shift $r$, uniform on $\mathcal{B}(N)^{\ell n}$. Write

```math
t+Ar=\delta t_1+e,
```

with $e\in\mathcal{B}(\delta)$ and $`0\le t_1<\lfloor q/\delta\rfloor`$ in each coefficient. Try again with a new $\theta$ unless this is possible and two norm tests, together called $\mathsf{ok}$, both hold:

```math
\mathsf{ok}_1(r):\ \Vert r\Vert^2\in[R_1^{-},R_1^{+}],\qquad\mathsf{ok}_2(e):\ \Vert 2e+1\Vert^2\in[R_2^{-},R_2^{+}].
```

The shifted key is $rk:=\delta t_1-b_0$, and $rk=f(x)$ for $`x=(s_1+r,\,s_2-e)`$.

The tests keep the length of $x$ in the range that the sampler's tables serve, without reading $s$. They give $R^{-}\le\Vert(r,e)\Vert\le R^{+}$, where $(R^{\pm})^2=R_1^{\pm}+(\sqrt{R_2^{\pm}}\pm\sqrt{kn})^2/4$. In the second test, 1 is added to every coefficient, which makes the range of $2e+1$ symmetric about zero.

**The link** $\mathcal{L}(ak,t_1)$. A witness is a triple $`(t_{hi},r,e')`$ such that:

- $ak$ opens to $`t_{hi}`$;
- $`\delta t_1+e'=\delta_ht_{hi}+Ar`$;
- $`\Vert(r,e')\Vert_{\infty}\le\max(N,\delta+\delta_h)/2`$;
- $`\Vert(r,e')\Vert\le R_{\mathrm{cap}}`$, for a fixed $`R_{\mathrm{cap}}\ge R^{+}`$. This is the *cap*.

Both the range and the cap must be checked exactly, and a verifier must accept no link that lacks the cap (Section 7).

An honest host takes $`e'=e-t_{lo}`$. On rare occasions this witness exceeds the cap, and the host then shows no link. Let $`e_{\mathrm{cap}}`$ be the probability that a try passes and its witness exceeds the cap, divided by the probability that a try passes, each averaged over $(A,b_0)$. At our parameters, $`e_{\mathrm{cap}}<2^{-441}`$.

**Sign.** Recompute $s$, $t$, $r$, $t_1$ and $e$, and refuse unless $\mathsf{ok}$ holds. Compute the 64-byte digest $\mu=\mathrm{hash}(t_1,M)$. Put $\tilde{x}=(1,x_1,x_2)$ and $`\Phi(y)=f(y_1,y_2)-y_0\,rk`$. Run at most $L$ trials of Section 3, with

```math
v_i=X^i\tilde{x}\quad(0\le i<n),\qquad c(y)=H(\mu,\mathrm{Hi}\,\Phi(y)).
```

These choices satisfy the sampler's conditions. First, $\Phi(v_i)=0$. Second, the bound $R^{-}-B_s\le\Vert x\Vert\le R^{+}+B_s$ confines $V=\sigma_0^{-2}+\Vert x\Vert^2/\sigma^2$ to a fixed window with upper end $V_0$. The tables need to respect their bounds on that window alone.

When a trial passes, replace $z_2$ by a short hint that lets the verifier recover the rounded commitment without it, and compute the remainder $u$ that the verifier will see in its place:

```math
\text{hint}=\mathrm{Hi}\,\Phi(z)-\mathrm{Hi}(\Phi(z)-z_2),\qquad u=z_2-\mathrm{Lo}\,\Phi(z).
```

Output $(z_0,z_1,\text{hint})$ if $(z_0,z_1,u)$ passes the verifier's tests below and the encoding fits a fixed length, and otherwise go on to the next trial. No challenge is sent, since $z_0\bmod 2$ is the challenge. About one trial in four is output, so at $L=512$ we estimate the probability of no output at about $2^{-212}$.

The randomness of each trial is expanded from the trial's index and

```math
F_{co}(K_0,\text{build},F_{sa}(sr),\mu,\text{rnd}).
```

Here $\text{build}$ is a digest of the device's firmware, since two firmwares must not share randomness, and $\text{rnd}$ holds 32 bytes from the device's own generator. Section 8 explains why those bytes must be fresh.

**Ver.** Decode canonically, with each hint in a fixed range of at most $W$ values, and check that $t_1$ is in range. Compute $\mu=\mathrm{hash}(t_1,M)$ and $`w_1=\mathrm{Hi}(Az_1-z_0\,rk)+\text{hint}\bmod W`$. Let $u$ be the centered solution of

```math
Az_1+u-z_0(\delta t_1-b_0)=\gamma w_1.\qquad(1)
```

Accept if all of these hold:

- $z_0\in J^n$ and $z_0\equiv H(\mu,w_1)\pmod 2$;
- $\Vert(z_1,u)\Vert\le B$, and the coefficients of $z_1$ and $u$ lie in fixed ranges;
- $z_0$ passes $\mathsf{Sp}$, a test given in Section 7 that implies $`\Vert z_0\Vert_{sp}\le T_0`$.

An honest output verifies. The sweep keeps $\Phi(z)=\Phi(y)$, so $w_1$ is the value that the signer hashed. And since the range of $u$ is below $q/2$, the verifier finds the same $`u=z_2-\mathrm{Lo}\,\Phi(z)`$ that the signer tested.

Our verifier must compute $\mu$ itself, because $\mu$ is what binds the key. A small change in $t_1$ changes $u$ only a little, so a verifier that was handed $\mu$ could be made to accept under neighboring keys.

**One parameter set.** Every $`F_{\bullet}`$, the digest $\mu$ and the derivation of keys also read a digest of the parameter set, including $(A,b_0)$, $W_0$, $L$ and the coding tables. Otherwise one $s$ could be used under three matrices, and linear algebra would recover it. The commitment $ak$ and the cap $`R_{\mathrm{cap}}`$ are not bound in this way, so one $ak$ could be linked under any accepted parameter set with the same $k$ and $\delta_h$. All our theorems assume that only one set is accepted.

**A matrix from a seed.** The theorems take $(A,b_0)$ to be uniform, and chosen by no party to the games. [Our code](../../code/shared/shifted-keys) expands it from a fixed 32-byte seed. To cover this, model the expansion as a random oracle on a domain of its own. If the seed is fixed beforehand, a forgery reduction programs $(A,b_0)$ at the start, at no loss. If a classical forger picks the seed from several that it has tried, the reduction guesses which, and the bounds of Section 6 are multiplied by their number. In either case one very costly lattice reduction of the shared matrix serves against every key, as [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) point out for any shared matrix.

Privacy needs no guess. Sum the second moments in the proof of Theorem 4, and the term in $e_{\mathrm{cap}}$ of Theorem 5, over the seeds as well as the keys. At the worst of $1/\varsigma$ seeds, the $e_U$ of Theorem 4 then bounds the mean over the keys and the expansion's oracle. So in that mean the $2^{-75}$ of Section 1 covers the worst of $2^{128}$ seeds, and the worst of all $2^{256}$ seeds [gives](../../code/keys/rerandomisable-lattice-signatures/bounds.py) $2^{-11}$.

**Computing the sweep.** The steps never have to touch the long vector $y$. Every inner product that they need is a coefficient of one of two ring elements,

```math
G=\frac{y_0}{\sigma_0^2}+\frac{x^{*}y}{\sigma^2},\qquad\Gamma=\frac{1}{\sigma_0^2}+\frac{x^{*}x}{\sigma^2},
```

where $`x^{*}y`$ sums over the components of $(y_1,y_2)$. We have $\langle y,v_i\rangle=G_i$. A move by $jv_i$ adds $jX^i\Gamma$ to $G$, and adds $2jG_i+j^2V$ to $\langle y,y\rangle$.

## 5. Unlinkability

With true randomness, Theorem 1 ensures that signatures reveal almost nothing beyond the shifted key. It remains to show that the shifted key reveals almost nothing of the account.

Over a field this would be the leftover hash lemma: for $r\ne r'$ the difference $A(r-r')$ is uniform, so two shifts rarely collide. Two things stand in the way. First, $R_q$ is a product of fields, and if $r-r'$ vanishes on a set $S$ of slots, then $A(r-r')$ is uniform only on $I_S^k$. Second, $\mathsf{Rand}$ keeps only the shifts and remainders that pass its norm tests, so their coefficients are no longer independent.

The first obstacle is mild because a short element cannot vanish on many slots, and seldom vanishes on any. Two lemmas make this precise. In them, and in the sums that follow, $s=|S|$ counts slots.

**Lemma 2 (ideals).** A nonzero $v\in I_S$ has $\Vert v\Vert\ge q^{s/n}$. The characters of $R/I_S$ are the maps $\chi_y(a)=e^{2\pi i\sum_jy_ja_j/q}$ for $y$ in an $`\mathbb{F}_q`$-space $C_S$. A nonzero $y\in C_S$ has $`\sum_j\Vert y_j/q\Vert_{\mathbb{Z}}^2\ge q^{-2s/n}`$, where $`\Vert\cdot\Vert_{\mathbb{Z}}`$ is the distance to the nearest integer.

*Proof.* The algebraic norm of $v$ is a nonzero multiple of $q^s$. And $\Vert v\Vert^2$ is the arithmetic mean of the $|v(\zeta)|^2$, which is at least their geometric mean. For $y\in C_S$, the centered lift of $`y^{*}`$ lies in the ideal of the other $n-s$ slots, so the first claim applies to it. $\square$

**Lemma 3 (collisions).** Let $`\mathrm{col}(N,s)=\max_{|S|=s}\Pr[a-a'\in I_S]`$, for $a$ and $a'$ uniform on $\mathcal{B}(N)^n$, and put $\xi=q^{s/n}$. Then $\mathrm{col}(N,s)$ is at most each of the following.

- (a) $q^{-s}(1+q^se^{-b\pi^2/\xi^2})$, if $2^b$ divides $N$.
- (b) $`10\,q^{-s}(1+2p/N)^n`$, where $`p=\xi\,\omega_n^{-1/n}\sqrt{\frac{2}{3}\ln(20n/9)}`$ and $\omega_n$ is the volume of the unit ball. At $n=256$, $`p<8.07\,\xi`$.
- (c) $(1/N+\sqrt{n}/\xi)^n$.

At our parameters, (a) is the best bound for a few slots, (c) for many, and (b) in between.

*Proof.* (a) Let $D_N$ be the Fourier transform of the uniform distribution on $\mathcal{B}(N)$. Then $`q^s\Pr[a-a'\in I_S]=\sum_{y\in C_S}\prod_i|D_N(y_i/q)|^2`$, and

```math
|D_N(x)|=\Big|\frac{\sin N\pi x}{N\sin\pi x}\Big|\le\prod_{j<b}|\cos 2^j\pi x|\le\prod_{j<b}e^{-\pi^2\Vert 2^jx\Vert_{\mathbb{Z}}^2/2}.
```

For nonzero $y$, apply Lemma 2 to each $2^jy$.

For (b) and (c), we bound how many points of one coset of $I_S$ lie in the box.

(b) Minkowski's theorem gives a nonzero $u\in I_S$ with $\Vert u\Vert\le 2\xi\omega_n^{-1/n}$. The cell $u\cdot[-\frac{1}{2},\frac{1}{2})^n$ covers $\mathbb{R}^n/I_S$ evenly. Since $\sinh(x)/x\le e^{x^2/6}$, each coordinate of a random point in the cell is subgaussian with variance proxy $\Vert u\Vert^2/12$. By Chernoff's bound, at least a tenth of the cell therefore has sup norm at most $p$. Translate that part by the coset's points in the box. The translates lie in a cube of side $N+2p$, and comparing volumes gives the bound.

(c) By Lemma 2, a cube of side below $\xi/\sqrt{n}$ holds at most one point of the coset. $\square$

If a difference vanishes anywhere, it most likely does so on just one slot. That case needs a finer argument, which uses the random signs of $2e+1$. For it, let $\varphi(y)$ be the mean of $|\cos(2\pi my/q)|$ over odd $m$ with $`0<m<\delta`$, and put

```math
\Psi=\sum_{0\ne y\in C_{\{j\}}}\prod_i\varphi(y_i)^2.
```

This sum is the same for every slot $j$, and has only $q-1$ terms, so we can compute it. The quantity that controls the theorem is

```math
\mathcal{X}=\frac{q^{kn}}{N^{\ell n}\delta^{kn}}+n\,\mathrm{col}(N,1)^{\ell}\big((1+\Psi)^k-1\big)+\sum_{s=2}^{s_{\mathrm{max}}}\binom{n}{s}\mathrm{col}(N,s)^{\ell}\big(q^s\mathrm{col}(\delta,s)\big)^k,
```

where $`s_{\mathrm{max}}=\lfloor n\log_q(\sqrt{n}(N-1))\rfloor`$. The first term is the usual condition on entropy: there must be many more shifts $r$ than possible values of $t_1$. The second is for differences that vanish on one slot, and the sum is for the rest. At our parameters the second term is below $2^{-529}$. Bounded in the same way as the later terms, it would be about $2^{-222}$, and would swamp all the others (Section 7).

Finally, let $`p_{ok}=\Pr[\mathsf{ok}_1]\Pr[\mathsf{ok}_2]`$, for uniform $r$ and $e$.

**Theorem 4 (keys).** Take $N'$ secret keys, not necessarily short, with any joint distribution that is independent of $(A,b_0)$. Let $\mathsf{Rand}$ use true randomness. There is a fixed distribution of $(t_1,\text{number of tries})$, in which $t_1$ is uniform, such that for all but a fraction $\varsigma$ of $(A,b_0)$, the distribution under key $i$ is within $\epsilon_i$ of it, with

```math
\mathbb{E}\max_i\epsilon_i\le e_U:=\frac{\sqrt{N'\mathcal{X}/\varsigma}}{p_{ok}}.
```

The mean is over the keys. With $\varsigma=1$, $e_U$ bounds the mean over both the keys and $(A,b_0)$.

Keys from $\mathsf{KeyGen}$ are independent of $(A,b_0)$ if the hash that derives them is ideal.

*Proof.* We bound the second moment of one try, over the choice of $(A,b_0)$. A try outputs $t_1$ with probability

```math
\alpha(t_1)=N^{-\ell n}\sum_{r,e}\mathsf{ok}_1(r)\,\mathsf{ok}_2(e)\,[A(r+s_1)+s_2+b_0-e=\delta t_1].
```

Because $b_0$ is uniform, each equation holds with probability $q^{-kn}$. So $`\mathbb{E}\alpha=p_{ok}\bar{u}`$, where $\bar{u}=(\delta/q)^{kn}$. The equations for $(r,e)$ and $(r',e')$ both hold with probability $q^{-2kn}q^{ks}[e-e'\in I_S^k]$, where $S$ is the set of slots on which $r-r'$ vanishes. Writing $\mathsf{ok}'$ for the tests on the second pair, we get

```math
\frac{\operatorname{Var}\alpha}{\bar{u}^2}=\sum_S\Pr[\mathsf{ok}_1,\ \mathsf{ok}'_1,\ r-r'\text{ vanishes exactly on }S]\,\mathrm{cov}(S),
```

where

```math
\mathrm{cov}(S)=\mathbb{E}\,\mathsf{ok}_2\,\mathsf{ok}'_2\,\big(q^{ks}[e-e'\in I_S^k]-1\big)=\sum_{0\ne y\in C_S^k}\big|\mathbb{E}\,\mathsf{ok}_2(e)\chi_y(e)\big|^2\ge 0.
```

Since every term is nonnegative, we may drop the tests on $r$. We have $\mathrm{cov}(\emptyset)=0$, and always $\mathrm{cov}(S)\le(q^s\mathrm{col}(\delta,s))^k$. The pairs with $r=r'$ give the first term of $\mathcal{X}$. All other pairs have $`s\le s_{\mathrm{max}}`$ by Lemma 2, and those with $s\ge 2$ give its final sum.

For $s=1$ we use the *sign argument*. The test $`\mathsf{ok}_2`$ reads only the magnitudes $|2e_i+1|$, and given those, the signs are still independent and uniform. Also $\chi_y(e)$ is a constant phase times $`\chi_{y/2}(2e+1)`$. Averaging over the signs turns this character into a product of cosines. Take absolute values, and only then drop $`\mathsf{ok}_2`$. This gives $`|\mathbb{E}\,\mathsf{ok}_2\chi_y|\le\prod_i\varphi((y/2)_i)`$, and so $\mathrm{cov}(S)\le(1+\Psi)^k-1$. Altogether, $\operatorname{Var}\alpha\le\bar{u}^2\mathcal{X}$.

The fixed distribution is that of a reference process whose tries output each $t_1$ with probability $`\alpha_0=p_{ok}\bar{u}`$. Couple the two processes. Each pair of tries differs with probability at most $\Vert\alpha-\alpha_0\Vert_1$, and the reference makes $1/\Vert\alpha_0\Vert_1$ tries on average, so we may take $\epsilon_i=\Vert\alpha-\alpha_0\Vert_1/\Vert\alpha_0\Vert_1$. Cauchy–Schwarz gives $`\mathbb{E}\epsilon_i^2\le\mathcal{X}/p_{ok}^2`$. Sum over the keys, and apply Markov's inequality over $(A,b_0)$ and then Jensen's. $\square$

**Theorem 5 (unlinkability).** Take keys as in Theorem 4 with $\Vert s\Vert\le B_s$, where $N'$ counts every key that can be named and also the key $s=0$. Let Game U use true randomness, with $\nu$ calls of $\mathsf{Sign}$ in all. For all but a fraction $\varsigma$ of $(A,b_0)$, and for every function $H$, the observer's views for $b=0$ and $b=1$ are within

```math
2q_ce_U+\nu Ld,
```

on average over the keys. Each link that is shown adds $`e_{wi}`$, or $`2e_{zk}`$ if $H'$ is seen only through $`q_{H'}`$ queries. When links are shown, $e_U$ also gains $`N'e_{\mathrm{cap}}/\varsigma'`$ outside a further fraction $\varsigma'$ of $(A,b_0)$, or $`N'e_{\mathrm{cap}}`$ in the mean over $(A,b_0)$.

*Proof.* For the bound with $`e_{zk}`$, first simulate the links, from the last to the first. Couple the shifted keys in the two worlds by Theorem 4, at a cost of $2e_U$ each. Where links are shown, count a try that passes with a witness above the cap as a failure of this coupling. If a try under key $i$ does so with probability $c_i$, this adds $c_i/\Vert\alpha_0\Vert_1$ to $\epsilon_i$. Its mean over $(A,b_0)$ is $`e_{\mathrm{cap}}`$, because $\mathbb{E}\alpha=\alpha_0$. A sum over the keys and Markov's inequality give the stated terms. Real links then have the same statements in both worlds, and are within $`e_{wi}`$.

It remains to compare signatures made with two different secrets for one $rk$. The tests $\mathsf{ok}$ and the bound $\Vert s\Vert\le B_s$ keep $V$ in the range of the tables for both. The function $c$ depends only on the shifted key and the message, so it is the same for both. By Theorem 1, the two trials' passing masses lie under one target $\mathcal{T}$, and each misses at most $d$ of it. Their outcomes are therefore within $d$. Everything that the signer does after a trial is a function of $(z,rk)$, and a call makes at most $L$ trials. $\square$

At $N'=2^{30}$ and $\varsigma=2^{-128}$, our parameters give $`e_U<0.98\cdot 2^{-140}`$ and $Ld\le 2^{-158.9}$ (Section 7). So the $2^{-75}$ of Section 1, at $q_c=\nu=2^{64}$, comes almost entirely from the keys.

The proof never programs $H$, so unlinkability survives if $H$ is evaluated inside other proofs. That is not so for $H'$ under $`e_{zk}`$. The proof does need $W_0$, $L$ and the tests on the output to be the same for all signers.

The key $s=0$ is counted so that a transaction can be padded with signatures that carry no authority. For such a signature, the link's witness is the whole signing key. If one of a transaction's signatures is made again, all must be, padding included, or the unchanged ones stand out.

### Seeded randomness

Theorems 4 and 5, like Theorem 11 below, are for true randomness. As specified, $t_1$ takes at most $2^{512}$ values for each key and context, so an observer with unlimited computation can list them and link it. An observer with few queries to the hashes would have to find one of four 64-byte secrets: $\theta$, $sr$, $`F_{sa}(sr)`$ or the output of $`F_{co}`$.

**Theorem 5′ (seeded randomness).** Model the $`F_{\bullet}`$, the two expanders and the derivation of keys as random oracles, to which the observer makes $q_F$ quantum queries. Let Game U use seeded randomness, with a fresh uniform $\theta$ for each try, independent of the seeds, with $\text{rnd}$ independent of $b$, of the device that signs and of every $\theta$, with each device keeping one build throughout, and with true randomness in the links. Let $e_{q'}$ bound the probability that the game with true randomness has more than $q'$ tries of $\mathsf{Rand}$ and calls of $\mathsf{Sign}$ together. Then the observer's advantage exceeds the bound of Theorem 5 by at most

```math
16q_F\sqrt{q'}\,2^{-256}+q'^2\,2^{-510}+2e_{q'}.
```

*Proof.* Fix $b$, and stop the game after $q'$ tries and calls. We cut the four layers one after another, each time giving the game private values in place of an oracle's answers.

1. The $j$-th try gets a private uniform $sr_j$, in place of $`F_{sr}(\theta_j,\cdot)`$. Each $\theta_j$ is read with one context.
2. It gets a private shift and a private $sa_j$, in place of the expansion of $sr_j$ and of $`F_{sa}(sr_j)`$.
3. The $m$-th call with a new triple $(j,\mu,\text{rnd})$ gets a private $co_m$, in place of the answer of $`F_{co}`$ on an input that contains $sa_j$. A repeated triple gets its earlier value.
4. That call gets private randomness for its trials, in place of the expansion of $co_m$.

Each step is one use of the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3). If two oracles agree outside a set $S$, an algorithm of query depth $d'$ tells them apart with advantage at most $`2d'\sqrt{P}`$, where $P$ is the probability that a random one of its query rounds, measured under either oracle of our choice, meets $S$. Draw the layer's $q'$ secrets in advance, and let $S$ hold all inputs that contain one of them. The algorithm is the observer together with the game, which reads the layer's values from a private table of random functions of the remaining inputs. The game needs the layer's oracles nowhere else, and the other oracles are part of the algorithm's input, so only the observer's queries count. If the observer's oracle is overwritten on $S$ by that table, this is the game before the step, unless two secrets collide. If it is left alone, this is the game after the step, and there the secrets are independent of the whole run. So $P\le(q_F/d')\,q'\,2^{-512}$, and the step costs at most $`2q_F\sqrt{q'}\,2^{-256}`$, plus $`q'^2\,2^{-513}`$ for collisions.

After the four steps the oracles are independent of the game, and the randomness is true, except that a repeated triple repeats its signature. Whether a call repeats does not depend on $b$, so an observer for Theorem 5 can answer such calls from its own record. Four steps for each value of $b$ give the first two terms. Count a stopped run as a guess of 1 when bounding the probability of that guess from above, and as a guess of 0 when bounding it from below, which gives the last. $\square$

Against classical queries each step costs at most $q_Fq'\,2^{-512}$, so the first term becomes $8q_Fq'\,2^{-512}$.

The bound uses all 512 bits of each $\theta$. Suppose that the hosts instead expand their $\theta$ by a further random oracle, on distinct inputs, from $h$ uniform states of 32 bytes that are independent of the seeds. A fifth step of the same kind, taken first, adds $4q_F\sqrt{h}\,2^{-128}+h^2\,2^{-256}$. At $q_F=2^{64}$ [this is](../../code/keys/rerandomisable-lattice-signatures/bounds.py) $2^{-62}$ for one state and $2^{-47}$ for $2^{30}$. Even for one state it is void from $q_F=2^{126}$. For classical queries its first part is $2q_Fh\,2^{-256}$.

The theorem also takes the expansion of $sr$ to be exactly uniform. Since $N=384$ is not a power of two, [our code](../../code/shared/shifted-keys) draws $r$ by rejection from an unbounded stream, which is exact.

## 6. Unforgeability

The reduction has to sign without the secret, strip the host's shift from a forgery, and fork. We call an input $(\mu,w_1)$ of $H$ a *point*, and $Q$ counts all queries to $H$, including those of the signers and the verifier. One run of a game has at most $\mathcal{R}$ trials, and we assume throughout that $p_0>d$.

### Signing without the secret

A simulator chooses $z$ first, and then programs $H$ to agree with its parities. This goes unnoticed if nobody can predict the point, so we start by showing that the rounded commitment is well spread.

**Lemma 6 (spread).** Let $\varpi_1$ be the distribution of a coefficient of the mask $y_1$, supported on fewer than $q$ consecutive integers. There is a function $\chi(A)$ such that $\Pr[\mathrm{Hi}(Ay_1+o)=w]\le\sqrt{\chi(A)}$ for all $o$ and $w$, and

```math
\mathbb{E}\chi\le\chi_0:=\Big((\max\varpi_1)^{\ell}+\Big(\frac{2\gamma+3}{q}\Big)^k\Big)^n.
```

*Proof.* Take $`\chi=\Pr[\Vert A(y_1-y'_1)\Vert_{\infty}\le\gamma+1]`$, which bounds the probability that two independent masks give the same high part. The difference $`y_1-y'_1`$ vanishes on a given set $S$ of slots with probability at most $(\max\varpi_1)^{\ell s}$, since that fixes $s$ consecutive coefficients of each component, given the others. If it vanishes exactly on $S$, each row of $`A(y_1-y'_1)`$ is uniform on $I_S$, and so has $n-s$ independent uniform coefficients. Sum over $S$. $\square$

**Lemma 7 (simulation).** Let $\mathsf{Sim}(rk,\mu)$ fail with probability $1-p_0+d$. Otherwise it draws $z\sim D(\cdot\mid J)$, sets $`H(\mu,\mathrm{Hi}\,\Phi(z)):=z_0\bmod 2`$, and returns $z$. Take an experiment with $\mathcal{R}$ trials on true randomness, each of which shows only its $z$ or that it failed. If $\mathsf{Sim}$ replaces these trials, then every event has

```math
\Pr\le e_0+\kappa\Pr\nolimits_{\mathsf{Sim}},\qquad e_0=2\mathcal{R}Q\sqrt{\chi_0},\qquad\kappa=(1-d/p_0)^{-\mathcal{R}}.
```

The same holds if a trial shows $z$ only when a test that reads $(z,rk)$ passes, and otherwise looks like a failure, with $\mathsf{Sim}$ applying that test before it sets $H$.

*Proof.* Let each trial overwrite $H$ at its point with a fresh value. This matters only if the point was met before, which has probability at most $Q\sqrt{\chi}$. Next, stop writing for the trials that fail, working from the last to the first. The rest of the run then depends on such a trial only through its failure. So the probability that it fails and that a given later query meets its point is at most $\sqrt{\chi}$. Now remark (b) of Section 3 applies, and each outcome of a trial has at most $p_0/(p_0-d)$ times its probability under $\mathsf{Sim}$. With a further test, stop writing for every trial that shows nothing. Merging outcomes keeps the bound on the ratio. $\square$

If $\mathsf{Sim}$ samples its Gaussian only approximately, its relative error on the support of $m$ is counted with $d$.

### The fork

Two vectors of norm $\beta$ can be $2\beta$ apart. But the branches of a fork are independent and identically distributed, so the mean squared distance is at most $2\beta^2$. We use this to bring the Module-SIS norm down to $`\sqrt{17/8}\,\beta<1.458\beta`$, at the price of a factor of 17 in the solver's success.

**Lemma 8 (fork).** Let $\mathcal{A}$ get a uniform $(A,t_0)$ and make $Q$ distinct queries. Suppose that with probability $`e^{*}`$ it outputs one of them, an unprogrammed point $(\mu,w_1)$, and a vector $a=(a_0,a_1,a_2)$ with

```math
f(a_1,a_2)-a_0t_0=\gamma w_1,\qquad a_0\equiv H(\mu,w_1)\pmod 2,\qquad\Vert a\Vert\le\beta.
```

Then $`e^{*}\le 17Q2^{-n}+\sqrt{17Q\,e_{SIS}}`$, where $`e_{SIS}`$ is the success of a solver for $`\mathsf{MSIS}_{k,\ell+1,1.458\beta}`$ that takes twice the time.

*Proof.* Fix the random tape and the answers before query $i$, and let $P_i$ be the probability of success at that query. Two continuations that both succeed there give independent, identically distributed $a$ and $a'$, so $\mathbb{E}\Vert a-a'\Vert^2\le 2\beta^2$. By Markov's inequality, $\Vert a-a'\Vert^2\le\frac{17}{8}\beta^2$ with probability at least $1/17$. Unless the two answers of $H$ agree, $`a_0-a'_0`$ has an odd coefficient, and $a-a'$ is a nonzero kernel vector of $`[-t_0\,|\,A\,|\,I]`$. So

```math
e_{SIS}\ge\sum_i\mathbb{E}\Big(\frac{P_i^2}{17}-P_i2^{-n}\Big)\ge\frac{(e^{*})^2}{17Q}-e^{*}2^{-n}.\qquad\square
```

### Forgery by the host

To avoid guessing which account will be attacked, the reduction plants its one $t_0$ in many keys at once, each with an offset that it knows. Shifts bring a difficulty here. The host might have the device of account $j$ sign under a shifted key, and then link that same key to account $i$. This wins the game, and leaves nothing to fork, since the simulator programmed the point. We can subtract the two descriptions of the key, but $t_0$ cancels, and the difference could be zero.

So key $j$ gets a multiple $g_jt_0$ of its own. The multipliers are distinct, which makes that difference nonzero. They are *odd*, meaning $g_j\equiv 1\pmod 2$, so that $g_jz_0$ keeps the parities of $z_0$. And they are short. We take $g_j=1+2d_j$, where $d_j$ has 16 coefficients $\pm 1$ and the rest zero. Then $\Vert g_j\Vert\le 9$, and at $n=256$ there are enough for $2^{99}$ keys.

The vector that we extract also contains $`t_{lo}`$, the part of the account key that the link leaves out. Fix a bound $R_t$, and let $`e_t=\Pr[\Vert t_{lo}\Vert>R_t]`$ for uniform $t$. (A key is uniform if its secret is drawn independently of $b_0$.) Then $R_x$ below bounds the extracted preimage of the shifted key, and $\beta$ bounds the vector that we fork:

```math
R_x=R_{\mathrm{cap}}+\sqrt{\eta^2\ell n+(R_t+\eta\sqrt{kn})^2},\qquad\beta^2=81T_0^2+(B+T_0R_x)^2.
```

**Theorem 9 (host).** Let $n\ge 256$, $T_0\ge 2$ and $N'\le 2^{99}$, and let $H$ be a classical random oracle. A host that opens at most $q_k$ seeds wins Game E with probability at most

```math
e_{cr}+c_0N'\,(e_{prf}+e_t+2\kappa\,e_{LWE})+c_0(q_k+1)\big(e_0+\kappa\,(e^{*}+e_{SIS})\big).
```

Here $`e_{LWE}`$ is the advantage against $`\mathsf{MLWE}_{k,\ell,\eta}`$, and $`e^{*}`$ and $`e_{SIS}`$ are as in Lemma 8. The constant $c_0$ is 2.72, or 1 if $q_k=0$.

*Proof.* The reduction cannot hand over a seed whose keys it has planted. So it marks each seed with probability $1/(q_k+1)$, runs the unmarked ones honestly, and stops if a marked one is opened. With probability at least $1/(c_0(q_k+1))$, the seed of the winning key $i$ is marked and no opened seed is.

Replace the outputs of the marked seeds by uniform bits. Distinct inputs then give a trial fresh randomness. Repeated ones are answered from a cache, since barring collisions they have the same firmware and $sr$, and hence the same $x$ and output. Add $`\Vert t_{lo}\Vert\le R_t`$ for key $i$ to the winning event. Show the host every passing $z$, and apply Lemma 7. The marked secrets now serve only to make the keys, because $\Phi$ and $\mathsf{ok}$ need only $(t,r)$.

By Module-LWE, move each marked $t_j-b_0$ to uniform, and from there to $`g_jt_0+f(\tilde{s}_j)`$, where $t_0$ is uniform and $`\tilde{s}_j`$ is drawn like a secret. Each step that concerns one seed or key costs something only if that seed is marked, so these terms have no factor $q_k+1$.

A win opens $ak_i$ to $`t_{hi}`$, and gives a witness $`(r^{*},e')`$. With $`\bar{e}=e'+t_{lo}`$, the link's equation reads

```math
rk=g_it_0+f(x_i),\qquad x_i=\tilde{s}_i+(r^{*},-\bar{e}),
```

and $`\Vert x_i\Vert\le\Vert(r^{*},e')\Vert+\Vert\tilde{s}_i-(0,t_{lo})\Vert\le R_x`$.

Suppose that the winning point was programmed for a key $j$. Then $j$ ran a trial on $`(t_1,M^{*})`$, so $j\ne i$, and also $rk=g_jt_0+f(x_j)$ with $\Vert x_j\Vert\le R^{+}+B_s\le R_x$. The difference is a nonzero kernel vector of norm at most $`2R_x+16<1.458\beta`$.

Otherwise, equation (1) shows that $`a=(g_iz_0,\ (z_1,u)-z_0x_i)`$ is as in Lemma 8. Its first entry has the parities of $z_0$, and $`\Vert z_0\Vert_{sp}\le T_0`$ bounds its norm by $\beta$. $\square$

The proof uses no property of the way in which $r$ is expanded. With a real link, the extractor runs inside both branches of the fork, and adds to the solver's time. The signature must be in the clear: if it is replaced by a proof that evaluates $H$, the theorem does not apply.

### When many seeds are opened

The factor $q_k+1$ is the price of guessing which seeds stay closed. A reduction that knows every secret has nothing to guess, as in the proofs of [Lyubashevsky](https://eprint.iacr.org/2011/537) and of [Fukumitsu and Hasegawa](https://eprint.iacr.org/2024/1432). It can strip the account's secret from a forgery along with the shift, and fork what is left. If the two branches leave different vectors, it has a Module-SIS solution. If they leave the same vector, the host's answers reveal the secret, and only this case needs a guess.

**Theorem 10 (openings).** Let $H$, the $`F_{\bullet}`$, the derivation of $(s,K_0)$ and all expanders be classical random oracles. Let a host that opens at most $q_k$ seeds win Game E with probability $\mathrm{Adv}$. Let $e_F$ be the probability that a query by the host, or by another seed's device, meets an unopened seed, one of its keys $K_0$ or one of its outputs of $`F_{co}`$. Put $k'=q_k+2$ and $`\epsilon=\mathrm{Adv}-e_{cr}-e_F-N'e_t`$. Then

```math
\epsilon\le 34k'Q2^{-n}+\sqrt{17Q\big(e_{SIS}(2T)+k'N'(\kappa^2e_S(2T)+4Qe_0)\big)},
```

where $`e_{SIS}(2T)`$ and $e_S(2T)$ are successes in time $2T$, against the instance of Lemma 8 and against search $`\mathsf{MLWE}_{k,\ell,\eta}`$.

*Proof.* Count a run as a win only if it has no collision, no query of the kind that $e_F$ bounds, and $`\Vert t_{lo}\Vert\le R_t`$. All signers are honest. A key is *derived* when its oracle entry is first read, because the host names it or calls its device. The secrets of keys derived before the fork are fixed with the common prefix. Later ones are unread entries, and are redrawn in each run.

In a win, key $i$ ran no trial at the forgery's digest. Put $`a=(z_1-z_0r^{*},\ u+z_0\bar{e})`$. Then $v=a-z_0s_i$ has $f(v)=\gamma w_1$ and $\Vert v\Vert\le\beta$. Rewind to the first query at the winning point, and redraw all that is not yet fixed, including the unread entries of $`F_{\bullet}`$. As in Lemma 8, with probability at least $\epsilon^2/(17Q)$ both runs win there and $\Vert v-v'\Vert\le 1.458\beta$. If $v\ne v'$, the difference is a kernel vector of $`[A\,|\,I]`$, and a solver that knows all the seeds finds it.

Now let $v=v'$. We need the seed of $i$ to stay closed in the second run too. Given the common prefix and $v$, the two runs' pairs (winning seed, opened set) are independent and identically distributed, and each seed is outside its own set. Let the $q_k$ likeliest seeds have total probability $p$. Then the first seed avoids the second set with probability at least $1-p$. It also does so if it equals the second seed, which has probability at least $p^2/q_k$. The larger of these bounds is at least $1/k'$.

Discard equal answers of $H$, and the answer 0, at a cost of $2\epsilon 2^{-n}$. If both runs attack the same key, then $`(z_0-z'_0)s_i=a-a'`$, and otherwise $z_0s_i=a-v'$. Since $R$ is a domain, whoever knows all the other keys gets $s_i$. So guess $i$, and plant the search instance there. A key derived after the fork counts as different in the two runs, and is planted in the first.

It remains to simulate the trials of $i$. For each $j$, apply Lemma 7 to them in the process that runs to the $j$-th query not made by $i$, and then continues twice. New trials get fresh randomness in each branch, old ones are cached, and no trial of $i$ spans the fork. The simulated terms sum to the success of one rewinding solver. $\square$

### Second signatures and third parties

Game E is about new messages. We may also ask who can make a different signature for an old one. The signer can make as many as it likes, so a transaction's identifier must not cover its signatures. With about $2^{n/2}$ queries it can even find a collision in $H$, and make one signature serve for two messages.

A third party cannot add to the signatures that the signer has *released*, that is, output. This holds even if it has the seed, because it lacks the shift.

**Theorem 11 (third parties).** Take keys as in Theorem 5, with true randomness and classical random oracles. A party holds all the seeds, but no $\theta$ or $r$. It sees $q_c$ honest shifted keys, with one link for each and signatures under them on messages of its choice, and $H'$ is queried at most $`q_{H'}`$ times. It outputs another signature, in the clear, under one of these keys with probability at most

```math
q_ce_{zk}+e_{cr}+e_0+\kappa\big(2q_ce_U+e^{*}(b)+e_{SIS}(2b)\big),\qquad b^2=T_0^2+(B+T_0R^{+})^2.
```

Here $`e^{*}(b)`$ is the bound of Lemma 8 with $b$ for $\beta$, and $`e_{SIS}(2b)`$ is for norm $2b$. The solvers' times include the link's simulator. The error $e_U$ is taken at $\varsigma=1$ and includes $`N'e_{\mathrm{cap}}`$, and $N'$ also counts the key $(0,t_0)$ used in the proof.

*Proof.* Simulate the links, from the last to the first, and put $H'$ on the tape of the fork. Apply Lemma 7 with release as the further test, so that only released signatures program $H$. By Theorem 4, we may then make every $t_1$ from the one secret $(0,t_0)$, with $t_0$ uniform. The reduction knows $(r,e)$, and maps a signature injectively to $`a=(z_0,\ z_1-z_0r,\ u+z_0e)`$. At a new point, it forks. At the point of a released signature, the two signatures differ by a kernel vector, which is nonzero because decoding is canonical. $\square$

When randomness is seeded under the conditions of Theorem 5′, that theorem's four steps are applied once, ahead of the reduction, and add half of its terms, with $q_F$ counting the party's queries and $`e_{q'}`$ taken in this game.

The host does know the shift. But without the seed it cannot add to the released signatures either.

**Theorem 11′ (second signatures by the host).** In the setting of Theorem 9, let the host win with any $`(t_1,M^{*},sig^{*})`$ that verifies, if the device of a key $j$ with unopened seed ran a trial under $t_1$, and no device released $`sig^{*}`$ for $`(t_1,M^{*})`$. No link is needed. It wins with probability at most

```math
e_{cr}+c_0N'\,(e_{prf}+2\kappa\,e_{LWE})+c_0(q_k+1)\big(e_0+\kappa\,(e^{*}(b')+e_{SIS}(2b'))\big),
```

where $(b')^2=81T_0^2+(B+T_0(R^{+}+B_s))^2$.

*Proof.* Mark seeds and plant keys as for Theorem 9, but apply Lemma 7 with release as the further test. As there, with probability at least $1/(c_0(q_k+1))$ the seed of key $j$ is marked and no opened seed is. The reduction reads $(r,e)$ from one of its requests under $t_1$, and has $rk=g_jt_0+f(x_j)$ with $\Vert x_j\Vert\le R^{+}+B_s$. Map each signature under $t_1$ to $`a=(g_jz_0,\ (z_1,u)-z_0x_j)`$. This map is injective, and $\Vert a\Vert\le b'$. If the forgery's point was programmed, then some device released a signature there, under the same $t_1$ and $`M^{*}`$. Both signatures satisfy equation (1) with one $w_1$, and they differ in $(z_0,z_1)$ because decoding is canonical. So their images differ by a nonzero kernel vector of norm at most $2b'$. Otherwise $a$ is as in Lemma 8. $\square$

## 7. Parameters

We use ML-DSA's ring and modulus.

| Part | Values |
|-|-|
| Keys | $n=256$, $q=\text{8,380,417}$, $(k,\ell)=(6,10)$, $\eta=2$; seeds and $ak$ have 32 bytes |
| Widths | $N=384$, $\delta=512$, $\delta_h=64$, $\gamma=\text{32,736}$, $W=256$ |
| Test on $r$ | $R_1^{-}=\text{29,428,153}$, $R_1^{+}=\text{31,807,993}$ |
| Test on $e$ | $R_2^{-}=\text{121,964,986}$, $R_2^{+}=\text{137,280,274}$ |
| Gaussian | $\rho(y)=2^{-\Vert y_0\Vert^2/4-5\Vert(y_1,y_2)\Vert^2/2^{30}}$, so $\sigma_0=1.699$ and $\sigma=\text{12,446}$ |
| Trials | $J=[-8,7]$, $\varepsilon=0.0038322$, $L=512$ |
| Verifier | $B^2=\text{793,865,263,698}$, $z_1\in\mathcal{B}(2^{17})$, $u\in\mathcal{B}(2^{18})$, $T_0=72.2774$ |
| Link | $`R_{\mathrm{cap}}^2=\text{77,356,995}`$ |

The shifted key packs into 14 bits per coefficient, or 2,688 bytes. A signature holds the 12 low bits of each coefficient of $z_1$, and one entropy-coded stream for the rest, padded to 1,464 bytes (Appendix B). That makes 5,304 bytes, and 7,992 with the key.

The norm tests keep $V$ in $[0.71926,0.788595]$, so $\varepsilon_0\le 0.0038313$, and one trial in $1/p_0=2.7473$ passes the exact test. With the verifier's tests and the fixed length, a signature takes about 4 trials. A try of $\mathsf{Rand}$ passes at [a measured rate](../../code/shared/shifted-keys/means.out) of 0.62, though our bounds use only $`p_{ok}\ge 0.094`$, from Cantelli's inequality.

**The spectral test.** $\mathsf{Sp}$ bounds every $|z_0(\zeta)|$ using only integers. A bound on the real part confines a complex number to a strip. Multiplying $z_0$ by $X^{64}$ turns each $z_0(\zeta)$ by an odd multiple of $\pi/4$, so four such bounds confine it to an octagon. With $C_i=\lfloor 2^{10}\cos(\pi i/256)\rceil$, the test consists of the 512 range checks

```math
\Big|\sum_jz_{0,j}\,C_{(j+64t)(2a+1)}\Big|\le T_1=\text{67,800}\qquad(0\le a<128,\ 0\le t<4).
```

Allowing for the octagon's corners and for the rounded cosines gives $T_0=T_1/(2^{10}\cos(\pi/8)-8)$.

### Privacy

We bound the terms of $\mathcal{X}$ [in interval arithmetic](../../code/keys/rerandomisable-lattice-signatures/key_law.py), starting from $\Psi\le 2^{-310}$.

| Term of $\mathcal{X}$ | At most |
|-|-|
| Entropy | $2^{-475}$ |
| One slot | $2^{-529}$, or about $2^{-222}$ without the sign argument |
| Two slots | $2^{-444.9}$ |
| Each later term | $2^{-580}$ |

At $N'=2^{30}$ keys and $\varsigma=2^{-128}$, this gives $`e_U<0.98\cdot 2^{-140}`$, so showing $2^{64}$ shifted keys costs $2^{-75}$. In the mean over the shared parameters, these figures are $2^{-204}$ and $2^{-139}$. Going to $N'=2^{94}$ multiplies each by $2^{32}$.

The sampler has $d\le 2^{-167.9}$ (Appendix B), so a signature costs $Ld\le 2^{-158.9}$, and $2^{64}$ of them cost $2^{-94.9}$. The term for seeded randomness is $2^{-90}$ at $q_F=2^{128}$ and $q'=2^{68}$. For $`e_{q'}`$, note that $\max_i\epsilon_i\le 0.1$ except with probability $10e_U$, and that every try then passes at a rate above $0.9\cdot 0.094$. The $15\cdot 2^{64}$ tries that $q'$ leaves room for are 1.26 times their mean at that rate, so Chernoff's bound leaves $`e_{q'}<2^{-136}`$.

### Forgery

Simulation costs almost nothing: $`\log_2\chi_0<-\text{10,700}`$, and $`\kappa<1+2^{-62}`$ at $\mathcal{R}=2^{103}$ trials. We take $R_t=872$, the least integer for which Chernoff's bound gives $`e_t<2^{-256}`$. Then $R_x\le\text{9,752}$ and $\beta\le\text{1,595,771}$, which is $0.1904q$.

Theorem 9's Module-LWE instance follows from that of ML-DSA-87, by dropping two rows and adding three columns. Theorem 10 moves the factor for opened seeds onto the search instance, at rank 10. That has block size 1,412 by [the core-SVP estimate](../../code/keys/rerandomisable-lattice-signatures/sizes.py), against 863 for ML-DSA-87. The move is a gain only if we assume this instance at its own size, rather than through the standard's.

No standard parameter set covers our Module-SIS instances. We [estimate each](../../code/keys/rerandomisable-lattice-signatures/sizes.py) by the least BKZ block size $\mathfrak{b}$ for which $\min_m\delta_0^{m-1}q^{kn/m}$ is below the norm, where $\delta_0=((\pi\mathfrak{b})^{1/\mathfrak{b}}\mathfrak{b}/(2\pi e))^{1/(2\mathfrak{b}-2)}$. The last column is from the Dilithium specification, which gives 909 for unforgeability and 868 for strong unforgeability.

| Forgery | Norm | Block size | ML-DSA-87 |
|-|-|-|-|
| Host, new message | $1.458\beta=0.2776q$ | 909 | 909 |
| Host, second signature at a new point | $1.458b'=0.259q$ | 920 | 909 |
| Third party, at a new point | $1.458b=0.257q$ | 921 | 909 |
| Host, second signature at a released point | $2b'=0.355q$ | 869 | 868 |
| Third party, at a released point | $2b=0.353q$ | 870 | 868 |

A block size is not the bound. As [an illustration](../../code/keys/rerandomisable-lattice-signatures/bounds.py), suppose that a solver's success in time $t$ is $t/2^{0.292\mathfrak{b}}$, and take $Q=T$. With no seed opened, the fork's term $\sqrt{34QT/2^{265.4}}$ in Theorem 9 reaches 1/2 at $T=2^{129}$. With $2^{30}$ seeds opened, the theorem's bound reaches it at about $2^{98}$. Theorem 10, at $k'=N'=2^{30}$, keeps $2^{129}$ if the search instance is taken at block size 1,412, and gives about $2^{92}$ if it is taken at 863. A success that falls faster below the core-SVP cost would raise these values.

The hashes set a similar limit. In [our code](../../code/shared/shifted-keys), $ak$, the firmware's digest and the digest of $t_1$ that $\mu$ reads have 32 bytes. For ideal hashes $`e_{cr}`$ is then about $T^2\,2^{-257}$, which reaches 1/2 at $T=2^{128}$. With 32-byte seeds, $`N'e_{prf}`$ and $e_F$ are at most about $T\,2^{-226}$ at $N'=2^{30}$.

Could another set be shorter? [The script for block sizes](../../code/keys/rerandomisable-lattice-signatures/sizes.py) also searches a grid for sets that reach both block sizes and keep $e_U\le 2^{-128}$ at $N'=2^{30}$ and $\varsigma=2^{-128}$. In the grid, $\delta$ and $W$ are powers of two, $N$ is a multiple of 32, $\ell\le 16$, and the Module-LWE instance follows from the standard's. The search keeps our $V_0$, $T_0$ and $`p_{ok}`$, omits the one-slot term, and estimates bytes by entropy. Its other proportions and 18 bytes of coding slack are fitted to our set.

Ours is the shortest on that grid. The target for $e_U$ needs $\ell\ge 10$, because of the two-slot term, and no set with $k\le 5$ passes. Aiming instead at ML-DSA-65's block sizes, 638 and 602, saves little. With $\eta=4$, the shortest set then has $(k,\ell,N,\delta,W)=(5,10,192,512,64)$ and takes 7.3 kB.

### What the cap buys

A link that checked only ranges would let a malicious host put every coefficient of its shift at the edge, where an honest shift is spread evenly. Suppose that it checks exactly that $r\in\mathcal{B}(N)$ and $`\Vert e'\Vert_{\infty}\le(\delta+\delta_h)/2`$. Theorems 9, 10 and 12 then carry over, but with

```math
R_x=B_s+\sqrt{\ell nN^2/4+\big(\sqrt{kn}(\delta+\delta_h)/2+R_t\big)^2}.
```

The norm in the table's first row grows by about a quarter, and its block size falls from 909 to 870. The other rows involve only honest shifts, and do not move. We estimate that getting back to 909 would take 8.4 kB, at $(k,\ell)=(7,10)$. With only the common range of Section 4, which lets $r$ reach 288, the block size is 853. Since the host chooses which link to show, a verifier that accepts any link without the cap has such a weaker bound.

An honest witness almost never exceeds the cap. If $r$ vanishes on no slot, then $e$ is independent of $`t_{lo}`$, and Hoeffding's bound on $`e\cdot t_{lo}`$ gives probability $2^{-444.8}$. The other case has probability $2^{-221.9}$, by the proof of Lemma 3(a) with $|D_N|$ in place of its square. It is independent of $t$, and then the witness can exceed the cap only if $`\Vert t_{lo}\Vert>R_t-1`$, which has probability below $2^{-255}$. Dividing by the mean probability that a try passes, which is $`p_{ok}(1-1/q)^{kn}>0.094`$, gives $`e_{\mathrm{cap}}<2^{-441}`$. With $\varsigma'=2^{-160}$ taken out of $\varsigma$, its terms in Theorem 5 change none of our figures.

Appendices B and E of [signing and proving in either order](either-order-signing.md) describe a hash-based link that enforces both the range and the cap. It takes 37 kB for two keys, inside a larger statement. That page says what is proved of its soundness and hiding. The bound that it cites for the tower design's wallet proofs is much larger than the terms above, and is not proved to extend to the link's $`e_{wi}`$ or $`e_{zk}`$.

## 8. Implementation

The sampler is integer-only, and its exact rules appear in Appendix B. It builds its tables from two short lists of weights and a degree-7 polynomial on 32-bit words, and the exact test holds its products to 192 bits or more. A trial uses about 43 kB of randomness, almost all of it for the mask. Each of the mask's 4,096 coefficients consumes 8 bytes per draw, and 79% of draws are kept.

A trial must take fixed time, because Theorem 1 covers only its outcome. That includes the exact test, and the forming of $z$ from $y$ and the secret $x$ after it. The work from then on reads only $z$ and $rk$. If timing reveals that a trial passed but was not released, $e_0$ at most doubles.

On an emulated Cortex-M4, with Keccak in assembly, [our firmware](../../code/keys/rerandomisable-lattice-signatures/device) takes 5.4 million cycles for a trial, 33 kB of RAM and 100 kB of flash. A signature takes 35 million cycles on average, and about 100 million at the 99th percentile. That includes a *replay*, in which the device recomputes the accepted trial and compares the results. With every trial run twice, the mean is 52 million. These means are for the expected number of trials, from costs fitted to [the runs](../../code/keys/rerandomisable-lattice-signatures/device/measure.out). Up to the exact test, the cycle count of a trial depended in our tests only on which draws of the mask were discarded, and not on the key, the mask or the outcome. The emulated core has no data cache, and some addresses do depend on secrets. The tests do not time the forming of $z$. So they do not show that the firmware runs in fixed time.

### What testing can see

Our [reference signer](../../code/keys/rerandomisable-lattice-signatures) is written to study the sampler. It does not run in fixed time, seeds its randomness from counters, and omits a serializer and Appendix B's test on $\Vert y\Vert$. All 8,500 signatures in its runs verify. Over 693,568 trials, its exact test passes at rate 0.3638, against $p_0=0.3640$. On a small set, with $(k,\ell)=(1,2)$, the rate is 0.3840 over five million trials, as predicted. Both are within half a standard deviation. [A second signer](../../code/shared/shifted-keys), which writes whole signatures, gives 0.3637 over 198,557 trials.

Three moments of $z$ along the secret direction are within two standard deviations of their targets in every group of runs. But breaking the sampler on purpose shows how little that says. If the steps never fail, the moments still look right after 240,000 outputs, and it takes the phase $\cos(\pi\langle z,v_i\rangle/V)$ to show the bias. If the exact test is deleted, only the pass rate visibly changes. So the bound on $d$ rests on the proof.

Random test vectors suffer from the same blind spot. Consider an error in which a single one of the $2^{32}$ values that select the high part of a mask coefficient selects the wrong one. A trial makes roughly 5,200 draws, so it encounters that value with probability around $2^{-20}$, and it passes with a wrong weight with probability as high as about $2^{-21}$. Such an error destroys the bound on $d$, but thousands of random vectors would fail to catch it. For this reason, the firmware's tests use crafted randomness that reaches both ends of every cell of the tables.

### Faults and leakage

Two known kinds of fault attack apply to our signer.

*A repeated mask.* Two signatures from one $y$ differ by a multiple of $\tilde{x}$. Anyone who sees both can sign under that shifted key, and the host, which knows the shift, learns $s$. Equal randomness and one flipped step are enough, much as in the attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic Dilithium. Without a replay, this [gave the host $s_1$](../../code/shared/shifted-keys/means.out) in 72% of 5,000 runs, and with fresh randomness in none. This is why $\text{rnd}$ must be fresh, although Theorem 9, which has no faults, lets the host choose it.

*A damaged mask.* If coefficients of the mask are zeroed, stale, constant or periodic, the signature still verifies, and reveals components of $s$ to the host. [Espitau, Fouque, Gérard and Tibouchi](https://eprint.iacr.org/2016/449) get such masks by aborting a loop. Our device halts if it finds $w>W_0$ with no step failed, which is impossible without a fault. But in [our tests](../../code/keys/rerandomisable-lattice-signatures/device/test.out), that reliably caught only zeros in four or more places, and nothing when the recorded weights followed the damage.

The replay is a partial defense. A fault in both passes, or a lasting one, can still give the key, and the trials before the accepted one are not replayed. Even one fault can be enough, as [fault runs on the firmware](../../code/keys/rerandomisable-lattice-signatures/device/fault_runs.out) show. With the replay, some single faults make it visible whether a trial passed, and that outcome depends on the key. On the 24 keys and one such fault that we tried, running every trial twice closed this leak. It does not close the others. One skipped instruction in the loop that sends the reply sends the seed, faults that reset bits read it out, and one faulted jump returns without wiping memory.

The firmware has no masking against side channels. A host that can observe $V$ or $G$ gains equations in $s$, since from its point of view both are linear in the secret.

## 9. Open problems and related work

Theorem 4 holds for almost all shared parameters, but we have no test that a particular $(A,b_0)$ is one of the good ones. We also have no threshold version of the scheme at these widths.

**Rerandomizable keys.** [Fleischhacker et al.](https://eprint.iacr.org/2015/395) pair a rerandomized key with a proof of its origin, as Zcash's Sapling and Orchard do to authorize a spend. On lattices, the shift is usually narrow. [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) use such a shift for key blinding, [Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148) for stealth addresses, and [Connell et al.](https://eprint.iacr.org/2026/453) for private groups. [Deegan, Fitzwater, Gur and Nugent](https://eprint.iacr.org/2026/380) and [Zakharov, Kudinov, Balatska and Chopa](https://eprint.iacr.org/2026/1628) derive wallet keys with one, while [Hu](https://eprint.iacr.org/2023/062) derives them by delegating a trapdoor. [Zhang, Zhang, Tian and Au](https://eprint.iacr.org/2017/716) shift the keys of a regular knapsack function, for private payments. Our [single answer for spend authority and balance](../signing/authority-balance-answer.md) runs the proof with field challenges under a narrow shift.

**Answering in a coset.** BLISS, by [Ducas, Durmus, Lepoint and Lyubashevsky](https://eprint.iacr.org/2013/383), reads its challenge modulo 2, and [Ducas](https://eprint.iacr.org/2014/874) uses that freedom to shorten the challenge's product with the secret. [Devevey, Passelègue and Stehlé](https://eprint.iacr.org/2023/1477) sample the challenge's coset from a Gaussian shaped by the key. [Jipeng Zhang et al.](https://eprint.iacr.org/2026/1790) develop Gärtner's sweep into a practical scheme. For hash-and-sign signatures, [Shiduo Zhang et al.](https://eprint.iacr.org/2025/1940) and [Yan and Zhao](https://eprint.iacr.org/2026/2226) correct a chain of one-dimensional steps with one final rejection, as we do. [Note 000001](../../../000001-threshold-ml-dsa/ideas/test-hidden/one-scalar-test.md), on threshold ML-DSA, also lets one scalar decide a Gaussian attempt.

**Tools.** [Stehlé and Steinfeld](https://eprint.iacr.org/2013/004) prove a regularity bound, the counterpart of Theorem 4, over fully split rings. [Beullens and Seiler](https://eprint.iacr.org/2022/1341) test the spectral norm of challenges, and [Cheon et al.](https://eprint.iacr.org/2023/624) round keys with an offset. [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) show the care that failed trials need in a simulation such as Lemma 7.

## 10. Lean

The [Lean files](../../lean/keys/rerandomisable-lattice-signatures) prove the unlinkability results at the parameters of Section 7, with true randomness and for the model of the signer described below, and a weaker relative of the forgery bound. Theorems 5′, 9, 10, 11, 11′ and 12, and the terms for links in Theorem 5, have proofs on paper.

**The sweep.** Theorem 1 is proved in general (`sweep_law`) and for the integer tables of Appendix B (`sweep_tables`), with $`d\le\frac{17}{16}2^{-168}`$ and $`1/p_0\le 2.7474`$ (`pub_p0`). One hypothesis remains: that the last test passes with a probability between $w/W_0-33\cdot 2^{-173}$ and $w/W_0$. A comparison of $w/W_0$ with a 192-bit coin meets it. For the test of Appendix B, Lean proves that its integer ratio is the right one (`test_ratio`) and that a relative error of $2^{-174}$ is harmless if the comparison with the coin errs only downward, by at most $2^{-189}$ (`rounded_test`). That the device's arithmetic stays within this error is argued in the appendix, and tested on the firmware. The model draws each mask coefficient directly from its integer weights, and has no test on $\Vert y\Vert$.

**Keys and views.** Theorem 4 is proved over any product of fields (`shift_law`, `cov_one`) with its collision bound $\mathcal{X}$ as a hypothesis, in a version that caps the number of tries (the cap does not affect the bound) and drops its claim at $\varsigma=1$. In the case of ML-DSA's ring and our $\mathsf{Rand}$, Lean proves $`\mathcal{X}<2^{-444.8}`$ (`X_le`) and $`p_{ok}\ge 0.0945`$. It works with weaker forms of Lemma 3(a) and (b), and gets its bound of $2^{-229}$ on $\Psi$ from the mean of $\cos^2$. Combined, these prove Theorem 5 without the link terms (`unlink_tables`): for up to $2^{30}$ keys and all but $2^{-128}$ of the parameters, $`e_U\le 0.992\cdot 2^{-140}`$, for every function $H$ and an observer shown all of $z$ in each trial. Taking Theorems 1 and 4 as hypotheses, Lean handles seeded randomness for classical queries and an abstract tree of derived secrets, with each secret used once (`view_bound_hashed`).

**Forgery.** Lemma 8 is proved without running times (`fork17`). For Lemma 7 and Theorem 9, Lean has a weaker relative (`sweep_forge_bound`). There the host outputs the extracted vector itself, randomness is true, each seed has one key, and there are no multipliers. The lattice terms are successes of explicit programs whose queries are counted and whose time is not. The win is a norm bound on that vector against every short secret, and the Module-LWE distinguishers decide it as it stands. Keys, signer and simulator are parameters of this statement, which alone would also fit a signer that leaks its key, and [the Lean for either-order signing](../../lean/keys/either-order-signing) puts in ours (`auth_many_signer`). The files also prove the counting step behind $k'$ in Theorem 10 (`shut_twice`), the spectral test's octagon, and the bounds on $R_x$, $\beta$ and $e_t$.

## Appendix A. Quantum forgers

Lemma 7 and Theorem 9 are for classical hosts. For a quantum host, the simulation would need the reprogramming bounds of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) and of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). The error $e_0$ would grow, and the solvers would need quantum-addressed memory for their oracle tables. That part is open. The fork of Lemma 8 does not carry over at all. Here we give another bound on its term $`e^{*}`$, for a host that opens no seed, by a reduction to Module-LWE. It has the same outline as the reduction by which [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968) base SelfTargetMSIS on Module-LWE (see their Proposition 3). The terms for hashes and for the link come on top, and Theorems 10 and 11 stay classical.

Run the forger with the oracle's table in superposition, and measure the point at which it forges, but not its vector $a$. Then apply a phase that depends on $a$ and on the supposed Module-LWE sample, as [Poremba](https://eprint.iacr.org/2022/295) does (their Theorem 4). If the sample is real, the phases of short vectors at that point are biased toward a common value, and part of the superposition survives. If it is uniform, the phase acts as a measurement of $a$, and so of the challenge. What remains is to test whether the challenge has been measured.

At our parameters the instance has rank 6 and 11 samples, and no standard set implies it. Its [block size](../../code/keys/rerandomisable-lattice-signatures/sizes.py) is 712, between ML-DSA-65's 624 and ML-DSA-87's 863, so by this estimate it is a stronger assumption than our Module-SIS instance. The reduction loses a factor of $1.35\cdot 2^{4.3}$ in advantage, and $`50\sqrt{(Q+2)/e^{*}}`$ in time.

So for a forger of $T=2^{64}$ steps and as many queries, Theorem 12 below takes the instance at time $`2^{101.6}/\sqrt{e^{*}}`$, with more than $2^{64}$ qubits of memory. Suppose that the advantage in time $t$ is $t/2^{188.7}$, the quantum core-SVP cost at block size 712. Then, apart from its error term $e_T$, the theorem [gives](../../code/keys/rerandomisable-lattice-signatures/bounds.py) $`e^{*}\le 2^{-54}`$ there, and nothing from $Q=T=2^{119}$. Whatever the instance, its term in $2^{-n}$ makes it void from about $2^{123}$ queries. That is near the limit for any bound, since Grover's search finds a $(z_0,z_1)$ whose parities match its challenge in about $2^{128}$ queries.

**The instance.** New letters are local to this appendix. Let $e_L(t)$ be the advantage in time $t$ at telling $b=\mathbf{B}s+e$ from uniform, where $\mathbf{B}$ is uniform in $R_q^{(\ell+1)\times k}$, and the coefficients of $s$ and $e$ are uniform on $[-2,2]$. Their Fourier transform is $\psi(x)=\sin(5\pi x)/(5\sin\pi x)$. Suppose that a winning vector has $`\Vert a\Vert_{\infty}\le xq`$ with $`x<1/5`$, and put $g_0=\psi(x)^{(\beta/(xq))^2}$. The product $z_0x_i$ has coefficients at most $\Vert z_0\Vert_1\Vert x_i\Vert_{\infty}$, and $\Vert z_0\Vert_1\le 16T_0$. So the ranges of our verifier and link give $`\Vert a\Vert_{\infty}\le 2^{17}+16T_0(288+32+2)`$, and we may take $x=0.061$ and $g_0^{-2}\le 2^{4.3}$.

**The forger.** $\mathcal{A}$ is a unitary program without quantum advice, which holds the forger, the simulator, the other oracles' tables and the winning test. It has $T\ge 60$ steps, run under a step register, and each step, controlled or not, is priced as the costliest. Of these, $Q'$ can query $H$. Such a step reads a point from an address register, which it leaves unchanged, and a saturating counter allows at most $Q$ queries in any branch, the test's included. The simulator keeps the values that it programs in a table of its own, which overrides $H$, and a point is unprogrammed if it is not in that table.

Following [Zhandry](https://eprint.iacr.org/2018/276), the value of $H$ at a point $z$ is a register, *cell* $z$, that starts in the uniform superposition and is used only as a control. Let $\Pi=\sum_z\Pi_z$ project onto the event of Lemma 8, with the bound on $`\Vert a\Vert_{\infty}`$. So $`e^{*}=\Vert\Pi\phi\Vert^2`$ for the final state $\phi$. All bounds are means over $(A,t_0)$.

One step is assumed. The *table assumption* is that the cells can be kept as a compressed table, within the time and memory below, with a small error per operation. Let $e_T$ be twice the sum, over one run of the distinguisher, of these errors and those of the filter and phase in the proof, each measured as a distance between channels.

**Theorem 12 (quantum forgers).** Under the table assumption,

```math
e^{*}\le 1.35\,g_0^{-2}\Big(e_L\big(50\sqrt{Q+2}\,T/\sqrt{e^{*}}\big)+34(Q+2)(Q'+2)2^{-n}+e_T\Big).
```

The distinguisher is sequential, takes a number $\tau$ as advice, and outputs 0 on uniform $b$ except for the terms in $2^{-n}$ and $e_T$. Its memory is quantum-addressed, and holds $T$ times the qubits that a step writes, plus a number linear in $Q$ for the table.

*Proof.* Set $`[-t_0\,|\,A]=\mathbf{B}^{*}`$, run $\mathcal{A}$, and measure $\Pi$ and $z$, leaving the state $\chi=\Pi_z\phi$. Write $a=(a',a_2)$ and $g(a)=\prod_i\psi(a_i/q)$. The function $-\ln\psi(\sqrt{u})$ vanishes at 0 and is convex for $`u<1/25`$, because $\psi(x)$ is the product of $(1-25x^2/m^2)$ over the $m\ge 1$ that 5 does not divide, and each $-\ln(1-25u/m^2)$ is convex. Comparing it with its chord on $[0,x^2]$ gives $g(a)\ge g_0$. Apply the filter $g_0/g(a)$ to the amplitudes, then the phase $Z=e^{2\pi i\langle b,a'\rangle/q}$, and then a test with effect $\mathcal{E}$ that does not read $b$.

If $b=\mathbf{B}s+e$, then $\langle b,a'\rangle=\langle s,\gamma w_1\rangle+\langle e,a'\rangle-\langle s,a_2\rangle$. The first term is a scalar for each $s$, since $w_1$ is part of $z$, so it cancels in $`Z\varrho Z^{*}`$ and we drop it from $Z$. The phase from the others has mean $g(a)$, because the forger's state does not depend on $(s,e)$. Since $`\mathbb{E}\,Z\varrho Z^{*}\ge(\mathbb{E}Z)\varrho(\mathbb{E}Z)^{*}`$ for any state $\varrho$, the result dominates $`g_0^2\chi\chi^{*}`$. If $b$ is uniform, then $a'$ is measured modulo $q$, which fixes it because $`x<1/2`$. The result is a mixture of states of total mass at most $`e^{*}`$, in each of which cell $z$ holds one challenge $c=a_0\bmod 2$. So we need $\mathcal{E}$ to be large on $\chi$ and small at fixed $c$.

*Pieces of $\chi$.* Up to a losing part, $\chi$ is a sum of pieces in which the cell was once uniform. Carry all projectors forward to the end of the run, by conjugating with the remaining steps. Number the querying steps from 0 to $Q'-1$. Let $X^{(i)}$ say that step $i$ queries $z$, with $X^{(-1)}=0$ and with $X^{(Q')}$ saying that $z$ is output. Let $P^{(i)}$ say that cell $z$ is uniform before step $i$, or at the end for $i=Q'$. The steps use the cells only as controls, so they keep the space in which cell $z$ holds $c$, and there $\Vert P^{(i)}v\Vert^2\le 2^{-n}\Vert v\Vert^2$.

We have $\phi=P^{(0)}\phi$. Step $i$ acts on cell $z$ only where $X^{(i)}$ holds, so $X^{(i)}$ commutes with $P^{(i)}$ and $P^{(i+1)}$, and these agree on the range of $1-X^{(i)}$. Also $X^{(Q')}$ commutes with $P^{(Q')}$, and $\Pi_z\le X^{(Q')}$. Put $\phi_{-1}=0$ and $\phi_i=(1-P^{(i)})\phi+P^{(i)}X^{(i)}\phi$. Since $\phi_{i-1}=\phi-P^{(i-1)}(1-X^{(i-1)})\phi=\phi-P^{(i)}(1-X^{(i-1)})\phi$, we get

```math
\phi_i-\phi_{i-1}=P^{(i)}(X^{(i)}-X^{(i-1)})\phi,\qquad\Pi_z\phi_{Q'}=\chi.
```

Before step $i$, expand the cells in the Fourier basis. A branch that has made $j$ queries has at most $j$ cells that are not uniform, and it asks for at most one point at step $i$. The two parts of $\phi_i$ are orthogonal, so $\sum_z\Vert\phi_i\Vert^2\le Q+1$. And a branch makes at most $Q$ queries and one output, so $`\sum_{i,z}\Vert X^{(i)}\phi\Vert^2\le Q+1`$.

To keep the table to $2Q+1$ entries, the effect below uses $P^{(i)}$ and $\Pi_z$ together with the condition that at most $Q$ other cells are not uniform at their time. At time $t_i$ this condition holds on $\phi$, and it commutes with $P^{(i)}$, $X^{(i)}$ and $X^{(i-1)}$, which then read no other cell. So it holds on $\phi_i-\phi_{i-1}$, and at the end on $\phi_{Q'}$ and $\chi$. It can only shorten $P^{(i)}v$. The flow and the bounds below are therefore the same with it.

*An effect that detects them.* Work on lists $(v_0,\ldots,v_T)$ with one state for each time. Let $t_i$ be the time of $P^{(i)}$, put $y=2/T$, and define $`\mathcal{H}=C^{*}C`$ by

```math
\Vert Cv\Vert^2=\sum_t\Vert v_t-v_{t-1}\Vert^2+\Vert(1-\Pi_z)v_T\Vert^2+y\sum_i\Vert P^{(i)}v_{t_i}\Vert^2.
```

Let $\mathcal{J}$ map a state to the constant list, divided by $\sqrt{T+1}$. Then $`\mathcal{F}=\tau\mathcal{J}^{*}(\mathcal{H}+\tau)^{-1}\mathcal{J}`$ has mean $`\min_u(\Vert\mathcal{J}\chi-C^{*}u\Vert^2+\tau\Vert u\Vert^2)`$ on $\chi$. Think of $u$ as a flow along the list, whose net outflow at each time is to be $\chi/(T+1)$. Feed in $`\phi_i-\phi_{i-1}`$ at time $t_i$, through the term of $P^{(i)}$, at a cost of $\Vert(X^{(i)}-X^{(i-1)})\phi\Vert^2/y$. Take out $`(1-\Pi_z)\phi_{Q'}`$ at the end. The edge into time $t$ then carries $\phi_i-t\chi/(T+1)$, for the last $i$ with $`t_i<t`$. Scaled by $\sqrt{T+1}$, this gives $`\mathcal{J}\chi=C^{*}u`$, with

```math
\sum_z\Vert u\Vert^2\le(T+1)\big(2T(Q+2)+4(Q+1)/y+Q+1\big)\le 4.1(Q+2)T^2.
```

So with $`\tau=e^{*}/(16.4(Q+2)T^2)`$, the means of $\mathcal{F}$ on the states $\chi$ sum to at most $`e^{*}/4`$. On a state $v$ at fixed $c$ in the range of $\Pi_z$, only the last term of $\Vert C\mathcal{J}v\Vert^2$ is left, and $1-\tau/(h+\tau)\le h/\tau$. So $1-\mathcal{F}$ has mean at most $y(Q'+1)2^{-n}\Vert v\Vert^2/((T+1)\tau)$, which over a total mass $`e^{*}`$ is at most $32.8(Q+2)(Q'+1)2^{-n}$.

*Running it.* Let an ancilla pick the even differences, the odd ones, the end or the $P^{(i)}$, with weights $2,2,1,y$ out of $5+y$. Each choice is a projector on lists, since a family of disjoint differences has $\sum\Vert v_t-v_{t-1}\Vert^2=2\Vert Y'v\Vert^2$ for a projector $Y'$. So $\mathcal{H}/(5+y)=\Pi'Y\Pi'$, where $\Pi'$ projects onto the ancilla's state and $Y$ is the controlled projector. If each $v_t$ is kept as it stands at time $t$, the reflection in $Y$ compares neighboring times by one step of $\mathcal{A}$ and its inverse. Let $\mathcal{J}$ also prepare the ancilla, and let $W=(2\Pi'-1)(1-2Y)$. By Jordan's lemma, an eigenvector of $\mathcal{H}$ with eigenvalue $h$ is an equal mix of eigenvectors of $W$ with eigenvalues $e^{\pm i\vartheta}$, where $2-2\cos\vartheta=4h/(5+y)$. With $(1-\lambda)^2=4\lambda\tau/(5+y)$, the operator $K=(1-\lambda)\sum_m\lambda^mW^m$ scales its squared norm by

```math
\frac{(1-\lambda)^2}{(1-\lambda)^2+\lambda(2-2\cos\vartheta)}=\frac{\tau}{\tau+h}.
```

So $`\mathcal{F}=\mathcal{J}^{*}K^{*}K\mathcal{J}`$. To apply $K$, prepare a register with amplitudes proportional to $\lambda^{m/2}$, apply $W^m$, and project back onto the register's state. Stopping at $`m<M`$, with $\lambda^M\le e^{-5}$, multiplies $K$ by $(1-\lambda^MW^M)/(1-\lambda^M)$, a function of $W$ of modulus between 1 and $(1+e^{-5})/(1-e^{-5})$. This gives an effect $\tilde{\mathcal{F}}$ with $\mathcal{F}\le\tilde{\mathcal{F}}\le 1.03\mathcal{F}$, from $`M\le 22.8\sqrt{Q+2}\,T/\sqrt{e^{*}}`$ powers of two steps each. The run of $\mathcal{A}$ and the map $\mathcal{J}$ add at most $3T$ steps.

Take $\mathcal{E}=1-\tilde{\mathcal{F}}$. It accepts a real sample with probability at least $`g_0^2e^{*}(1-1.03/4)`$, and a uniform one with probability at most $32.8(Q+2)(Q'+1)2^{-n}$, each up to $e_T/2$. $\square$

The same instance covers Theorem 9's other case, the very short kernel vector $(v',v_2)$ from a programmed point. Test whether all coefficients of $`b^{*}v'`$ are within $q/8$ of zero. For a real sample, each is a sum of the independent coefficients of $s$ and $e$ with weights of norm at most $2R_x+16$, so it passes by Hoeffding's bound. For a uniform one, $v'$ has a nonzero entry, which vanishes on at most 158 slots by Lemma 2. Then 98 coefficients of $`b^{*}v'`$ are independent and uniform, and the test passes with probability about $4^{-98}$. So this case has probability at most $e_L(T)+2^{-195}$.

## Appendix B. The sampler in integers

These are the rules at the parameters of Section 7. New letters are local, and the bit shift $\gg$ rounds down. The inner product is scaled to the integer form

```math
\langle y,y'\rangle=2^{28}\,y_0\cdot y'_0+5\,(y_1\cdot y'_1+y_2\cdot y'_2),
```

and so are $V$, $a$, $G$ and $\Gamma$. Then $\rho(y)=2^{-\langle y,y\rangle/2^{30}}$.

**The exponential.** The function $\mathrm{ex}(e)$ is within 4.6 of $2^{31-e/2^{26}}$ on all inputs. Put $f=2^6(e\bmod 2^{26})$ and $y=c_7$. For $i=6,\ldots,0$, set $y\gets c_i-(yf\gg 32)$. Output $y\gg\min(e\gg 26,31)$. The coefficients $c_0,\ldots,c_7$ are $2^{31}$, 1488522228, 515882323, 119192779, 20649271, 2851416, 316243, 23239.

**The mask.** A coefficient $j$ of $y_0$ lies in $[-32,31]$. Its weights, out of $2^{32}$, are 1008713145, 848223203, 504356534, 212055801, 63044567, 13253488, 1970143, 207086, 15392, 809, 31 for $|j|=0,\ldots,10$, and 1 otherwise.

A coefficient of $y_1$ or $y_2$ is $\pm(2^{13}x+v)$, with a uniform sign and a uniform $v$ of 13 bits. The high part $x\in[0,32)$ has the weights $m_x$: 1786460909, 1438538982, 751114272, 254300168, 55826903, 7946881, 733511, 43901, 1704, 43, and then 1. Discard $-0$, and keep any other draw with probability $`n_{x,v}/2^{18}`$, where

```math
n_{x,v}=\min\big((\mathrm{ex}(5v(v+2^{14}x)\gg 4)\gg 13)+2,\ 2^{18}\big).
```

The value then has the integer weight $`m_xn_{x,v}`$, so $\varpi$ is known exactly. This loop is unbounded. An implementation that stops it after a fixed time adds the mass of the stopped runs to $d$.

A trial fails if $\Vert y\Vert>2^{20}$. This keeps the coefficients of $`x^{*}y`$ in Section 4 below $2^{33.1}$, so two word-size moduli give $G$ exactly.

**A step.** Once per request, compute $V_4=V\gg 4$, the reciprocal $r_V=\lfloor 2^{57}/V_4\rfloor$, and $`i_E=\lfloor\sqrt{60647851967\,V_4}\rfloor`$, which approximates $2^{32}/E$.

At step $i$, put $`a=G_i-y_{0,i}V`$, and fail if $|a|\ge 2^{35}$. This loses nothing, because the line's center is then more than 56 steps away, $K$ vanishes on $[-32,31]$, and $w=0$. Otherwise round $a/V$ to an integer $c$, and compute what is left over:

```math
c=\big((a\gg 4)(r_V\gg 1)+2^{55}\big)\gg 56,\qquad a'=(a-cV)\gg 4,\qquad c'=\big(((a')^2\gg 20)\,r_V\gg 37\big)+2.
```

The weight $2^{32}g(j)/E$ is then approximated by $\mathrm{tm}(j+c)$, where

```math
\mathrm{tm}(u)=\big(\mathrm{ex}(\min(V_4u^2+2a'u+c',\ 2^{31}-1))\,i_E\big)\gg 31.
```

The forward table scales this by $2/(1+\varepsilon)$ and errs upward, while the backward table errs downward:

```math
2^{32}h(j)=(4278571057\,\mathrm{tm}(j+c)\gg 31)+256,
```

```math
2^{32}K(u-c)=\max(\mathrm{tm}(u)-128,\ 0)\qquad(1\le|u|\le 8).
```

The rest of $K$'s mass goes to the mode, $u=0$.

**The exact test.** Work with 192-bit mantissas. Let $\mathrm{den}$ be the product of the integer weights of $y$ and of the $h$ that were used. Let $\mathrm{num}$ be the product of the integer weights of $K$, of $2^{-\langle z,z\rangle/2^{30}}$ from a series of 42 terms, and of a constant that holds the normalizers: $2^{207528}$ times the hexadecimal fraction `0x0.e696a513bb6dd5d9e13aba032886c73bf08cf7180c6d630d`. Draw a uniform 192-bit fraction $U$, and pass if $\lfloor U\cdot\mathrm{den}\rfloor+2\le\mathrm{num}$. Here $U$ times the mantissa of $\mathrm{den}$ is cut to 192 bits, and $\mathrm{num}$ is shifted to the exponent of $\mathrm{den}$.

The constant stands for the normalizer of $\varpi$ over that of $D$, times $(1-2^{-168})/W_0$, and we take this to define $W_0$. The margin of $2^{-168}$ keeps rounding from ever making the test too generous. This $W_0$ exceeds the product in Section 3, which is all that Theorem 1 needs, for the [bounds that we compute](../../code/keys/rerandomisable-lattice-signatures/tables.py) in interval arithmetic: $\nu_0\le 1.0300873$ and $\eta_K\le 2^{-18.294}$, with $\varepsilon=2^{32}/4278571057-1$.

**Errors.** At distance $t$ from the center, the exponent in $\mathrm{tm}$ errs by between $-(t^2+3|t|-0.9)$ and $2|t|+2.25$ units of $2^{-26}$, and $i_E$ errs by at most 23. So $\mathrm{tm}-2^{32}g/E\in[-76,44]$, which the margins 128 and 256 cover. (Lean proves the range $[-120,100]$, as `tm_near`, which they also cover.) The mode of $K$ gains at most $16\cdot 256\cdot 2^{-32}$, plus the tails and the deviation of $\sum g$ from $E$, and this gives $\eta_K$. The eight weights $h$ of one parity gain at most $8\cdot 346\cdot 2^{-32}\le(\varepsilon-\varepsilon_0)/(1+\varepsilon)$, so they still sum to at most 1.

The test's 9,000 or so truncated products err by less than $2^{-174}$, well within its margin of $2^{-168}$. Under $D$, the mass outside the mask's support is below $2^{-248}$, and that of $\Vert y\Vert>2^{20}$ is below $2^{-500}$. Together, $d\le 2^{-167.9}$.

**Encoding.** One stream of range asymmetric numeral systems (rANS) holds $z_0$, then the high parts $j=z_1\gg 12\in[-16,15]$, and then the hints $h\in[-4,3]$. Each alphabet has model weights $p$.

- For $z_0$, they come from $\rho$.
- For $j$, they are the mass of a Gaussian of width $\sigma$ on $`[2^{12}j-\frac{1}{2},\ 2^{12}(j+1)-\frac{1}{2})`$.
- A hint is coded in one of 16 contexts, $b=\lfloor 16(\mathrm{Lo}+\gamma/2+1)/(\gamma+2)\rfloor$, where $\mathrm{Lo}$ is the low part of its coefficient of $`Az_1-z_0\,rk`$. Then $`p=\sum_{i<8}\Pr[|\sigma Z/\gamma+u_i-h|<\frac{1}{2}]`$, for a standard normal $Z$ and $u_i=(16b+2i+1)/256-\frac{1}{2}$.

Symbol $s$ gets the frequency $f_s=\max(1,\lfloor 2^{15}p/\sum p\rceil)$, and the first of the largest is adjusted so that they sum to $2^{15}$. Let $F_s$ be the sum of the frequencies before $s$. The decoder's state $x$ starts as four big-endian bytes, and must lie in $[2^{23},2^{31})$. The next symbol is the $s$ with $`F_s\le x\bmod 2^{15}<F_{s+1}`$. Set $x\gets f_s(x\gg 15)+(x\bmod 2^{15})-F_s$, and shift in bytes while $`x<2^{23}`$. The state must end at $2^{23}$, and the padding is zeros. The verifier must reject any encoding but the canonical one, or third parties could re-encode signatures.

We leave open the choice of $H$, the expansion of the matrix, and the packing of bits.
