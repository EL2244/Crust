# A signature with shifted keys whose only lattice assumption is Module-LWE

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, each spend is signed under a freshly shifted copy of the owner's key, so that [no later reader can tell whose key it is](../../goals.md#r19). [Our key shift for ML-DSA-87](stock-verifier-key-shift.md), which we call the *base scheme* here, does this job with lattices. A *device* that holds only a seed signs, and the *host*, the untrusted computer that drives it, shifts both the key and the signature. As with ML-DSA itself, unforgeability rests on Module-LWE and on SelfTargetMSIS, a problem that combines a lattice with the hash function. Strong unforgeability adds Module-SIS.

For ordinary signatures, [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) show with Dilithium-QROM that larger parameters buy a proof from Module-LWE alone. Can the base scheme make the same trade? The two aims pull against each other. Such a proof needs signatures that are very short compared with the modulus, and a shift wide enough to hide the key statistically makes them long.

There is room for both. With a 43.5-bit modulus in place of ML-DSA's 23 bits, forgery reduces to decision Module-LWE and hash collisions (Theorem A), and shifted keys stay unlinkable (Theorem B). Both theorems cover quantum attackers in the random-oracle model, and the reduction runs the forger only once. A key and its signature take 14.6 to 22.5 kB, against 7.2 kB in the base scheme and 96 bytes in Tachyon, and the verifier is no longer the standard one.

## The idea

All keys share one $k\times l$ matrix $A$ of polynomials modulo $q$, and a key is $t=As_1+s_2$ for short secrets $s_1,s_2$. As in ML-DSA, the signer hashes a commitment $w$ with the message to get a challenge $c$, and gives a short response $z$ such that $Az-ct$ is close to $w$. The host draws a *shift* $r$, publishes a rounding of $t+Ar$, and replaces $z$ by $z+cr$. The two changes cancel in $Az-ct$. The host's *spend proof* then shows in zero knowledge that the published key comes from the owner's key by a shift within range.

Given $r$, we can undo the shift on any forgery. The base scheme's proof also simulates the device, and uses Module-LWE to replace $t$ by a uniform vector. What is left for the forger is the *self-target problem*, SelfTargetMSIS: find a message, a commitment $w$ and short $x_1,x_2$ such that

```math
Ax_1+x_2-ct=w,\qquad c=\mathrm{hash}(\text{message},w).
```

### One challenge for each commitment

Suppose that for each $w$, at most one challenge had a short answer at all. We call such a key *binding*. Even a forger with unlimited computation would then have to keep hashing until some commitment happened to draw its one answerable challenge. With $2^{256}$ challenges, that search takes about $2^{128}$ quantum queries.

A key can be made binding by hiding a short relation among the rows of $A$. Try it with integers modulo 1,009 in place of polynomials. Let $A$ be the column $`(a,\,2a+1)`$, so that twice its first row minus its second is just $-1$, and take that combination of the two rows of the equation. If the entries of $x_1$ and $x_2$ are at most 10 in size, then $Ax_1+x_2$ contributes at most 40. Say that the same combination of $t$ comes to 300, and that the challenges are 0, 1 and 2. Then $ct$ contributes 0, 300 or 600, and these are too far apart for terms of size 40 to make up the difference. Whatever $w$ is, at most one challenge fits.

A matrix whose last row is a short combination of the others, plus a small error, is exactly a Module-LWE instance. So the reduction *plants* its own input as the matrix $A$, and runs the forger. If the input is uniform, the forger faces the real self-target problem. If it is a Module-LWE instance, the key is almost surely binding at our parameters, and the forger can do no better than search. A good forger therefore tells the two apart (Lemma 1). The planted matrix exists only in the proof; the real one is expanded from a public constant.

Module-SIS reduces to the same problem by the usual argument that a short kernel vector distinguishes LWE samples from uniform ones (Lemma 2).

### Making room for the shift

To hide the key, the shift must carry more entropy than the shifted key and its signature reveal. Take set II, the middle one of our three parameter sets. Its shift has 2,560 coefficients of 24 bits, or 61,440 bits in all. The shifted key takes 57,474 of them, and our bound charges 3,376 for the signature, which leaves about 590 to spare.

Once the verifier allows for that shift and for rounding, a forger's $x_1$ can have coefficients up to about $2^{29}$, and its $x_2$ up to about $2^{31}$. Dilithium-QROM shows that a uniform key is binding by counting short vectors, and for a square matrix that count needs $q$ to exceed the product of the two bounds. With a planted matrix, we manage with a modulus about $2^{13}$ times the larger one.

The planted combination is now a polynomial with 512 coefficients. For a typical planted secret, the differences a forger can produce in that combination occupy at most about $0.266^{512}$ of the space by volume, as though each coefficient were limited to a quarter of its range. That is not short, but it is small enough to absorb a union bound over all $2^{513}$ pairs of challenges. On average over the planted secret, the probability that the key fails to bind is at most $2^{-456}$. For ML-DSA-87's parameters, [the same formula](../../code/keys/rerandomized-lattice-signature/bounds.py) produces about 200 instead of 0.266, and the bound is then vacuous.

The volume argument and the bound on quantum search are proved in [a supplement](../signing/module-lwe-signature-lemmas.md).

## What it costs

We take the ring and modulus of [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968), who study Module-LWE at them. The ring has degree 512 and, like ML-DSA's, splits completely, so multiplication can use the number-theoretic transform.

The proof calls on Module-LWE twice, once for the key and once for the planted matrix. The table lists the BKZ block sizes that the [core-SVP estimate](../../conventions.md#lattices) gives for the primal attack on both problems. [We compute them](../../code/keys/rerandomized-lattice-signature/block_sizes.py) with the number of samples chosen optimally, as in the Dilithium specification. Jackson, Miller and Wang report higher figures of 605 and 794 for ranks 4 and 5. Our script gets within 2 of those figures if it keeps all the rows of their taller matrices and uses $\eta$ itself as the standard deviation.

| | Base scheme | Set I | Set II | Set III |
|-|-|-|-|-|
| Shifted key and signature | 7.2 kB | 14.6 kB | 16.7 kB | 22.5 kB |
| Device's reply to the host | 4.3 kB | 7.7 kB | 9.0 kB | 12.2 kB |
| Block size, key | 863 | 609 | 609 | 1,034 |
| Block size, planted matrix | not used | 452 | 609 | 941 |
| Linking bound per shifted key | $2^{-140}$ | $2^{-174}$ | $2^{-191}$ | $2^{-277}$ |

Only set III reaches the base scheme's block size, and it takes about three times the bytes. Set II sits just under ML-DSA-65's 624, and has the simplest assumption: its planted problem is the key's own problem with one sample fewer, so everything rests on the key looking uniform. Set I saves a row of $A$, which lowers the planted problem's block size to 452, against 423 for ML-DSA-44.

The byte counts use whole bits per coefficient, as ML-DSA does. The tighter encoding of Appendix A.1 gives 14.2, 16.6 and 22.3 kB, against an estimated 6.9 kB for the base scheme with an entropy coder. Every column leaves out a 32-byte tag that binds the spend to its note (the coin spent).

The linking bound is the advantage of an observer of unlimited computing power in distinguishing owners, or [spends from outputs](../../goals.md#r14), given the shifted key, the signature and the tag, if host and device use true randomness and the tag is a uniform string. The spend proof contributes a separate simulation error. The bound holds for fewer than $2^{64}$ keys and for every matrix outside a fraction $2^{-20}$. In the actual scheme, the randomness and the tag come from hashing fresh 512-bit strings, and this adds a term that increases with the observer's hash queries. For one spend, that term crosses $2^{-174}$ at about $2^{78}$ queries, and past that point the bounds of the three sets are essentially the same.

### Could it be smaller?

Binding needs the rounding errors to be a tiny fraction of $q$. With our norm tests, a shifted key therefore keeps about 19 bits per coefficient, against 10 in the base scheme. The linking bound then needs the response to carry more bits than the key. Testing Euclidean norms, filtering the challenges and allowing more hints might shorten both, and we leave that open.

## Where it stops

**The matrix is part of the experiment.** The base scheme's assumptions can be read as statements about one fixed matrix. Our reduction replaces the matrix, so it must program the hash that expands $A$, and it gives no statement about a fixed one. Any precomputation on $A$ counts toward the attacker's work, and choosing the public constant among $2^x$ candidates costs a factor $2^x$.

**The instances differ from ML-DSA's.** There are fewer assumptions, but they concern Module-LWE at our parameters, and we show no implication between these problems and ML-DSA's. The block sizes describe the problems themselves. The reduction, like the base scheme's, also loses a factor linear in the number of keys. Appendix A.4 shows what that factor and the reduction's running time do to the bound.

**Signatures stay outside the circuit.** Theorem A takes the spend proof's witness as given, or as supplied by a straight-line extractor, and covers signatures that the verifier checks directly. A [recursive proof](../../07-recursion.md) that absorbed them would compute the challenge hash in a circuit, which leaves the random-oracle model. Security against theft would then rest on the two assumptions in Appendix D.

**Each shifted key signs once.** Unlinkability is proved for one reply per shifted key, with fresh randomness at the host and a secret channel to the device, as in the base scheme.

The theorems cover a single signer that runs without faults. The costs above are bytes only, and leave out the device's cycles and the spend proof's circuit.

## Appendix A. Statements and proofs

We keep the notation and the games of [the base scheme's page](stock-verifier-key-shift.md), the *base page* for short, except that $M$, $J$, $Z$, $p$ and $\lambda$ are defined afresh. We write $|\cdot|$ for the centered sup norm of a vector, and $\mathrm{e}$ for Euler's number.

The decision problem $\mathrm{MLWE}(a,b,\eta)$ has $a$ samples, rank $b$, and secret and error coefficients uniform on $[-\eta,\eta]$. A higher rank or fewer samples never makes it easier (Lemma 1 of [the supplement](../signing/module-lwe-signature-lemmas.md)).

### A.1 The scheme

Let $n$ be a power of two and $q\equiv 1\pmod{2n}$ a prime, and work in $`R_q=\mathbb{Z}_q[x]/(x^n+1)`$. The $n$ roots of $x^n+1$ modulo $q$ are called *slots*. The shared matrix $A\in R_q^{k\times l}$, with $k\ge 2$, is $`\mathrm{ExpandA}(\rho^{*})`$ for a network constant $`\rho^{*}`$. Challenges come from the set $`B_{\tau}`$ of polynomials with $\tau$ coefficients $\pm 1$ and the rest zero. Secrets have coefficients uniform on $[-\eta,\eta]$, and $\beta=\tau\eta$.

There are two roundings. Commitments are rounded in steps of $2\gamma_2$, where $q-1=2\gamma_2M$ and $M\ge 3$. The functions Hi, Lo and UseHint are HighBits, LowBits and UseHint of FIPS 204, with $M$ possible high parts where ML-DSA-87 has 16. So a commitment $w$ lies in $W=[0,M-1]^{kn}$, and stands for $\mathrm{rep}(w)=2\gamma_2w$. Keys are rounded in steps of $\Delta=2E_0$, to a high part in the interval $T=[0,|T|-1]$.

1. **Shift the key (Rand).** The host draws $r$ with coefficients uniform on $[-B,B-1]$, until $t+Ar=\Delta t_1+e\bmod q$ for some $t_1\in T^{kn}$ and $e\in[-E_0,E_0-1]^{kn}$. The number of tries has a fixed cap, the same for all keys. The shifted key is $rk=t_1$. The spend proof's relation Rel is this equation, with the ranges of $r$ and $e$.
2. **Sign.** Let $\mu$ be the digest of $rk$ and the message. In each *trial*, the device draws a mask $y$ with coefficients uniform on $(-g,g]$. It computes $w=\mathrm{Hi}(Ay)$, a digest $\tilde{c}=H(\mu,w)$ of $\lambda_c=512$ bits, the challenge $c=\mathrm{ch}(\tilde{c})$, and $z=y+cs_1$. It replies with $(\tilde{c},z)$ from the first trial in which $`|z|<g-\beta`$ and $`|\mathrm{Lo}(Ay-cs_2)|<\gamma_2-\beta`$, and gives up after $L=64$ trials.
3. **Shift the response.** The host computes $z'=z+cr$ and $`v^{*}=Az'-\Delta ct_1`$. The *hints* $h$ mark the coefficients at which $`\mathrm{Hi}(v^{*})`$ differs from $w=\mathrm{Hi}(Az-ct)$. The signature is $\Sigma=(\tilde{c},z',h)$.
4. **Test (Acc).** The host publishes $\Sigma$ if $|z'|\le Z$, there are at most $\omega$ hints, and the vector $z'$ is nonzero in every slot. Otherwise it *redraws*, starting again from a new $r$.
5. **Verify.** The verifier accepts if $t_1\in T^{kn}$, $|z'|\le Z$, there are at most $\omega$ hints, and $`\tilde{c}=H(\mu,\mathrm{UseHint}(h,v^{*}))`$.

The rest is as in Section G of the base page, including the derivation of keys and masks from the seed, and the rules for hosts. Here the oracles are separated by prefixes.

**Encoding.** Each polynomial of $t_1$ or $z'$ is written as one integer, in base $|T|$ or $2Z+1$. The hints are written as their rank among the sets of size at most $\omega$. Integers out of range and wrong lengths are refused, so decoding is injective.

**Sampling.** The width $g$ is a power of two, so masks are read directly from bits. The matrix, secrets and shifts are sampled by rejection. The map ch is ML-DSA's shuffle, which is uniform on $`B_{\tau}`$ for any $n$ (see the proof of Lemma 14 of the base page). Each random stream is cut where the probability of running out is below $2^{-6000}$, and the constants below absorb this.

**Conditions on the parameters.** We require that $2^J$ divide both $M$ and $|T|$, for an integer $J\ge 1$, and that

```math
\Delta|T|\le q,\qquad\tau E_0<\gamma_2,\qquad\beta<\min(g,\gamma_2),\qquad\gamma_2+\tau E_0<q/2,
```

```math
2g<q,\qquad 4Z<q,\qquad\max(2B,\,4E_0,\,4\gamma_2)\le q.
```

**What carries over.** The base page's lemmas on rounding and simulation (Lemmas 9 and 11) hold with $M$ high parts and degree $n$, the second without its step of halving the mask. Its lemmas on the spread of commitments and on derived randomness (Lemmas 12 and 13) hold unchanged, since $Ll\le 2^{16}$.

Its Lemma 10 bounds the vector that a forgery yields, and now holds with boxes in place of cubes. A valid signature gives a solution for the shifted key in

```math
V=\{|x_1|\le Z,\ |x_2|\le 2\gamma_2+1\}.
```

Undoing the shift adds $|cr|\le\tau B$ to the first bound and $|ce|\le\tau E_0$ to the second, which gives the box $\Gamma'$. The argument for many keys adds $|cs|\le\beta$ to both. So the self-target problem is posed on the box $`\Gamma=\{|x_1|\le z_1,\ |x_2|\le z_2\}`$, where

```math
z_1=Z+\tau B+\beta,\qquad z_2=2\gamma_2+1+\tau E_0+\beta.
```

### A.2 The self-target problem

A solver is given a uniform $A$ and a uniform key $t^{\circ}$. We write $`\varepsilon_{\mathrm{ST}}(\Gamma)`$ for its probability of finding $\mu$, $w$ and $(x_1,x_2)\in\Gamma$ with

```math
Ax_1+x_2-\mathrm{ch}(H(\mu,w))\,t^{\circ}=\mathrm{rep}(w).
```

The hash has two layers, $H$ and ch, and the solver may query both. The planted secret has its own range $\eta'$, which appears only in the proof.

**Lemma 1 (self-target problem).** Let ch have independent uniform values in $`B_{\tau}`$, let $H$ be a random oracle queried as the usual XOR oracle, and let $`2^{\lambda_c}\ge 2^{64}|B_{\tau}|`$. For an integer $\eta'\ge 1$, let $\varphi(u)$ be the average of $\exp(ui^2)$ over the integers $|i|\le\eta'$. For any $\lambda>0$, put

```math
p=|B_{\tau}|^2\left(\frac{4\sqrt{\mathrm{e}(k+l+1)}}{q}\right)^{n}\left(\frac{n}{2\mathrm{e}\lambda}\right)^{n/2}\exp\big(\lambda(z_2^2+\tau/4)\big)\,\varphi(\lambda z_2^2)^{(k-1)n}\,\varphi(\lambda z_1^2)^{ln}.
```

Then a solver with $Q$ quantum queries to $H$, and any number to ch, has

```math
\varepsilon_{\mathrm{ST}}(\Gamma)\le\mathrm{Adv}_{\mathrm{MLWE}(l,k-1,\eta')}+p+\frac{2(1+\sqrt{2}\,Q)^2}{|B_{\tau}|}+|B_{\tau}|\exp(-2^{64}/3),
```

where the advantage is that of a distinguisher that runs the solver once and answers its queries from random oracles of its own.

The four terms are the solver's four ways to win: it notices the planted matrix, the key fails to bind, its search succeeds, or ch happens to favor some challenge.

*Proof.* On input $(\mathbf{C},\mathbf{b})$, the distinguisher puts $A=[\mathbf{C}\mid\mathbf{b}]^{\top}$, draws a uniform $t^{\circ}$, runs the solver and checks its output. A uniform input gives the real game. It remains to bound the solver's success when $\mathbf{b}=\mathbf{Cs}+\mathbf{e}$.

*Binding.* In that case the rows of $[I\mid A]$ have a short combination,

```math
(\mathbf{s},-1)^{\top}[I\mid A]=(\mathbf{s},-1,-\mathbf{e})^{\top}.
```

Apply the binding theorem, Theorem 3 of [the supplement](../signing/module-lwe-signature-lemmas.md), at the entry $-1$. It says that each $w$ has at most one answerable challenge, except with probability over $t^{\circ}$ at most

```math
|B_{\tau}|^2\left(\frac{4\sqrt{\mathrm{e}(k+l+1)}\;\ell}{q}\right)^{n},\qquad\ell^2=z_2^2\,(\Vert\mathbf{s}\Vert_2^2+1)+z_1^2\,\Vert\mathbf{e}\Vert_2^2+\tau/4.
```

To average this over $(\mathbf{s},\mathbf{e})$, use $x^{n/2}\le(n/(2\mathrm{e}\lambda))^{n/2}\exp(\lambda x)$ at $x=\ell^2$. The exponential factors over the independent coefficients of $\mathbf{s}$ and $\mathbf{e}$, and the average is at most $p$.

*Search.* Each challenge has at least $2^{64}$ preimages under ch on average. By a Chernoff bound and a union bound, no challenge takes more than a fraction $`2/|B_{\tau}|`$ of the digests, except with the probability in the last term. Fix such a ch, a binding key and the other oracles. At each input $(\mu,w)$, the winning values of $H$ are preimages of a single challenge. The search bound, Theorem 8 of the supplement, now gives the third term. By Example 7 there, it also covers the solvers that the base page builds, which answer programmed points from a table. ∎

The fraction in the binding bound is the 0.266 that we met for set II. Set III needs the averaging step: its bound is only about $2^{-9}$ for the longest planted secret, and $2^{-256}$ on average.

### A.3 Kernel vectors

Two signatures under one shifted key, with the same commitment and challenge, differ by a short kernel vector. We write $`\varepsilon_{\mathrm{ker}}`$ for the probability of finding a nonzero $x\in V-V$ with $Ax_1+x_2=0$, which is a Module-SIS problem. Its reduction from Module-LWE is folklore. The one point that needs care in a split ring is that $x_1$ may vanish in many slots.

**Lemma 2 (kernel vectors).** Put

```math
X^2=n\big(k(4\gamma_2+2)^2+l(2Z)^2\big),\qquad b_0=\eta'X\sqrt{2\ln(2^{65}n)},\qquad d=\lfloor n\log_q(2Z\sqrt{n})\rfloor.
```

Suppose that $`d<n`$ and $`2b_0+1<q`$, and let $\delta_2=((2b_0+1)/q)^{n-d}$. Then

```math
\varepsilon_{\mathrm{ker}}\,(1-2^{-64}-\delta_2)\le\mathrm{Adv}_{\mathrm{MLWE}(l,k,\eta')},
```

and a distinguisher for this problem gives one for $\mathrm{MLWE}(l,k-1,\eta')$.

*Proof.* On input $(\mathbf{C},\mathbf{b})$, run the solver with $A=\mathbf{C}^{\top}$. Output 1 if it finds a kernel vector $x$ and $|\mathbf{b}^{\top}x_1|\le b_0$.

If $\mathbf{b}=\mathbf{Cs}+\mathbf{e}$, then $\mathbf{b}^{\top}x_1=\mathbf{e}^{\top}x_1-\mathbf{s}^{\top}x_2$. Here $(\mathbf{s},\mathbf{e})$ is independent of $x$, and $\Vert x\Vert_2\le X$. By Hoeffding's inequality on each coefficient, the test fails with probability at most $2^{-64}$.

Now let $\mathbf{b}$ be uniform. Both parts of $x$ are below $q$ in size, so $x_1\ne 0\bmod q$. A nonzero polynomial of length at most $2Z\sqrt{n}$ vanishes in at most $d$ slots (Lemma 3 of the base page). So $\mathbf{b}^{\top}x_1$ is uniform on an ideal of dimension at least $n-d$, which projects bijectively onto as many coefficients as its dimension. The test passes with probability at most $\delta_2$. Finally, a higher rank never makes Module-LWE easier. ∎

### A.4 Unforgeability

In *host forgery*, a malicious host chooses its shifts, resets devices and sees the outcome of every trial. It wins with a signature, under a shift of an uncorrupted key, on a message that the owner never approved. *One-more forgery* and *third-party forgery* are the two forms of strong unforgeability, against the host and against outsiders. Section B of [the base page](stock-verifier-key-shift.md) defines all three.

Three terms come from that page. The probability of a hash collision is $`\varepsilon_{\mathrm{cr}}`$, and the error in simulating the device is $`\varepsilon_{\mathrm{prog}}`$. Deriving randomness from $N_s$ seeds of $\lambda_s$ bits, for $q_t$ keys and requests in all, costs

```math
\varepsilon_{\mathrm{coin}}=17Q^2\,(N_s2^{-\lambda_s}+9q_t2^{-512}),
```

and $`\varepsilon^1_{\mathrm{coin}}`$ is its value for one seed.

**Theorem A (forgery).** Model $H$, ch, ExpandA and the hashes that derive keys and masks as quantum random oracles. The hashes of keys and messages need only resist collisions. Let the forger hand over the witness of Rel, or let a straight-line extractor supply it, at that extractor's error. Then Theorems 1 to 3 of the base page hold with $`\varepsilon_{\mathrm{key}}=\mathrm{Adv}_{\mathrm{MLWE}(k,l,\eta)}`$, with $`\varepsilon_{\mathrm{ST}}`$ bounded by Lemma 1, and with $`\varepsilon_{\mathrm{ker}}`$ bounded by Lemma 2.

In particular, take a set of Appendix B, $N$ keys, and $Q\le 2^{256}$ queries, honest ones included. If seeds can be corrupted only before the game, host forgery has probability at most

```math
\varepsilon_{\mathrm{cr}}+\varepsilon_{\mathrm{coin}}+16N\,\mathrm{Adv}_{\mathrm{MLWE}(k,l,\eta)}+8\,\mathrm{Adv}_{\mathrm{MLWE}(l,k-1,\eta')}+8p+\frac{16(1+\sqrt{2}\,Q)^2}{|B_{\tau}|}+2^{-5000}.
```

If they can be corrupted adaptively, the bound is

```math
\varepsilon_{\mathrm{cr}}+N\varepsilon^1_{\mathrm{coin}}+2N(\varepsilon_{\mathrm{prog}}+\varepsilon_{\mathrm{key}}+\varepsilon_{\mathrm{ST}}).
```

One-more and third-party forgery add $`\varepsilon_{\mathrm{ker}}`$.

*Proof.* The lemmas that carry over in Appendix A.1 supply the hypotheses of those theorems, and we substitute Lemmas 1 and 2. The order of the steps matters. Simulating the device needs its commitments to be well spread, which is proved for a uniform $A$, and that step is complete before the planted matrix enters. In all three sets, two commitments collide with mean probability [below $2^{-31000}$](../../code/keys/rerandomized-lattice-signature/bounds-8.out), so the simulation errors fit inside the term $2^{-5000}$. ∎

As in the base scheme, the terms that do not involve lattices have limits of their own. With 256-bit digests of keys and messages, collisions make the bound vacuous from about $Q=2^{85}$. With $2^{30}$ seeds of 256 bits, $`\varepsilon_{\mathrm{coin}}`$ reaches 1 near $2^{111}$. The search term alone reaches 1 at $2^{125.7}$, or at $2^{111.7}$ with adaptive corruption among $2^{30}$ keys. The extractor's error, which these bounds leave out, gives out sooner, at $2^{64.3}$ queries for the base scheme's spend proof when it is not merged.

The lattice terms have limits too. As in Section H of the base page, model each advantage as running time divided by the quantum core-SVP cost, and keep $N=2^{30}$. The reduction runs in time about $Q$ if it has oracles of its own, and memory that can be read in superposition. Without such oracles it simulates them all, $H$ and ch included, by about $4Q^2$ multiplications, each counted as one operation. Without such memory it passes over the programmed points at every query, which takes at most $Q^2$ steps. [The table](../../code/keys/rerandomized-lattice-signature/block_sizes.out) gives $\log_2Q$ at which the lattice terms of each bound on host forgery together reach 1.

| Corruption, time of the reduction | Set I | Set II | Set III |
|-|-|-|-|
| Static, $Q$ | 116.8 | 127.4 | 240.0 |
| Adaptive, $Q$ | 88.8 | 129.4 | 218.4 |
| Static, $4Q^2$ | 57.4 | 62.7 | 119.0 |
| Adaptive, $4Q^2$ | 43.4 | 63.7 | 108.2 |

In the last two rows, sets I and II fall short of the $2^{64}$ queries of [profile P1](../../conventions.md#security-bounds). For the base scheme's Module-LWE term, those rows would read 96.5 and 98.

### A.5 Unlinkability

The proof uses no lattice assumption, and is that of [the base page](stock-verifier-key-shift.md). Theorem 4 there bounds the advantage per shifted key by

```math
2\bar{e}_1+2\bar{e}_U+3\bar{e}_X+\varepsilon_H.
```

The first three terms measure how far three things depend on the owner's key: the shifted key with its signature, the shifted key alone, and the rate at which the device's trials pass. The last allows for an observer who knows the whole table of $H$. The masking theorem, Theorem 5 there, bounds each of the three by Fourier analysis over the slots. We need two lemmas to apply it to the new parameters, and they use the notation of Sections E and F there.

The first lemma concerns the intervals in which high parts lie, $T$ for keys and $W_0$ for commitments. The masking theorem needs their Fourier transforms to decay, and measures this by two functions, dl and $\kappa$. Every factor of two in an interval's length contributes a cosine to its transform. Our lengths are multiples of $2^9$, so we have nine cosines to work with.

**Lemma 3 (intervals of length divisible by $2^J$).** Let $T$ and $W_0$ be intervals whose lengths are divisible by $2^J$, with $J\ge 1$. Then Lemma 5(b), (c) and Theorem 5 of the base page hold with

```math
\mathrm{dl}(d)=\exp(-J\pi^2\mu_d^2/2),\qquad\kappa(d)=\max_{1\le x\le d}q^{-x}\,\mathrm{cs}(x,J),
```

where $\mu_d^2=q^{-2d/n}$, and cs is the bound on sums of cosine products in Lemma 5(a) there.

*Proof.* Up to a translation, a uniform point of such an interval is $J$ fair bits plus $2^J$ times an independent integer. So its transform is at most $`\prod_{j<J}|\cos 2^j\pi x|`$ in modulus. Let $O$ be uniform on $\Delta T^n$, and put $P(a)=\prod_i|\cos(\pi a_i/q)|$. Then

```math
|\hat{O}(a)|\le\prod_{j<J}P(2^j\Delta a).
```

For a nonzero codeword $a$ on a set of $d$ slots, each factor is at most $\exp(-\pi^2\mu_d^2/2)$ by Lemma 3 of the base page, which gives dl. Multiplication by $2^j\Delta$ permutes these codewords. By the inequality of means, the sum of the products over them is therefore at most $\sum_aP(a)^J\le\mathrm{cs}(d,J)$, which gives $\kappa$. The rest of the proof of Lemma 5(b), (c) is unchanged, and Theorem 5 uses the decay only through those two statements. ∎

The second lemma checks that our scheme has the shape that the masking theorem asks for. Its factor $`L_{\mathrm{A}}`$ is the charge for what a signature reveals, $2^{3376}$ in set II.

**Lemma 4 (box conditions).** Take $N_1=2B$, $N_2=2E_0$, $W_0=[0,M-1]$, $\gamma=2\gamma_2$, $G_1=2(g-\beta)-1$, $G_2=2(\gamma_2-\beta)-1$ and

```math
L_{\mathrm{A}}=\left(\frac{2Z+1}{G_1}\right)^{ln}\sum_{i\le\omega}\binom{kn}{i}.
```

Then conditions (B1) to (B3) and G6 of the base page hold with $p_D=p_zp_X$, and its Theorem 5 bounds $`\bar{e}_1`$, $`\bar{e}_U`$ and $`\bar{e}_X`$ as in its Lemma 15.

*Proof.* The steps $\Delta$ and $\gamma$ are nonzero modulo the prime $q$, so they are units. Condition (B1) asks that the rounding intervals be disjoint modulo $q$. Those for keys tile $\Delta|T|\le q$ consecutive integers, and those for commitments lie inside the fibers of Hi. Condition (B2), that nothing wraps around, is $`\gamma_2+\tau E_0<q/2`$.

Condition (B3) counts the possible outputs $D=(t_1,z',w)$. If the cell of $D$ is nonempty, then $`w=\mathrm{Hi}(v^{*}-ce)`$ for some $e$ with $`|ce|<\gamma_2`$. By Lemma 9(e) of the base page, $`w=\mathrm{UseHint}(h,v^{*})`$, where $h$ marks the coefficients at which $`\mathrm{Hi}(v^{*})\ne w`$. So $D$ and $(rk,\Sigma)$ determine each other given $\tilde{c}$, and it is enough to count the pairs $(z',h)$ that pass Acc. The rest is the last two paragraphs of the proof of Lemma 15, which use no sizes. ∎

**Moments.** To evaluate the masking theorem, we must bound the number of codewords whose cosines are mostly near 1. Lemma 4(iii) of the base page does this from moments. For even $j$, the moment $m_j$ is $2^{-j}$ times the number of $j$-tuples of $2n$-th roots of unity in $`\mathbb{F}_q`$ that sum to zero. For our ring, [we count](../../code/keys/rerandomized-lattice-signature/moments.c) them exactly:

| $j$ | 2 | 4 | 6 | 8 |
|-|-|-|-|-|
| Tuples | 1,024 | 3,142,656 | 16,058,982,400 | 114,869,647,406,080 |

**Theorem B (unlinkability).** Take a set of Appendix B, with its value of $\varepsilon$, and $`N<2^{64}`$ keys independent of $A$. Let each host use fresh randomness, talk to its device over a secret channel, obtain one reply per shifted key, and form the tag as in Proposition 8(b) of the base page. Let the adversary hold all seeds and have unlimited computation. Let $q_c$ count the hosts' attempts, redrawn ones included, and let $q_F$ bound the quantum queries to the hashes that derive randomness, honest ones included, with $q_c\le q_F\le 2^{500}$. Then for all but a fraction $2^{-20}$ of matrices, its advantage in the real unlinkability game of the base page is at most

```math
\varepsilon\,q_c+13\,q_F\sqrt{q_c}\;2^{-256}.
```

*Proof.* Theorem 4 of the base page, with Lemmas 3 and 4 above, gives the first term, its Lemma 13(b) gives the second, and its Proposition 8(b) covers the tag. We split the exceptional fraction of matrices as in the proof of its Theorem 6. By its Lemma 12, $`\varepsilon_H<2^{-15000}`$ outside a fraction $2^{-100}$. Every term of $\varepsilon$ is evaluated in 192-bit interval arithmetic, keeping upper endpoints. ∎

At $q_c=1$, the second term exceeds set III's $\varepsilon$ from the first query. It passes set II's at $q_F=2^{61.3}$, and set I's at $2^{78.3}$.

The value $\varepsilon$ is a mean over $H$, ch and the keys, while a network has one $H$ and one ch. Let the keys be independent of ch, as keys derived from seeds are. The argument in Section H of the base page then applies. Here $e_1$ and $e_X$ come from averages of values below 2.04 and 1.03, so fixing $H$ and ch adds less than $2^{-222}$ in the mean. As a mean over the keys, $\varepsilon$ then stands in sets I and II for all but a fraction $2^{-20}$ of pairs $(H,\mathrm{ch})$. In set III, Markov's inequality gives $2^{-257}$ outside the same fraction.

The bound covers the shifted key, the signature and the tag. A zero-knowledge spend proof contributes twice its simulation error against this adversary, so it must hide statistically and use randomness that the seeds do not determine. Its circuit computes the tag's hash, so the argument for the tag then relies on that hash hiding its input (see Section B and Proposition 8 of the base page).

## Appendix B. Parameters and terms

All three sets have $n=512$ and $q=12{,}439{,}554{,}041{,}857$. The challenge weight $\tau=44$ is the least that gives $2^{256}$ challenges, as ML-DSA-87's 60 is at $n=256$; here $`|B_{\tau}|\approx 2^{256.46}`$. The sets also share the planted range $\eta'=2$ and their roundings:

```math
M=9{,}728,\qquad\gamma_2=639{,}368{,}526,\qquad|T|=428{,}544,\qquad E_0=14{,}513{,}741,\qquad J=9.
```

| | Set I | Set II | Set III |
|-|-|-|-|
| Shape of $A$, $(k,l)$ | (5, 5) | (6, 5) | (8, 7) |
| Secret range $\eta$ | 2 | 2 | 7 |
| Shift range $B$ | $5\cdot 2^{17}$ | $2^{23}$ | $2^{22}$ |
| Mask range $g$ | $2^{23}$ | $2^{27}$ | $2^{26}$ |
| Response range $Z+1$ | $9\cdot 2^{21}$ | $2^{28}$ | $2^{27}$ |
| Most hints, $\omega$ | 120 | 140 | 180 |
| Problem for the key | MLWE(5, 5, 2) | MLWE(6, 5, 2) | MLWE(8, 7, 7) |
| Problem for the planted matrix | MLWE(5, 4, 2) | MLWE(5, 5, 2) | MLWE(7, 7, 2) |

[We compute](../../code/keys/rerandomized-lattice-signature/bounds.py) the following bounds, given as $\log_2$, and sizes. Theorem B uses the moments up to the eighth, and the last two rows show what the higher moments buy.

| Bound | Set I | Set II | Set III |
|-|-|-|-|
| Failure to bind, $p$ | −604 | −456 | −256 |
| $\delta_2$ of Lemma 2 | −203 | −128 | −117 |
| $`\bar{e}_1`$; $`\bar{e}_U`$; $`\bar{e}_X`$ | −175; −193; −198 | −194; −192; −198 | −281; −279; −284 |
| Linking bound $\varepsilon$ | −174 | −191 | −277 |
| The same with moments up to the fourth | −155 | −138 | −249 |
| The same with the second moment alone | −125 | −121 | −187 |

| Bytes | Set I | Set II | Set III |
|-|-|-|-|
| Shifted key | 5,990 | 7,188 | 9,584 |
| Response $z'$ | 8,055 | 9,280 | 12,544 |
| Hints | 87 | 103 | 133 |
| Total, with 64 for $\tilde{c}$ | 14,196 | 16,635 | 22,325 |
| Total at whole bits per coefficient | 14,551 | 16,743 | 22,469 |
| Export of $t$ to a host, once (5,888 in the base scheme) | 14,080 | 16,896 | 22,528 |

[A prototype](../../code/keys/rerandomized-lattice-signature/scheme.py) ran 4,000 spends per set at full size. The wide masks make rejection rare: the device took 1.03, 1.00 and 1.02 trials per signature on average, against about six in the base scheme. The host's test is a separate step, and it called for 11, 5 and 14 redraws. Every signature that passed it verified, and every one-bit change that we tried was refused. None of the redraws came from the test that $z'$ is nonzero in every slot, which fails with probability at most $n(2g)^{-l}\le 2^{-111}$. The prototype draws its matrix and randomness from a library generator.

## Appendix C. Related work

[Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) give the argument that we follow, in which a *lossy* key leaves a quantum forger nothing but search. They adapt it from the classical proof of [Abdalla, Fouque, Lyubashevsky and Tibouchi](https://eprint.iacr.org/2013/856). [Alkim et al.](https://eprint.iacr.org/2015/755) had given the lattice signature TESLA a tight quantum proof from LWE. Dilithium-QROM takes $q\equiv 5\pmod 8$, so that nonzero short polynomials are invertible, and [Nguyen](https://eprint.iacr.org/2019/973) extends its count of short vectors to every prime modulus. [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) repair Kiltz, Lyubashevsky and Schaffner's step from chosen-message to no-message attacks.

The closest scheme is that of [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963), who add key blinding to Dilithium-QROM under Module-LWE, with a 10 kB key and a 5.7 kB signature. There the signer applies the blind. Here an untrusted host applies it, and it is wide enough to hide the key without a lattice assumption. Their proof assumes Module-LWE for the network's one fixed matrix, whereas our reduction has to replace the matrix.

Using quantum rewinding, [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968) prove SelfTargetMSIS hard under Module-LWE, with a quantum random oracle, for a fully split ring. For the two-layer hash, Lemma 1 handles the same problem and runs the solver a single time. Like us, [Pan and Wagner](https://eprint.iacr.org/2022/015) plant an LWE instance in a matrix to make a commitment binding. [Liu and Zhandry](https://eprint.iacr.org/2019/262) prove from LWE that Lyubashevsky's signature is secure against quantum queries. Threshold schemes strike a comparable bargain, accepting a larger modulus and a custom verifier, as [note 000001 surveys](../../../000001-threshold-ml-dsa/ideas/published/published-own-verifier.md).

## Appendix D. What the other shifted signatures reduce to

In each of these shifted signatures, all keys share one matrix. The smaller ones take more lattice assumptions.

| Signature | Size per spend | Reply | Lattice assumptions | Unlinkable signatures per shifted key |
|-|-|-|-|-|
| [List rejection](list-rejection-signature.md) | 2.9 kB | about 2 kB | Module-LWE, SelfTargetMSIS and Module-SIS, at our parameters | Two |
| [Shift-after-sign](shift-after-sign-signature.md) | 3.3 kB | about 2 kB | The same three, at our parameters | Two |
| [Base scheme](stock-verifier-key-shift.md) | 7.2 kB | 4.3 kB | The same three, at ML-DSA-87's parameters | One |
| [Many-message keys](rerandomisable-lattice-signatures.md) | 8.0 kB | 5.3 kB | Module-LWE as in FIPS 204, and Module-SIS at our parameters; the forgery proof is classical | Many |
| This page | 14.6–22.5 kB | 7.7–12.2 kB | Module-LWE, at our parameters | One |

There are variants of the base scheme where [the device makes the shift](../signing/device-shift-signer.md). They remain at ML-DSA-87's parameters, and Theorems A and B do not apply to them.

Against classical queries, the forking lemma gives another way to remove SelfTargetMSIS, by reducing it to Module-SIS at twice the norm. The Corollary of [the shift-after-sign page](shift-after-sign-signature.md) does this for the Euclidean norm. That reduction is not tight, so the first three rows follow [Dilithium's designers](https://eprint.iacr.org/2017/633) in sizing SelfTargetMSIS directly.

Each of these forgery proofs assumes ideal hashes and that the spend proof's witness is available. Once a signature is absorbed into a recursive proof, security against theft depends instead on two assumptions. The first is that the scheme stays unforgeable when the oracle is replaced by the real hash, SHAKE. The second is that witnesses can still be extracted from a prover that also interacts with signing devices. [The twice-shifted key](either-order-under-recursion.md) is used in that setting.
