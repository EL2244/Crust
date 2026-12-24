# The diversified KEM with shorter ciphertexts, or on eight samples

A Zcash wallet can give a different address to everyone who pays it. Outsiders cannot tell that these *diversified addresses* belong together. Yet the wallet finds its payments with a single *trial* decryption of each ciphertext on the chain, however many addresses it has handed out. Sapling and Orchard get this from Diffie–Hellman. [Our diversified KEM](diversified-kem.md) gets it from lattices: each address is a fresh batch of LWE samples under one long-term secret. There it runs on a parameter set from the literature, with ciphertexts of 1,584 bytes.

This page builds the same kind of KEM on other parameter sets, with proofs of its own. A ciphertext takes 1,488 bytes if we choose our own Module-LWE parameters and assume that the key's instance stays hard given arbitrarily many samples. It takes 2,384 bytes if we assume only the eight-sample instance behind ML-DSA-87, thanks to a reduction that stretches eight samples into any number, with a loss linear in that number. For both we prove unlinkability, anonymity and chosen-ciphertext security, with hashes modeled as random oracles that the attacker queries classically.

Tachyon, Zcash's proposed next protocol, takes a different route to [private delivery](../../09-delivery.md). It has a key for each sender, sends a KEM ciphertext only at first contact, and keeps channel state so that payments can be looked up. Here we ask what it costs to keep [unlimited addresses, found in one scan](../../goals.md#z4), in [a wallet that keeps no state](../../goals.md#r39).

## Decryption does not need the matrix

With curves, a wallet has one secret scalar $s$. To make an address it picks a short string $d$, the *diversifier*, and hashes it to a new base point. Decryption multiplies what the sender sent by $s$. That step never uses the base point, so it is the same for every address.

LWE encryption has the same shape, with a matrix in place of the base point. Below, $r$ is the sender's one-time secret, and $\approx$ hides a small error.

| | With curves | With Module-LWE |
|-|-|-|
| Hashed from $d$ | a point $g_d$ | a matrix $A_d$ |
| The address holds | $d$ and $`s\,g_d`$ | $d$ and $b_d\approx A_ds$ |
| The sender sends | $`r\,g_d`$ | $u\approx rA_d$ |
| The two sides compute | $`r(s\,g_d)=s(r\,g_d)`$ | $rb_d\approx us$ |

As in ML-KEM, the sender uses $rb_d$ to hide a random *seed*, and the wallet uses $us$ to uncover it. So far the wallet has not needed to know which address was paid.

Chosen-ciphertext security is where it does need to know. The Fujisaki–Okamoto transform has the recipient encrypt the seed again and compare, which takes the public key. So the ciphertext also carries $d$, under a mask hashed from the seed. The wallet decrypts the seed, unmasks $d$, rebuilds that one address and re-encrypts. It can rebuild the address exactly because the error in $b_d$ is derived from its key and $d$. Recovering the diversifier on receipt is also how Jivanyan and Feickert's [Lelantus Spark](https://eprint.iacr.org/2021/1173) works.

## Every address publishes more samples

An ML-KEM-1024 public key shows four Module-LWE samples of its secret. Our wallet shows several more with every address, and never stops. The count can matter, since the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms make use of large numbers of samples, and Arora–Ge does best when the error is narrow ([Albrecht, Player and Scott](https://eprint.iacr.org/2015/046) survey both). We explore two answers.

**The Gaussian sets** accept the samples and widen the error. The secret and the address errors have standard deviation 23, against 1 in ML-KEM-1024, and we assume Module-LWE with arbitrarily many samples. A larger modulus and an error-correcting code keep decryption reliable. The sender's secret stays narrow, and rests on a second instance, with four samples at the same modulus. The parameters of both instances are ours. We focus on two such parameter sets, L34 and L35, named for the ranks of $s$ and $r$. Figures for the Gaussian sets are those of L34 unless marked.

**The eight-sample set**, D87, makes the extra samples look like ones that anybody could have made. Given one ordinary public key $b_0=A_0s+e_0$, choose short $\rho,\varepsilon,e'$ and combine its rows:

```math
\rho b_0+e'=(\rho A_0+\varepsilon)\,s+(\rho e_0-\varepsilon s+e').
```

The left side needs no secret. The right side is a new sample under $s$, with the row $\rho A_0+\varepsilon$ and an error of a peculiar shape. So we give real addresses errors of exactly that shape, and a reduction can manufacture all of them from $b_0$.

The hard part is to show that the row still looks uniform beside an error that depends on the same $\rho$ and $\varepsilon$. The natural tool is the Hint-MLWE argument of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623), but it starts from Gaussian secrets, and those of ML-DSA-87 are uniform on five values. Theorem 3, in Section F, bridges the gap with a *signed kernel*. The reduction adds noise from a "distribution" in which some weights are negative, and flips its answer whenever it draws a value of negative weight.

## What it costs

The standard alternative is to spread a wallet's addresses over a few ML-KEM keys and try each key. We compare with [such a wrapper](../wallets/scan-stateless-wallet.md) around eight ML-KEM-1024 keys, which we call *wrapped ML-KEM*. Two of its addresses that share a key are visibly linked.

| | Gaussian set L34 | Eight-sample set D87 | Wrapped ML-KEM |
|-|-|-|-|
| Unlinkable addresses | any number | any number | 8 |
| Ciphertext, bytes | 1,488 | 2,384 | 1,616 |
| Address, bytes | 1,507 | 2,563 | 1,667 |
| One trial, with AVX2 | 49 µs | 0.41 ms | 48 µs |
| A day's scan at 100 payments per second | 14.3 GB, 7 min | 22 GB, 1 h | 15.4 GB, 7 min |
| Decryption failure rate $\delta$, with exact sampling | $2^{-278.6}$ | $2^{-227}$, apart from bad keys | $2^{-174.8}$ |
| BKZ block size, key side | 937 | 863 | 877 |
| BKZ block size, sender side | 624 | 863 | 877 |

The scan reads each payment's ciphertext and 168 other bytes, but no memo. [The times](../../code/delivery/lwe-diversified-addresses/time.out) are for one ciphertext at a time, and that for wrapped ML-KEM counts [eight standard decapsulations](../../code/delivery/trial-decapsulation/timing.out) with precomputed keys, without the eight encapsulations that the wrapper runs as a check. An implementation that steps outside the standard's interface is much faster on batches of ciphertexts, so neither of our sets wins a scan on time (Section G).

Our failure rates are computed bounds on the mean over keys, addresses and the public constants used in rounding. D87's figure leaves out *bad keys*, at most a fraction $2^{-128.2}$ of all keys, for which we prove no bound. ML-KEM's rate is the estimate in FIPS 203.

ML-KEM samples its errors exactly, but our sampler only approximates a Gaussian. Counting its error raises our two bounds to $2^{-192}$ and $2^{-170}$. The theorems keep that error apart, since they pay it only once for each key or address. They pay $\delta$ at each address for every seed that an attacker tries.

The last two rows are [core-SVP estimates](../../code/delivery/lwe-diversified-addresses/sizes.py) of the primal attack on the two LWE instances: the *key side* hides $s$, and the *sender side* hides $r$. The 863 is the figure for ML-DSA-87. The 937 is for an attacker who uses a few thousand scalar samples, as a handful of addresses would supply. By their published cost formulas, the algorithms that use far more samples cost more than that attack (Section G).

L34's sender side is about level with the 625 of ML-KEM-768. [With the dual and hybrid attacks](../../code/shared/lattice_prices.out) counted, it costs about 2 bits more than ML-KEM-768 and 5 less than ML-DSA-65. On ML-KEM-768 the wrapper's ciphertext would take only 1,136 bytes. L35 raises the sender side to 860 and keeps the 1,488-byte ciphertext, at the price of a 1,859-byte address and $\delta=2^{-204}$. With the same attacks counted, that side costs 2 to 3 bits less than ML-KEM-1024 and 6 to 7 less than ML-DSA-87, while D87 costs 3 to 5 bits more than ML-KEM-1024.

## What is proved, and where it stops

Theorem 1 says that, for wallets that are never corrupted, the vectors $b_d$ and the ciphertexts of honest payers look like uniform bytes, even to an attacker who can submit ciphertexts for decryption. Theorem 2 says that payments arrive: it is hard to find a properly encrypted payment that its recipient would miss. Both rest mainly on five facts about a parameter set, which Section E proves for the Gaussian sets and Section F for D87.

The reductions are not all tight. On the key side, the Gaussian sets lose nothing, however many wallets and addresses there are, while D87 loses about 30 times the number of addresses. On the sender side, both lose about twice the number of addresses times the most payments to one address. With up to $2^{64}$ wallets, addresses and payments, those two factors reach about $2^{69}$ and $2^{129}$, and the block sizes above make no allowance for them. If we price each assumption by its core-SVP estimate, the second factor at such counts leaves no bound on anonymity or chosen-ciphertext security for L34, and none for D87 beyond a time of about $2^{122}$ (Section D). The bound on unlinkability does not pay it.

Decryption failures limit the bounds too. At the same extreme counts, the terms of the privacy bound that involve no lattice assumption come to $2^{-85}$ for L34, rising to $2^{-21}$ after $2^{128}$ hash queries. For D87 they start at $2^{-33}$, and the bound is vacuous from $2^{98}$ queries. Section D shows how much these improve when it is known in advance which wallet owns each address. Against quantum queries there is [a privacy bound for the Gaussian sets](delivery-kem-quantum.md), and D87 is open (Section H).

Two limits belong to the idea itself. Whoever holds a wallet's one decryption key can find every payment to every one of its addresses. And an attacker who can watch a particular wallet react to a ciphertext can pay an address and see who responds, so our unlinkability holds when the attacker learns only whether *some* wallet accepted.

## A. Notation and the code

Let $R=\mathbb{Z}[X]/(X^{256}+1)$ and $R_q=R/qR$, for a prime $q\equiv 1\pmod{512}$. Ring elements are vectors of coefficients, and residues are integers in $[0,q)$. Distance means total variation distance. Letters introduced inside a lemma or its proof are local to it.

We evaluate ring elements at two kinds of roots. Modulo $q$, the polynomial $X^{256}+1$ has 256 distinct roots, the *slots*, and evaluation gives $`R_q\cong\mathbb{Z}_q^{256}`$. Over $\mathbb{C}$, its roots $\omega$ form 128 conjugate pairs, and the mean of $|x(\omega)|^2$ over the pairs is $\Vert x\Vert^2$.

### A code that pools the margins of four coefficients

Decryption leaves 256 coefficients, each near $0$ or near $q/2$. Read one at a time, they give a wrong bit as soon as one is off by more than $q/4$. We spend nine of the 256 bits on a Reed–Muller code of distance 4, and give the decoder each coefficient's confidence as well as its bit. Decoding then fails only if four errors together reach $q$. One coefficient may be off by $0.4q$, for example, provided that all the others are off by less than $0.2q$. For L34 the code takes [our failure bound](../../code/delivery/lwe-diversified-addresses/failure_gaussian.out) $\delta$ from about $2^{-83}$ to $2^{-278}$.

The encoder $\mathcal{C}$ maps a 247-bit seed $\mu$ into the Reed–Muller code $[256,247,4]$. It starts from one bit, repeated four times. For $n=4,8,\ldots,128$, it extends the word $a$ of length $n$ to $(a+g\mid g)$, where $g$ has even weight and carries $n-1$ more bits. That makes $1+\sum_n(n-1)=247$ bits in all.

The decoder takes real numbers $\Lambda_i^{(256)}$, positive where it should believe in a 0 and negative for a 1. The two halves of $(a+g\mid g)$ add up to $a$, so the decoder first folds its input in half, over and over:

```math
\Lambda_i^{(n)}=\phi\big(\Lambda_i^{(2n)},\Lambda_{n+i}^{(2n)}\big).
```

Here $\phi(y,z)$ is $\min(|y|,|z|)$, negated if exactly one argument is negative: a sum of two bits is only as reliable as the weaker of them. The repeated bit is taken to be 1 if and only if $`\sum_i\Lambda_i^{(4)}<0`$.

Then the decoder climbs back up. At level $n$ it knows $a$, so both halves are evidence about $g$. It sets $`y_i=\Lambda_{n+i}^{(2n)}+(-1)^{a_i}\Lambda_i^{(2n)}`$, and $g_i=1$ if and only if $`y_i<0`$. If that $g$ has odd weight, it flips the first position of least $|y_i|$.

**Lemma 1 (decoder).** Let $z\equiv\frac{q}{2}\mathcal{C}(\mu)+\zeta\pmod q$, with $z$ centered in $[-q/2,q/2]$ and $\zeta$ real, and let $\Lambda^{(256)}=q-4|z|$, coefficient by coefficient. If the $|\zeta_i|$ at every four distinct indices sum to less than $q$, the decoder returns $\mu$.

This lemma is also [proved in Lean](../../lean/delivery/lwe-diversified-addresses), as `PlotkinDecoder.decoder_correct`.

*Proof.* At each level, negate the inputs where the true word has a 1, and mark these signed values with a prime. A positive signed value points the right way. Let $t_i\le|\zeta_i|$ be the distance from $\zeta_i$ to $q\mathbb{Z}$. Then $|z_i|=t_i$ for a 0, and $|z_i|=q/2-t_i$ for a 1. Either way $\Lambda_i^{\prime(256)}=q-4t_i$, so every four of these have a positive sum.

The map $\phi$ is odd in each argument, so $`\Lambda_i^{\prime(n)}=\phi(\Lambda_i^{\prime(2n)},\Lambda_{n+i}^{\prime(2n)})`$. Also $\phi(y,z)\ge\min(y,z)$, by cases on the signs. Hence $\Lambda_i^{\prime(n)}$ is at least some $`\Lambda_{i'}^{\prime(256)}`$ with $i'\equiv i\pmod n$. The signed sum for the repeated bit is then at least a sum over four distinct indices, so it is positive and the bit is right.

If $a$ is right at level $n$, then $`y'_i=\Lambda_i^{\prime(2n)}+\Lambda_{n+i}^{\prime(2n)}`$, and so $`y'_i+y'_{i'}>0`$ for $i\ne i'$. Thus at most one $`y'_i`$ is non-positive, and it has strictly the least absolute value. If its bit is wrong, the weight is odd and that bit is flipped. Otherwise every bit is right and the weight is even. ∎

### Two tools for the later sections

To bound the failure rate we will need tail bounds for each source of noise. A real variable $x$ is *$`v`$-subgaussian* if $\mathbb{E}e^{ax}\le e^{a^2v/2}$ for all real $a$, so that it obeys the Chernoff bounds of a normal variable of variance $v$. Four distributions on the integers occur:

- $`\mathsf{B}_{\eta}`$, the centered binomial, is half the sum of $2\eta$ fair signs.
- $\mathsf{U}$ is uniform on $`\{-2,\ldots,2\}`$.
- $`\mathsf{D}_v`$, the discrete Gaussian, has mass proportional to $e^{-x^2/2v}$.
- $\chi$, the rounded Gaussian, is the integer nearest to $23g$, for a standard normal $g$.

**Lemma 2 (subgaussian facts).**

(a) $`\mathsf{B}_{\eta}`$ is $\eta/2$-subgaussian, and $\mathsf{U}$ is 2-subgaussian.

(b) A centered uniform variable on $q$ points of spacing $1/p$ has $\mathbb{E}e^{ax}\le\mathrm{shc}(aq/2p)\le e^{a^2(q/p)^2/24}$, where $\mathrm{shc}(y)=\sinh(y)/y$.

(c) $`\mathsf{D}_v`$ is $v$-subgaussian.

(d) $\chi$ has $`\mathbb{E}e^{ax}\le(1+2^{-15000})e^{a^2v_{\chi}/2}`$, where $`v_{\chi}=529+\frac{1}{12}`$.

(e) If $x\in R^l$ has independent 2-subgaussian coefficients and $`0\le\kappa_{j,\omega}<1`$, then, with $\omega$ running over the 128 pairs,

```math
\mathbb{E}\exp\Big(\sum_{j,\omega}\kappa_{j,\omega}\,|x_j(\omega)|^2/512\Big)\le\prod_{j,\omega}(1-\kappa_{j,\omega})^{-1}.
```

*Proof.* (a) For $`\mathsf{B}_{\eta}`$ use $\cosh y\le e^{y^2/2}$. The distribution $\mathsf{U}$ is symmetric with second moment 2. Its even moments grow by a factor of at most 4 per step, against at least 6 for a normal variable of variance 2, so we can compare the two series term by term.

(b) Adding an independent uniform variable on $(-1/2p,1/2p)$ gives the uniform distribution on an interval of length $q/p$, and by Jensen's inequality can only raise $\mathbb{E}e^{ax}$. The bound $\mathrm{shc}(y)\le e^{y^2/6}$ holds term by term.

(c) Completing the square gives $e^{a^2v/2}$ times the ratio $\sum_xe^{-(x-av)^2/2v}/\sum_xe^{-x^2/2v}$, which is at most 1 by Poisson summation.

(d) The mass at $i$ is the density at $i$ of $23g+y$, with $y$ uniform on $(-\frac{1}{2},\frac{1}{2})$. By Poisson summation, $\mathbb{E}e^{ax}=\sum_nm(a-2\pi\iota n)$, where $\iota^2=-1$ and $`m(z)=e^{529z^2/2}\,\mathbb{E}e^{zy}`$. Now use $|m(a-2\pi\iota n)|\le m(a)e^{-2\pi^2\cdot 529n^2}$, with $`e^{-2\pi^2\cdot 529}<2^{-15060}`$ and $\mathbb{E}e^{ay}\le e^{a^2/24}$.

(e) The exponent is $\Vert Bx\Vert^2/2$ for a real matrix $B$, and $`e^{\Vert Bx\Vert^2/2}=\mathbb{E}_ge^{\langle B^{\top}g,x\rangle}`$ for a standard normal vector $g$. So the mean is at most its value for normal coefficients of variance 2. For those, the $|x_j(\omega)|^2/512$ are independent exponential variables of mean 1. ∎

We will also need that a short non-zero element times a random one is still very random. The ring $R_q$ has zero divisors, so this takes an argument: a short element cannot vanish at many slots.

**Lemma 3 (few zero slots).** A non-zero $f\in R$ with coefficients in $[-B,B]$ vanishes at no more than $256\log_q(16B)$ slots. The elements of $R_q$ that vanish on a set $Z$ of slots are in bijection with their top $256-|Z|$ coefficients.

*Proof.* The norm $`\prod_{\omega}f(\omega)`$, taken over all 256 complex roots, is a non-zero integer because $X^{256}+1$ is irreducible. By the inequality of arithmetic and geometric means it is at most $\Vert f\Vert^{256}\le(16B)^{256}$. Each slot where $f$ vanishes is a prime ideal of norm $q$ dividing $f$, and so contributes a factor $q$ to the norm.

The elements that vanish on $Z$ are the multiples, of degree below 256, of a monic polynomial of degree $|Z|$. The map from the cofactor to the top coefficients is unitriangular. ∎

### Sampling a Gaussian in constant work

Every trial rebuilds an address, so it samples Gaussian errors, and it must do so in constant time (Section B says why). The samples must also be very accurate, since their errors add up over all addresses. Scanning a high-precision table for every value would be slow.

So we split the distribution into a coarse part, whose masses have 31 bits, and a remainder of total mass about $2^{-25}$. Nearly every value comes from the coarse part. The few that *escape* it are served from a small pool, which is drawn from the remainder at high precision whether or not it is needed.

For a symmetric distribution on $\mathbb{Z}$, let $p_i$ be the mass of $|x|=i$. The coarse masses are $a_i=\lfloor 2^{31}p_i\rfloor$, and $n_0$ is the least index with $a_i=0$ for all $i\ge n_0$. The remainder has mass $p_e=1-2^{-31}\sum a_i$ and distribution $\rho_i=(p_i-2^{-31}a_i)/p_e$. The sampler $\mathsf{Smp}$ makes $l$ values, with a pool of size $J$ and a cutoff $T_0$:

1. Each value reads a sign bit and a 31-bit word. Its absolute value is the number of partial sums $a_0+\ldots+a_i$, for $`i<n_0`$, that are at most the word. If that number is $n_0$, the value escapes.
2. Each of the $J$ pool values reads a 189-bit word, and counts the entries $\lfloor 2^{189}(\rho_0+\ldots+\rho_i)\rfloor$, for $`i<T_0`$, that are at most the word.
3. The escapes are counted in a fixed order of the positions, and the $j$-th takes the $j$-th pool value as its absolute value. Escapes after the $J$-th keep $n_0$.

All tables are scanned whole, and selection is by masks.

**Lemma 4 (sampler).** The distance between the output of $\mathsf{Smp}$ and $l$ independent values is at most

```math
\frac{(lp_e)^{J+1}}{(J+1)!}+lp_eT_02^{-189}+l\sum_{i>T_0}p_i.
```

For the two distributions that we sample, [the program that makes the tables](../../code/shared/cell-prototype/delivery/c/table.py) gives [these figures](../../code/delivery/lwe-diversified-addresses/sampler.out):

| | $l$ | $n_0,J,T_0$ | $p_e$ | The three terms | Sum below |
|-|-|-|-|-|-|
| $\chi$ | up to 1,280 | 139, 11, 400 | $2^{-25.0}$ | $2^{-204.4}$, $2^{-195.0}$, $2^{-212.9}$ | $2^{-193}$ |
| $`\mathsf{D}_{196}`$ | 32,256 | 86, 12, 230 | $2^{-25.57}$ | $2^{-170.3}$, $2^{-191.8}$, $2^{-185.0}$ | $2^{-170}$ |

*Proof.* The absolute value should follow the mixture $p_i=2^{-31}a_i+p_e\rho_i$, so giving each escape a fresh value from $\rho$ would be exact. The pool runs out with probability at most $\binom{l}{J+1}p_e^{J+1}$. A pool value is within $`T_02^{-189}+\sum_{i>T_0}p_i/p_e`$ of $\rho$, and the expected number used is at most $lp_e$. ∎

## B. Construction

The parameter sets share one frame, and differ only in their lattice arithmetic. The frame is made to fit [the cell design](../systems/cell-design.md), a shielded pool that builds each transaction from identical pieces, its *cells*, and delivers its payments with this KEM.

### The common frame

| Symbol | Meaning | Bits |
|-|-|-|
| $\mathsf{dt}$ | The *detection key*, which finds all of the wallet's payments but gives no power to spend | 256 |
| $\mathsf{sd}$ | The string from which the lattice key is expanded | 256 |
| $d$ | The diversifier | 128 |
| $\mathsf{sg}$ | A tag on $d$ that only the detection key can compute | 256 |
| $\mathsf{pk}$ | The *payment key*, which names the owner of a note (a shielded coin) and is derived outside the KEM | 256 |
| $\mathsf{ad}$ | The *label*, which ties a ciphertext to its place in a transaction | 256 |
| $\mu$ | The seed | 247 |
| $k$ | The *note key*, which is the KEM's output | 256 |

A seed is stored in 32 bytes with nine zero bits, and every algorithm refuses other strings. The *name* of an address is $\mathsf{nm}=(d,\mathsf{sg})$, and the matrix is hashed from the whole name. Because of the tag, nobody else can know an address's matrix, or encrypt to it, before the wallet issues it.

We use nine independent random oracles. $F$ derives $\mathsf{sd}$ and the tags, $S$ expands the lattice key, and $X$ and $E$ give the public and the secret randomness of an address. $H$ hashes an address's vector $b$, $G$ gives the encryption randomness, $M$ masks the diversifier, and $K$ gives the note key. $T$ has the empty input and gives public constants $(T_u,T_v)$ for rounding. Outputs are byte strings, of 256 bits for $F,H,K$ and 128 for $M$. A query to any part of an output counts as a query for all of it.

**Key.** Draw $\mathsf{dt}$ uniformly, set $\mathsf{sd}=F(\mathsf{dt},\star)$ for a special input $\star$, and read the lattice key from $S(\mathsf{sd})$.

**Addr**$`(\mathsf{dt},d)`$. Set $\mathsf{sg}=F(\mathsf{dt},d)$, and compute $b$ from the lattice key, $X(\mathsf{nm})$ and $E(\mathsf{sd},\mathsf{nm})$. The address is $(d,\mathsf{sg},b)$ with 51 more bytes: the payment key $\mathsf{pk}$, three header bytes and a 16-byte check.

**Enc**$`(\mathsf{nm},b,\mu,\mathsf{ad})`$. The randomness is the value of $G$ at the *point* $(\mu,\mathsf{ad},\mathsf{nm},H(b))$. Compute $(u,v_0)$ from $X(\mathsf{nm})$, $b$, $T$ and the randomness, where $u$ does not depend on $b$ and each coefficient of $v_0$ has $p_v=16$ levels. The ciphertext is $c=(u,v,x)$, with

```math
v=v_0+\tfrac{p_v}{2}\,\mathcal{C}(\mu)\bmod p_v,\qquad x=d\oplus M(\mu,\mathsf{ad}).
```

The note key is $k=K(\mu,\mathsf{ad},d,\mathsf{pk})$. We say that $c$ is *valid* at a point if Enc there gives $c$.

**Dec**$`(\mathsf{dt},\mathsf{ad},c)`$. Compute $z$ modulo $q$ from the lattice key and $(u,v)$, with its coefficients centered in $[-q/2,q/2]$, and decode $\mu$ from $q-4|z|$. Set $d=x\oplus M(\mu,\mathsf{ad})$, and run Addr and Enc. If Enc gives $c$, accept and output $(d,\mu)$. Otherwise output only a rejection, with $d$ and $\mu$ zeroed by a mask. A wallet credits nothing unless Dec accepts.

**Filler.** A dummy ciphertext, or *filler*, is uniform bytes. Every string of the right length is a well-formed $b$ or $c$.

Dec runs every step on every input, and no branch, index, loop length or division may depend on a secret or decoded value. Otherwise its timing could tell an attacker how a doctored ciphertext had decoded. [Guo et al.](https://eprint.iacr.org/2021/1485) recover HQC and BIKE keys through just such a leak, in rejection sampling. Here even the matrix depends on the decoded $d$, so we cannot expand it by rejection as ML-KEM does. This rule shapes both constructions below.

### Rounding to uniform bytes

We round $b$, $u$ and $v$ to save space, and we want the results to look like uniform bytes. Plain rounding cannot do that, because a prime number of residues does not divide evenly among $2^B$ levels. So we first append $B$ secret random bits to each residue, its *rounding word*. With $q=5$ and $B=1$, for example, the five residues become ten values, which split evenly in two.

We also add a public random *dither* before rounding, and remove it when we lift the result back to a residue. Up to a small offset, that makes the rounding error independent of the value rounded, which the failure bounds need.

### The Gaussian sets

Take $q=65537$ and $h=2^{15}$. The secret $s$ has rank 3. The sender's secret has rank $k'$ and binomial parameter $\eta$, where $(k',\eta)=(4,2)$ in L34 and $(5,3)$ in L35. Each coefficient of $v$ has $B_v=4$ bits, so that $p_v=2^{B_v}$.

Let $P=2^B$. For a residue $y\in[0,q)$, a rounding word $j\in[0,P)$ and a dither $t\in[0,q)$, rounding and lifting act on each coefficient by

```math
\mathrm{Rd}_B(y;j,t)=\Big\lfloor\frac{Py+j+t}{q}\Big\rfloor\bmod P,\qquad\mathrm{Lf}_B(b;t)=\Big\lfloor\frac{qb-t+h}{P}\Big\rfloor\bmod q.
```

The oracles supply the following.

- $T$ gives dithers $(T_u,T_v)$, uniform on $[0,q)^{768+256}$. They are public constants, so they may be sampled by rejection.
- $S$ gives the lattice key $s\in R^3$, from $\mathsf{Smp}$ for $\chi$.
- $X(\mathsf{nm})$ is $1024k'$ words of 16 bits. They give the matrix $A\in R_q^{k'\times 3}$, each of whose slot values is a word plus 1, and the dither $t\in[0,2^{16})^{256k'}$. Since $q=2^{16}+1$, a word plus 1 is exactly a uniform non-zero residue, with no rejection.
- $E$ gives the error $e\in R^{k'}$, from $\mathsf{Smp}$ for $\chi$, and 11-bit rounding words $j_b$.
- $G$ gives $r\in R^{k'}$, $e_1\in R^3$ and $e_2\in R$ with coefficients from $`\mathsf{B}_{\eta}`$, and rounding words $j_u,j_v$.

The three lines below make an address and lift it, encrypt, and decrypt:

```math
b=\mathrm{Rd}_{11}(As+e;j_b,t),\qquad\bar{b}=\mathrm{Lf}_{11}(b;t),
```

```math
u=\mathrm{Rd}_{14}(rA+e_1;j_u,T_u),\qquad v_0=\mathrm{Rd}_{B_v}(r\bar{b}+e_2;j_v,T_v),
```

```math
z=\mathrm{Lf}_{B_v}(v;T_v)-\mathrm{Lf}_{14}(u;T_u)\,s.
```

So $b$ takes 1,408 bytes in L34 and 1,760 in L35, and $c$ takes $1{,}344+128+16=1{,}488$ bytes in both. Appendix A.3 of [the cell design](../systems/cell-design.md) defines L34 byte by byte, with test vectors. Appendix J has further sets of this kind.

### The eight-sample set D87

Take ML-DSA's modulus $q=8380417$, and two variances $v_1=196$ and $v_2=196\cdot 37\cdot 226$. For a residue $y\in[0,q)$ and a rounding word $j\in[0,p)$, rounding and lifting are

```math
\mathrm{Cp}_p(y;j)=\Big\lfloor\frac{py+j}{q}\Big\rfloor,\qquad\mathrm{Dp}_p(u)=\Big\lfloor\frac{(2u+1)q}{2p}\Big\rfloor,
```

with $p=2^{11},2^{10},2^4$ for $b,u,v$ respectively.

This modulus is not one more than a power of two, so we avoid rejection in another way. A 512-bit *block* $\mathsf{w}$ gives the integer $\lfloor\mathsf{w}W/2^{512}\rfloor$, which is almost uniform on $[0,W)$. With $W=q^{17}$ its digits are 17 residues, and with $W=5^{168}$ they are 168 values from $\mathsf{U}$.

- $T$ gives dithers $(T_u,T_v)\in R_q^8$, from 121 blocks.
- $S$ gives the lattice key $(s,e_0)\in R^7\times R^7$ with coefficients from $\mathsf{U}$, from 22 blocks. We put $\mathbf{h}=(e_0,-s)\in R^{14}$.
- $X(\mathsf{nm})$ gives the matrix and a dither, $(A,T_b)\in R_q^{7\times 7}\times R_q^7$, from 844 blocks.
- $E$ gives rounding words $j_b$ and, for each of the seven rows, 18 ring elements $`x_1,\ldots,x_{18}`$. All of them come from one run of $\mathsf{Smp}$ for $`\mathsf{D}_{v_1}`$.
- $G$ gives $r,e_1\in R^7$ and $e_2\in R$ with coefficients from $\mathsf{U}$, from 23 blocks, and rounding words $j_u,j_v$.

The error of a row is

```math
f=\sum_{j\le 14}x_j\mathbf{h}_j+e',\qquad e'=x_{15}+6x_{16}+15x_{17}+90x_{18}.
```

This is the shape $\rho e_0-\varepsilon s+e'$ that we met at the start, with $`(x_1,\ldots,x_{14})`$ as $(\rho,\varepsilon)$. The public key $(A_0,b_0)$ exists only in the proof. The four terms of $e'$ let the same narrow sampler stand in for the wide Gaussian $`\mathsf{D}_{v_2}`$, since $1+6^2+15^2+90^2=37\cdot 226$. Writing $f$ also for the vector of the seven errors,

```math
b=\mathrm{Cp}(As+f+T_b;j_b),\qquad\bar{b}=\mathrm{Dp}(b)-T_b,
```

```math
u=\mathrm{Cp}(rA+e_1+T_u;j_u),\qquad v_0=\mathrm{Cp}(r\bar{b}+e_2+T_v;j_v),
```

```math
z=\mathrm{Dp}(v)-T_v-(\mathrm{Dp}(u)-T_u)\,s.
```

So $b$ takes 2,464 bytes, and $c$ takes $2{,}240+128+16=2{,}384$. [A defining text](../../code/delivery/lwe-diversified-addresses/d87.txt) fixes D87 byte by byte, and has [test vectors](../../code/delivery/lwe-diversified-addresses/d87_vectors.txt).

### Ideal distributions

Constant-work sampling only approximates the distributions that the reductions need, so the proofs pass to *ideal distributions*. In the Gaussian sets, $s$ and $e$ then follow $\chi$ exactly, and nothing else changes.

In D87, the $x_j$ follow $`\mathsf{D}_{v_1}`$, $e'$ follows $`\mathsf{D}_{v_2}`$, and every block is *tilted*. A tilted block is drawn by choosing a uniform value in $[0,W)$ and then a uniform block that gives this value, so its digits are exactly uniform.

### Rules for the surrounding protocol

**The label comes first.** It is fixed before the seed and must not depend on it. In [the cell design's specification](../systems/cell-specification.md), it hashes one of the transaction's nullifiers (the values that mark notes as spent), an output index, and a nonce $N$ that identifies the *build*, meaning one construction of the transaction by a wallet. For newly minted coins it hashes the height, the previous block's hash, the mint's rank, the value and $N$.

**The wallet checks the payment key.** Acceptance by Dec says nothing about $\mathsf{pk}$. A payment to an address spliced together from an honest $(d,\mathsf{sg},b)$ and another $\mathsf{pk}$ passes, so the wallet recomputes $\mathsf{pk}$ from $d$ before it credits the payment or reacts in any way.

**Implementations agree to the bit.** Dec recomputes $b$, so implementations that differ in one bit of it lose payments. Two such versions of $b$, for one $s$ and $A$, also fall outside the key-side reduction.

**The network has one parameter set.** The oracles are cSHAKE256, with a customization string that holds the network and the oracle's tag, and the outputs of $S,X,E,G$ join four indexed calls. The *KEM id*, a hash of the parameter set's full description, keeps different sets apart. It is in the customization string for $S,E,X,H,G,M,T$, and is an input of $F$. It is absent from $K$, so equal $(\mu,\mathsf{ad},d,\mathsf{pk})$ in two sets would give one note key, but the cell design feeds the KEM id into the seed. A $d$ or $\mathsf{pk}$ repeated across two sets links the two addresses.

## C. Games and assumptions

### One game for every privacy notion

We compare the real scheme with an ideal one that has no keys at all, in which addresses and ciphertexts are uniform strings. The adversary $\mathcal{A}$ queries the oracles classically, and calls four procedures adaptively:

- New$`(w)`$ makes a wallet.
- Issue$`(w,d)`$, for a new pair $(w,d)$, returns address number $i$ as $`(\mathsf{sg}_i,b_i)`$.
- Chal$`(i,\mathsf{ad},\mathsf{pk})`$ makes challenge number $j$, a payment to address $i_j=i$, and returns $(c_j,k_j)$.
- Dec$`(w,\mathsf{ad},c)`$ returns a set of decryptions.

The game's wallets are never opened. Corruption is static, in that $\mathcal{A}$ runs any corrupt wallets itself. (Section D says what survives when payments or wallets are opened.) A *challenge pair* is the label and ciphertext $`(\mathsf{ad}_j,c_j)`$ of an earlier challenge, where $j$ is the least such index.

In **Real**, the procedures run the algorithms of Section B, with uniform seeds $\mu_j$. Dec returns $`\{(d,\mu)\}`$ or the empty set. On a challenge pair it returns the token $j$ in place of $\mu$.

In **Ideal**, $`(\mathsf{sg}_i,b_i)`$ and $(c_j,k_j)$ are uniform, and Dec is *key-free*: it recognizes only challenges and the ciphertexts that $\mathcal{A}$ could have made from its own queries. On a challenge pair it returns $`\{(d_{i_j},j)\}`$ if $w$ issued $i_j$, and otherwise nothing. On any other input it returns every $(d_i,\mu)$ such that $w$ issued $i$, $\mathcal{A}$ queried $G$ at $`(\mu,\mathsf{ad},\mathsf{nm}_i,H(b_i))`$, and $c$ is valid there.

The familiar notions are variants of Real in which $\mathcal{A}$ must guess a hidden bit $\gamma$. An answer from one particular wallet would show who owns an address. So we state them with Dec *merged*: it returns the union over all wallets, which counts as one call for each wallet.

- *Unlinkability* lets Issue take $(w_0,w_1,d)$, new on both sides, and use $`w_{\gamma}`$. Both pairs then count as issued, and cannot be issued again.
- *IND-CCA* replaces $k_j$ by a uniform string if $\gamma=1$.
- *ANO-CCA*, or anonymity, lets Chal take two addresses $(i_0,i_1)$ and pay $`i_{\gamma}`$.
- *Filler hiding* replaces $(c_j,k_j)$ by uniform strings if $\gamma=1$.

In the last two, Dec refuses challenge pairs. Only unlinkability needs the merge. For the other three, Theorem 1 holds with the same bounds if each wallet answers separately, as in the ANO-CCA game in Figure 2 of [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708), because those answers do not depend on $\gamma$ in Ideal.

The game's addresses do not include $\mathsf{pk}$, whose unlinkability is a separate property of the hash that derives it. Nor does the game see a link through the diversifiers themselves, since $\mathcal{A}$ picks them. So a wallet should draw $d$ uniformly, or derive it by a PRF under a hidden key, as [the cell design's specification](../systems/cell-specification.md) does. The chance that a $d$ repeats, and any advantage against the PRF, are then added.

### Counts

| Symbols | What they count | At most |
|-|-|-|
| $Q$; $Q_1$ | Oracle queries; those before the last Issue, Chal or Dec | $2^{128}$ |
| $Q_D$ | Calls to Dec | $2^{128}$ |
| $n_W$ | Wallets | $2^{64}$ |
| $D$; $D_1$; $n_d$ | Addresses in all; per wallet; per diversifier | $2^{64}$ |
| $n_C$; $n_1$; $m$ | Challenges in all; per address; per label | $2^{64}$ |

One more count, $`D^{*}`$, is the number of addresses that the proof must draw in advance. With *fixed owners*, meaning that the owner of the $i$-th address is settled before the game, $`D^{*}=D`$. With *adaptive owners* we prepare for every choice, and $`D^{*}=n_WD_1`$.

### Assumptions

The Gaussian sets assume that the first two advantages below are small, and D87 that the third is. Each stands for the largest advantage among the reductions that we use.

**The key side of the Gaussian sets.** $\mathrm{Adv}^G$ is the advantage against decision Module-LWE with arbitrarily many samples, as in Definition 4.6 of [Langlois and Stehlé](https://eprint.iacr.org/2012/090). The ring is $R$, the rank is 3, $q=65537$, and the secret is uniform in $(R_q^{\vee})^3$, where $R^{\vee}$ is the dual of $R$. The error distribution is always the spherical Gaussian $`D_{\alpha}`$, with density proportional to $e^{-\pi\Vert y\Vert^2/\alpha^2}$ in the canonical embedding, and $\alpha q=23\sqrt{2\pi}/16=3.60$.

In coefficients, that is standard deviation 23, or width $16\alpha q=57.7$. This is 1.04 times $2\sqrt{768}$, the width that Regev's worst-case reduction asks of plain LWE in the same dimension (Theorem 4.2 in Langlois and Stehlé).

**The sender side of the Gaussian sets.** $\mathrm{Adv}^B$ is the advantage in telling $(Y,rY+e)$ from uniform, where $q=65537$, $Y\in R_q^{k'\times 4}$ is uniform, and $r,e$ have coefficients from $`\mathsf{B}_{\eta}`$. This is $`\mathrm{Adv}_{4,k',\eta}^{\mathrm{mlwe}}`$ in Section 2 of the Kyber paper of [Bos et al.](https://eprint.iacr.org/2017/634), who use it at $q=7681$.

The parameters of these two instances are ours. Regev's bound is only a guide to the width: the worst-case theorems concern other distributions, widths or sample counts, and cover neither instance.

**Both sides of D87.** $\mathrm{Adv}^M$ is the advantage in telling $(Y,rY+e)$ from uniform, where $q=8380417$, $Y\in R_q^{7\times 8}$ is uniform, and $r,e$ have coefficients from $\mathsf{U}$. This is $`\mathrm{MLWE}_{8,7}`$ in Section 4.1 of the Dilithium paper of [Ducas et al.](https://eprint.iacr.org/2017/633), at the parameters of ML-DSA-87 (FIPS 204). The attacker gets the whole vector, as in that scheme's own proof, although a standard public key shows only its high bits.

**Key derivation.** $\mathrm{Adv}^{\mathrm{prf}}$ is the advantage in telling the $n_W$ families $(S(\mathsf{sd}),F(\mathsf{dt},\cdot),E(\mathsf{sd},\cdot))$ from private random functions. With random oracles it is at most $(Q+n_W)n_W2^{-256}$. Indeed, the $\mathsf{dt}$ and the $\mathsf{sd}$ are distinct except with probability $n_W^22^{-256}$. The two games then agree until $\mathcal{A}$ queries one of these strings, which the private game never reads.

## D. The theorems for all three sets

### Five facts

Theorem 1 uses the lattice arithmetic only through five facts, so one proof serves L34, L35 and D87. Theorem 2 uses the same facts, and its parts (b) and (c) also need Lemma 4 and, for D87, failure bounds that hold for the real blocks and the four-term $e'$.

The *table* of an address is its pair of values of $X$ and $E$. Each set will define *good keys* and, given a key, a table and $T$, *good randomness*, which is encryption randomness that leaves little enough noise.

**Fact 1 (spread).** *The value $u$ is unpredictable.* Call a value of $X$ *spread* if, for every $T$, uniform randomness gives each $u$ with probability at most $`p_{*}`$, and the squares of these probabilities sum to at most $`p_{\mathrm{col}}`$. (One can always take $`p_{\mathrm{col}}=p_{*}`$.) A fresh value of $X$, real or ideal, is spread except with probability $2^{-2200}$.

**Fact 2 (ideal distributions).** *The samplers are accurate.* Giving $n_W$ keys, $D$ tables and $T$ their ideal distributions costs $\epsilon_1$ in distance. Returning $D$ values of $X$, and $T$, to uniform bytes costs $\epsilon_2$. Giving $n_C$ randomness strings their ideal distribution costs $\epsilon_3$. Together, $\epsilon_1+\epsilon_2+2\epsilon_3\le\epsilon_s$.

**Fact 3 (failure).** *Decryption rarely fails.* Whether randomness is good does not depend on $\mu$, and good randomness makes Dec decode $\mu$. Under the ideal distributions, a key is bad with probability at most $\beta$. The fraction of randomness strings that are bad, counted as zero on bad keys, has mean at most $\delta$ over the key, the table and $T$.

**Fact 4 (keys).** *Addresses look uniform.* Under the ideal distributions, let an adversary make $D$ adaptive calls, each of which names one of $n_W$ keys and returns a fresh value of $X$ with its $b$. Its advantage in telling these from calls with uniform $b$ is at most $\epsilon_k$.

**Fact 5 (sender).** *A ciphertext to a uniform address looks uniform.* For an ideal value of $X$, a uniform $b$, any $T$ and ideal randomness, the advantage in telling $(u,v_0)$ from uniform is at most $\epsilon_c$.

Sections E and F prove these facts with the following constants. [A script](../../code/delivery/lwe-diversified-addresses/bounds.py) recomputes the numbers in their proofs, and the bounds that we evaluate below ([output](../../code/delivery/lwe-diversified-addresses/bounds.out)).

| | L34 | L35 | D87 |
|-|-|-|-|
| $`p_{*}`$ | $2^{-1448}$ | $2^{-2147}$ | $2^{-4160}$ |
| $`p_{\mathrm{col}}`$ | $2^{-1915}$ | $2^{-2749}$ | $2^{-4160}$ |
| $\epsilon_s$ | $(D+n_W)2^{-193}$ | as L34 | $2^{-139.6}D+2^{-84}$ |
| $\beta$ | 0 | 0 | $2^{-128.2}$ |
| $\delta$ | $2^{-278.6}$ | $2^{-204.3}$ | $2^{-227}$ |
| $\epsilon_k$ | $\mathrm{Adv}^G+2^{-254}$ | as L34 | $(30.2D+n_W)\mathrm{Adv}^M+n_W\beta+2^{-135.7}D$ |
| $\epsilon_c$ | $`1.09\,\mathrm{Adv}^B`$ | $`1.09\,\mathrm{Adv}^B`$ | $\mathrm{Adv}^M$ |

### Privacy

The bound has two parts. $\Delta_k$ is the cost of removing the keys and making the addresses uniform, and $\Delta_c$ is the further cost of making the ciphertexts uniform.

**Theorem 1 (privacy).** Take L34, L35 or D87, and an adversary that queries the random oracles classically, within the counts of Section C. Let

```math
\Delta_k=\epsilon_k+\mathrm{Adv}^{\mathrm{prf}}+\epsilon_s+n_W\beta+(Q_1+n_C)D^{*}\delta+\frac{Q_D+(Q_1+D)n_d}{2^{256}}+2^{-600},
```

```math
\Delta_c=2Dn_1\epsilon_c+(Q+n_C)\,m\,2^{-247}.
```

The advantage in telling Real from Ideal is at most $\Delta_k+\Delta_c$. The advantage against unlinkability is at most $2\Delta_k$. Against IND-CCA, ANO-CCA or filler hiding it is at most $2\Delta_k+2\Delta_c$.

*Proof.* Games 1 to 5 take the keys out of Dec. Game 6 can then make the addresses uniform, and Games 7 to 9 do the same for the challenges. Call a probability *tiny* if it is below $2^{-604}$. Fewer than ten tiny terms occur, and they make up the $2^{-600}$. By Fact 1, all $2^{384}$ names and all the tables drawn below are spread, except with tiny probability.

*Game 1: private functions.* Give each wallet a private random key string and private random functions $`\mathsf{sg}_w(\cdot)`$ and $E_w(\cdot)$. This costs $\mathrm{Adv}^{\mathrm{prf}}$.

*Game 2: only issued addresses receive.* Dec now returns nothing as soon as it decodes a $d$ that $w$ has not issued. To be accepted at such a $d$, a ciphertext would in effect have had to guess the tag.

To see this, fix $(w,\mu,\mathsf{ad},d)$. Two values of $\mathsf{sg}$ give distinct points, which do not depend on $G$. By the Cauchy–Schwarz inequality they give equal $u$ with probability at most $`p_{\mathrm{col}}`$. There are $2^{64+247+256+128+511}=2^{1206}$ cases, so except with tiny probability at most one $\mathsf{sg}$ reproduces any given $u$. In Game 2 the value $`\mathsf{sg}_w(d)`$ is unread at such a call, so it is uniform and independent of the run and of all the other functions. The cost is $Q_D2^{-256}$ plus a tiny term.

*Game 3: issued names are new.* Stop with output 0 if a name just issued has occurred before, in a query to $X$ or $G$ or as an issued name. The tag is fresh at Issue, and each earlier name shares its $d$ with at most $n_d$ issues. So the stop has probability at most $p_0=(Q_1+D)n_d2^{-256}$, in Game 2 and also in Ideal. All later games stop in this way. Now the table of an address is unread until its Issue, and the game itself reads $X$ and $E_w$ only at issued names.

*Game 4: ideal distributions.* Give the keys, the tables and $T$ their ideal distributions, at cost $\epsilon_1$. Tables are independent and identically distributed, so we may draw them in advance: $D_1$ for each wallet, or one for each $i$ if owners are fixed. These are $`D^{*}`$ tables, each with a known key.

*Game 5: Dec is key-free.* Let $\mathcal{L}$ be the set of points at issued names that $\mathcal{A}$ or Chal has read so far. The key-free Dec reads no other point. Consider four events in Game 5, up to the last call to Dec.

- $`\mathcal{E}_0`$: a key is bad. This has probability at most $n_W\beta$.
- $`\mathcal{E}_1`$: a point of $\mathcal{L}$ has bad randomness. Such a point is first read after the Issue of its name, when its table is determined, and its value is independent of the keys, the tables, $T$ and the past. So it is bad with probability at most the sum of the bad fractions of all $`D^{*}`$ tables. By Fact 3, $`\mathcal{E}_1`$ without $`\mathcal{E}_0`$ has probability at most $`(Q_1+n_C)D^{*}\delta`$.
- $`\mathcal{E}_2`$: two points of $\mathcal{L}$ give the same $u$. This has probability at most $`2^{258}p_{*}`$, which is tiny.
- $`\mathcal{E}_3`$: in some call, the point that the real Dec would read lies outside $\mathcal{L}$ and gives the submitted $u$. That point is fixed by the key, $c$, $M$ and $H$, and its value is unread. So the probability is at most $`Q_Dp_{*}`$, which is tiny too.

Without these events the two forms of Dec agree. First take an input that is not a challenge pair. If the real Dec accepts, its point is in $\mathcal{L}$. Chal did not read it, since then $\mathsf{ad},\mu,\mathsf{nm}$, and so $c$, would be those of a challenge. So $\mathcal{A}$ read it, and it is the only point of $\mathcal{L}$ at which $c$ is valid. Conversely, if $c$ is valid at a queried point of an address $i$ of $w$, the randomness there is good. So the real Dec decodes $\mu$, finds $d_i$, recomputes $b_i$ and accepts.

Now take a challenge pair. If $w$ issued $i_j$, the randomness is good and the real Dec accepts with $`d_{i_j}`$. If not, acceptance would give a second point of $\mathcal{L}$, at another name, with the same $u$.

*Game 6: uniform addresses.* The keys and the values of $E$ are now used only to make $b_i$ at Issue. Make every $b_i$ uniform, at cost $\epsilon_k$ by Fact 4. The reduction sets $`X(\mathsf{nm}_i)`$ to the value that it is given.

Real and Game 6 differ by at most $\Delta_k$. With merged Dec, Game 6 never uses the owner of an address, which proves unlinkability.

*Game 7: distinct seeds.* Draw $\mu_j$ from the seeds not yet used with $`\mathsf{ad}_j`$. This costs $n_Cm2^{-247}$.

*Game 8: private challenges.* Chal uses a private uniform randomness string, mask and note key. Let $\mathsf{Hit}$ be the event that $\mathcal{A}$ ever queries $G$, $M$ or $K$ at an input that starts with some $`(\mu_j,\mathsf{ad}_j)`$. These prefixes are distinct, and Dec reads $M$ only at prefixes of $\mathcal{A}$'s queries. So Games 7 and 8 agree unless $\mathsf{Hit}$ occurs.

*Game 9: uniform challenges.* Give the private randomness its ideal distribution. Then make each $`(u_j,v_{0,j})`$ uniform by Fact 5, with one hybrid for each address $i$ and each $t\le n_1$. The reduction sets $`X(\mathsf{nm}_i)`$ and $b_i$ at the $i$-th Issue, uses its sample for the $t$-th challenge to $i$, and computes the rest from public data. The probability of any efficiently testable event moves by at most $\epsilon_3+Dn_1\epsilon_c$. We pay this twice, for the output and for $\mathsf{Hit}$.

In Game 9 every $(c_j,k_j)$ is uniform and no $\mu_j$ is read. Each $\mu_j$ is uniform on its own, and a query shares its label with at most $m$ of them. So $\mathsf{Hit}$ has probability at most $Qm2^{-247}$.

Returning $X$ and $T$ to uniform bytes costs $\epsilon_2$, and gives Ideal with the stop. Adding the stop to Game 2 and to Ideal lowers the probability of output 1 by two amounts in $[0,p_0]$, so we pay $p_0$ only once.

For the last three notions, wrap $\mathcal{A}$ into an adversary of this game for each value of $\gamma$. Each wrapped run of Real is within $\Delta_k+\Delta_c$ of Ideal, where the two wrappers give $\mathcal{A}$ the same view. ∎

Each reduction runs $\mathcal{A}$ once and records its queries. It adds one Enc for each query to $G$ and each challenge, about one key for each New and one Addr for each Issue, and one lookup for each call to Dec. It stores one ciphertext for each query to $G$. So its time and memory exceed those of $\mathcal{A}$ by terms linear in the counts, and for D87 by the fixed cost given at the end of Section F. It also sets the values of $X$ at issued names, so the oracles must be programmable.

Substituting the constants, the bound on $\mathrm{Adv}^{\mathrm{prf}}$ and $Q_1\le Q$ gives

```math
\Delta_k\le\epsilon+(Q+n_C)D^{*}\delta+\frac{(Q+n_W)n_W+Q_D+(Q+D)n_d+5}{2^{256}},
```

where $\epsilon=\mathrm{Adv}^G+2^{-193}(D+n_W)$ for the Gaussian sets, and

```math
\epsilon=(30.2D+n_W)\mathrm{Adv}^M+2^{-127.2}n_W+2^{-135.6}D+2^{-84}
```

for D87.

The next table evaluates $2\Delta_k+2\Delta_c$ without its Module-LWE terms, rounded up, with $m=1$ and every other count at its maximum. With adaptive owners $`D^{*}=2^{128}`$, and the failure term dominates. Section G lists the terms separately, and for L35 too.

| | $Q=0$ | $Q=2^{128}$ |
|-|-|-|
| L34, fixed owners | $2^{-124}$ | $2^{-61}$ |
| L34, adaptive owners | $2^{-85}$ | $2^{-21}$ |
| D87, fixed owners | $2^{-62}$ | $2^{-33}$ |
| D87, adaptive owners | $2^{-33}$ | vacuous from $Q=2^{98}$ |

The Module-LWE terms can give out sooner. To see where, model each advantage as the reduction's running time divided by the classical [core-SVP cost](../../conventions.md#lattices), which is $2^{182}$ on L34's sender side, $2^{251}$ on L35's and $2^{252}$ for D87. The sender's term in $2\Delta_c$ is about $2^{130}$ times the advantage. Issuing and paying alone take $2^{65}$ steps at these counts, so in this model $2\Delta_k+2\Delta_c$ exceeds 1 for L34, even with no queries and no calls to Dec. For L35 and D87 the term reaches 1 at times near $2^{121}$ and $2^{122}$, short of the $2^{128}$ calls to Dec that the counts allow. With $D=n_1=2^{40}$, it does so near $2^{100}$ for L34. The bound on unlinkability has no such term, and its key-side term reaches 1 only at times near $2^{273}$ for L34 and L35 and $2^{182}$ for D87.

Part of the sender's loss pays for guessing who is paid. If the address of each challenge is settled before the game, Game 9 needs only one hybrid for each challenge, and $n_C$ replaces $Dn_1$. With $2^{64}$ payments, L34's term then reaches 1 near $2^{116}$. [The dual and hybrid attacks](../../code/shared/lattice_prices.out) take 6 to 12 bits off all the figures for the sender.

### Opened payments and wallets

The game never shows a challenge's seed. But Enc is public, so a wrapper can make a payment from its own queries, and show its seed at any time. Hence the bound on unlinkability holds if every payment may be opened later. The other three hold if the game also makes ordinary payments, which do not depend on $\gamma$, and those may be opened. The wrapper's queries count in $Q$ and $Q_1$.

Now let $\mathcal{A}$ also open wallets as it goes. Suppose that only one call to Issue or Chal uses $\gamma$, and that $\mathcal{A}$ never opens a wallet that this call names, directly or through an address. For each ordered pair of wallets, a reduction runs all the others itself, and outputs 1 only if $\mathcal{A}$ does and the call names its pair. Summing over the pairs bounds the advantage by $n_W^2$ times the bound for two wallets, or $n_W$ times the bound for one in IND-CCA and filler hiding. Again the reduction's queries count in $Q$ and $Q_1$. Our sets make no allowance for these factors, and we have no such argument for Real against Ideal.

### Payments arrive

A malicious payer might search for a seed on which decryption fails. The recipient's scan would miss that payment, although the payer could show that it was properly encrypted. Call $(\mathsf{nm},\mu,\mathsf{ad})$ *lost* under a key if Dec does not decode $\mu$ from the output of Enc at the honest $b$.

The search is easier for an attacker who holds the detection key, as a server that scans for the wallet would, since it can try many addresses as well as many seeds. It is easier still for one who chooses the key, as a member of a shared account might. The next theorem covers all three cases, and needs no lattice assumption.

**Theorem 2 (delivery and binding).** Let $\mathcal{A}$ make classical queries, and let $`\epsilon_{\chi}`$ be $2^{-193}$ for the Gaussian sets and $2^{-170}$ for D87. In (b) to (d), $Q$ includes the queries that test $\mathcal{A}$'s output. Parts (b) and (c) need $F,S,E,X,G,T$ to be random oracles even under known keys.

(a) In Real, $\mathcal{A}$ outputs a lost triple at an issued address with probability at most $\Delta_k-\epsilon_k$, evaluated at $Q_1=Q+1$. The same bound holds for the probability that some call to Dec accepts an unissued $d$.

(b) Given all $n_W$ honest detection keys, $\mathcal{A}$ finds a lost triple, for any $d$, with probability at most $`n_W(Q^2\delta/2+\beta)+(Q+n_W)\epsilon_{\chi}`$.

(c) Choosing $\mathsf{sd}$ itself, $\mathcal{A}$ finds a lost triple, at the honest $b$ of that $\mathsf{sd}$, with probability at most $`Q^3\delta/3+Q(\beta+\epsilon_{\chi})`$.

(d) For any keys, $\mathcal{A}$ finds distinct triples $(\mathsf{nm},b,\mu)$ that give the same $c$ under the same $\mathsf{ad}$ with probability at most $`Q^2(2^{-257}+p_{*})+2^{-1800}`$.

(e) Under a given label, a wallet accepts a uniform $c$ with probability at most $`2^{375-|c|}<2^{-11500}`$, where $|c|$ is in bits.

*Proof.* (a) The events are testable, so we pass to Game 5 and add the final point to $\mathcal{L}$. A lost triple has bad randomness, which is the event $`\mathcal{E}_1`$. The second claim is Game 2.

(b) By Lemma 4, couple each output of $\mathsf{Smp}$ with exact independent values, so that they are equal except with probability $`\epsilon_{\chi}`$. At most $Q+n_W$ outputs are read.

Now answer queries from lists drawn in advance. The $t$-th name to appear in a query to $X$ or $E$ gets the $t$-th value of $X$ and, for each wallet, the $t$-th value of $E$. The $j$-th new point of $G$ gets the $j$-th randomness string. A lost triple under a good key then gives indices $(w,t,j)$ at which the randomness is bad, and each such event has probability at most $\delta$. Since $t+j\le Q$, there are at most $Q^2/2$ pairs $(t,j)$. For D87, Lemma 15 covers the four-term $e'$, and Lemmas 12 and 13 cover untilted blocks.

(c) Index the strings $\mathsf{sd}$ too, by their first appearance in a query to $S$ or $E$, and draw one value of $E$ for each pair of indices. The indices $(l,t,j)$ that are reached have $\max(l,t)+j\le Q$, and there are at most $`\sum_{j\ge 1}(Q-j)^2\le Q^3/3`$ of them.

(d) If the two points are equal, $H$ has a collision. Otherwise, fix an $X$ under which all names are spread. Each new value of $G$ then gives an earlier $u$ with probability at most $`Qp_{*}`$.

(e) An accepted $c$ is determined by $(\mu,d)$, which has 375 bits. ∎

For D87, the failure term reaches 1 at $2^{114}$ queries against an attacker who holds one key, at $2^{82}$ against one who holds $2^{64}$ keys, and at $2^{76}$ against one who chooses the key. For L34 the last two figures are $2^{107}$ and $2^{93}$, and the first, $2^{139}$, lies beyond our range of $Q$. Part (c) says nothing about a recipient who publishes some other $b$, and a payer cannot test whether $b$ is honest.

### No state is needed

**Proposition 1 (no state).** Addr and Dec are functions of $\mathsf{dt}$ and their inputs, and Enc is a function of its inputs. Theorems 1 and 2 still hold when clones of a wallet, or a wallet that was restored or rolled back, repeat calls with all inputs equal (and, for a payment, with the same note contents). If wallets draw $d$ uniformly, some wallet repeats a $d$ with probability at most $DD_12^{-129}$.

*Proof.* No algorithm reads or writes a store. A repeated Issue$`(w,d)`$, or a repeated Enc on equal inputs, returns a string that $\mathcal{A}$ already holds. With $D_w$ addresses in wallet $w$, the union bound for a repeated $d$ is $`\sum_w\frac{D_w(D_w-1)}{2}\,2^{-128}`$. ∎

So random diversifiers begin to repeat near $2^{64}$ addresses in one wallet. A repeat gives the same address twice, which links its two holders but loses no funds.

Labels need more care. The theorems take each seed to be uniform, while the cell design derives it by a PRF, keyed by the payer's outgoing viewing key, from the KEM id, the label, the payment key and the address's 16-byte check. It adds fresh bytes only if the payer keeps no record of the payment. So a seed is as good as uniform if the attacker lacks that key and no other payment gives the PRF the same input. Against an attacker who holds the key, the 32 fresh bytes do the same as long as they stay secret, with the function as a random oracle. Without fresh bytes, two different builds that shared a label would give equal ciphertexts exactly when their payees were equal, and would then use one note key for two notes.

The nullifier in the label does not prevent this. The ledger makes nullifiers unique only among mined transactions, while clones and retries can broadcast one nullifier twice. It is the nonce $N$, which binds the whole build, that separates the labels. By Lemma U in Appendix C.8 of [the cell design](../systems/cell-design.md), distinct honest builds have distinct labels, except with probability $n^22^{-193}$ for an account that makes $n$ cells, or $2^{-65}$ at $n=2^{64}$. This needs the hypothesis of Lemma H there: either the wallet's fresh randomness is good, or the secret key that it mixes in is hidden. That error, and the advantage against the PRF, come on top of $\Delta_k$ and $\Delta_c$.

### Anonymity is only computational

Under the right key, $z$ lies near a codeword, so an observer with unlimited computation can try every key, even without seeing an address. Suppose that each key $s$ in a set $\mathcal{K}$ has a set $V_s$ of density $2^{-l}$ that contains the $(u,v)$ of an honest payment, except with probability $\tau$. The observer tests whether some $V_s$ contains all of $j$ given pairs. By two union bounds, this tells $j$ payments to one wallet from uniform strings with advantage at least $1-j\tau-|\mathcal{K}|2^{-jl}$.

## E. The five facts for the Gaussian sets

The Gaussian sets assume as many samples as they need, so their two reductions are short, and the real work is in the failure bound. We begin with the rounding, which takes uniform residues to exactly uniform bytes and leaves an error whose distribution we know.

**Lemma 5 (rounding at a prime).** Let $P=2^B$, and recall that $q=2h+1$.

(a) For uniform $y$ and $j$, and for every $t$, $`\mathrm{Rd}_B(y;j,t)`$ is uniform.

(b) The relation $qb-t+h\equiv P\bar{b}+i\pmod{Pq}$ is a bijection between $(b,t)\in[0,P)\times[0,q)$ and $(\bar{b},i)\in[0,q)\times[0,P)$, in which $`\bar{b}=\mathrm{Lf}_B(b;t)`$.

(c) Let $w=\big((Py+j+t)\bmod q\big)-h$. Rounding $y$ and lifting the result gives $y+\varepsilon$ modulo $q$, where $\varepsilon=\lfloor(j-w)/P\rfloor$. For uniform $t$, the integer $w$ is uniform on $[-h,h]$, whatever $y$ and $j$ are. For uniform $j$ and $t$, the error $\varepsilon$ is symmetric and $\big((q/P)^2/12+\frac{1}{4}\big)$-subgaussian.

(d) For a bit $C$, adding $CP/2$ modulo $P$ between rounding and lifting gives $y+qC/2+\varepsilon_v$ modulo $q$, where $`|\varepsilon_v+w/P|<1`$.

*Proof.* (a), (b) Both $Py+j+t$ and $qb-t+h$ run once through the residues modulo $Pq$, and rounding and lifting depend only on those residues.

(c) The rounded value $b$ has $qb-t+h\equiv Py+j-w\pmod{Pq}$, which gives the formula for $\varepsilon$. Given $w$, a uniform $j$ makes $\varepsilon$ one of the two integers next to $-w/P$, with mean $-w/P$. This rule treats $w$ and $-w$ alike, so $\varepsilon$ is symmetric. In $\mathbb{E}e^{a\varepsilon}$, the choice between the two integers contributes a factor $e^{a^2/8}$ by Hoeffding's lemma, and Lemma 2(b) gives the rest.

(d) Since $qP/2=Ph+P/2$, we get $\varepsilon_v=\lfloor(j-w+CP/2)/P\rfloor-C/2$, and the floor differs from $-w/P+C/2$ by less than 1. ∎

### Spread and ideal distributions

Fact 2 is Lemma 4, used once for each key and once for each address, with $\epsilon_2=\epsilon_3=0$. For Fact 1 we show that, for almost every $A$, different secrets $r$ give different values $u$, so that $u$ is at least as hard to predict as $r$.

**Lemma 6 (spread).** Except with probability $2^{-2208}$ over $A$, the value $u$ determines $r$, for every $T_u$. So $`p_{*}`$ can be the largest mass of $`\mathsf{B}_{\eta}^{256k'}`$, which is $`(3/8)^{1024}<2^{-1448}`$ in L34 and $`(5/16)^{1280}<2^{-2147}`$ in L35. Likewise $`p_{\mathrm{col}}`$ can be the sum of its squared masses, $`(35/128)^{1024}<2^{-1915}`$ or $`(231/1024)^{1280}<2^{-2749}`$.

*Proof.* Suppose that two randomness strings give the same $u$, with $f=r-r'\ne 0$. Two residues that round to the same 14-bit value are at most 4 apart modulo $q$. Allowing for the two errors $e_1$, each coefficient of $fA$ must lie in a window of $9+4\eta$ values around zero. We take a union bound over $f$ and over these targets for $fA$.

Let $Z$ be the set of slots where all the entries of $f$ vanish, and put $n=256-|Z|$. By Lemma 3 with $B=2\eta$, we have $|Z|\le 95$ in L34 and $|Z|\le 105$ in L35. By the same lemma there are at most $(4\eta+1)^{k'n}$ such $f$, and at most $(9+4\eta)^{3n}$ targets, since $fA$ also vanishes on $Z$. Its other $3n$ slot values are independent, and each takes a given value with probability at most $2^{-16}$.

The product is $(9^4\cdot 17^3\cdot 2^{-48})^n\le 2^{-23.05\cdot 161}$ in L34, and $(13^5\cdot 21^3\cdot 2^{-48})^n\le 2^{-16.32\cdot 151}$ in L35. Over the $2^{256}$ sets $Z$, this comes to $2^{-3455}$ or $2^{-2208}$. For every other $A$, two independent strings give the same $u$ only if they give the same $r$, which bounds the sum of squares. ∎

### The two reductions

The assumed instance has one secret, and it must serve up to $2^{64}$ wallets with independent keys. A hybrid argument over the wallets would lose a factor $n_W$. We avoid that loss with the usual passage to *normal form*, which spends three samples to cancel the instance's secret and leaves their errors as a new, short secret. Spending three fresh samples for each wallet gives each its own key.

**Lemma 7 (keys).** Fact 4 holds with $\epsilon_k=\mathrm{Adv}^G+2^{-254}$. The reduction uses one instance for all wallets, and on average at most $1.012k'D+3.02n_W$ samples.

*Proof.* First pass to integer coefficients. Here $R^{\vee}=R/256$, and the canonical embedding is 16 times an isometry. So a sample $(a,y)$ has $256qy=\langle a,s'\rangle+e\bmod qR$, where $s'\in R_q^3$ and $e$ has independent normal coefficients of deviation $16\alpha q/\sqrt{2\pi}=23$. Replace $y$ by $256qy$, rounded to the nearest integers. This makes the error follow $\chi$ exactly, and keeps a uniform $y$ uniform.

For each wallet, take triples of fresh samples $(A_0,y_0)$ until $A_0$ is invertible. A try fails with probability at most $256/(q-1)=2^{-8}$. To make a row for that wallet, map a fresh sample $(a,y)$ to

```math
a'=-A_0^{-\top}a,\qquad y'=y+\langle a',y_0\rangle.
```

In the real case $y_0=A_0s'+e_0$, so $y'=\langle a',e_0\rangle+e$ is a sample under the key $e_0$. Wallets use disjoint samples, so their keys are independent. In the uniform case $y'$ is uniform.

Our matrices have no zero slot values, so drop the row if $a'$ has one, which happens with probability at most $768/q$. Both tests read only the first parts of the samples, so the rows that we keep are independent and have the right distribution. Stack $k'$ of them to get $A$, draw $t$ and $j_b$, and round. In the uniform case the result is uniform by Lemma 5(a). Within the counts of Section C, cutting each loop off after 50 tries fails with probability below $2^{-254}$ in all, the same in both cases. ∎

On the sender's side the reduction works backward. Its challenge supplies a uniform $\bar{b}$, and it needs an address and a dither that lift to exactly that value.

**Lemma 8 (sender).** Fact 5 holds with $`\epsilon_c=1.09\,\mathrm{Adv}^B`$.

*Proof.* Given a challenge $(Y,y)$, write $Y=(A\mid\bar{b})$, draw $i$ uniformly for each coefficient, and define $(b,t)$ by Lemma 5(b). Our 16-bit words cannot express a zero slot value in $A$ or a dither of $2^{16}$, so output 0 if either occurs. These $1024k'$ tests are independent and read only $(Y,i)$, so all pass with probability $(1-1/q)^{1024k'}>1/1.09$. In that case $(A,t,b)$ has exactly the required distribution. Rounding $y$ with fresh $j_u,j_v$ then gives the $(u,v_0)$ of Enc in the real case, and uniform values otherwise, by Lemma 5(a). ∎

### Decryption failures

Write $\varepsilon_b$ and $\varepsilon_u$ for the rounding errors of $b$ and $u$, and $w_b,w_u,w_v$ for the values $w$ of the three roundings. By Lemma 5, Dec computes $z\equiv\frac{q}{2}\mathcal{C}(\mu)+\zeta$, where each coefficient of the noise $\zeta$ is within 1 of that of

```math
\zeta^{\circ}=r(e+\varepsilon_b)-(e_1+\varepsilon_u)s+e_2-w_v/p_v.
```

This does not depend on $\mu$. Every key of a Gaussian set is good, and we call the randomness *good* if the $|\zeta_i^{\circ}|$ at every four distinct indices sum to less than $q-4$. Lemma 1 then applies for every $\mu$.

The four coefficients come from the same ring products, so we cannot treat them as independent. Instead we bound each signed sum of four directly. A *pattern* is an element $`\mathsf{c}=\sum_{i\in I}\pm X^i`$ with $|I|=4$, and the randomness is bad exactly when $\langle\mathsf{c},\zeta^{\circ}\rangle\ge q-4$ for some pattern. We give each pattern a Chernoff bound, and add these up over all 2.8 billion patterns.

The dependence enters through the numbers $`\nu_{\omega}=|\mathsf{c}(\omega)|^2/4`$, which average 1 over the complex roots. The last sum in the next lemma is its price, and would vanish if every $`\nu_{\omega}`$ were 1.

**Lemma 9 (failure).** Let $x$ run over the $k'$ entries of $r$, with $`v_x=v_{\chi}+(q/2^{11})^2/12+\frac{1}{4}`$, and over the three entries of $e_1+\varepsilon_u$, with $`v_x=v_{\chi}`$. Write $x_0$ for one coefficient of $x$. For $\lambda>0$, let

```math
\vartheta_x=4\lambda^2v_x,\qquad Z_x=\mathbb{E}e^{\vartheta_xx_0^2/2},\qquad v'_x=\sup_{i\ge 1}\Big(\frac{m_{2i}}{(2i-1)!!}\Big)^{1/i},
```

where the $`m_{2i}`$ are the moments of $x_0$ after *exponential tilting*, which multiplies its masses by $e^{\vartheta_xx_0^2/2}/Z_x$. With $\omega$ running over the 128 pairs, put

```math
\Gamma=-\lambda(q-4)+\eta\lambda^2+4\ln\mathrm{shc}\frac{\lambda q}{2p_v}+\sum_x\Big(256\ln Z_x-\sum_{\omega}\ln\big(1-\vartheta_xv'_x(\nu_{\omega}-1)\big)\Big),
```

or $\Gamma=\infty$ if the argument of a logarithm is not positive. Then Fact 3 holds with $\beta=0$ and any $`\delta\ge 1.02\sum_{\mathsf{c}}\min_{\lambda}e^{\Gamma}`$.

*Proof.* Take the address's dither $t$ to be uniform on $[0,q)$. Against this, its true distribution has density at most $`(q/(q-1))^{1280}<1.0198`$, and the factor 1.02 also absorbs those of Lemma 2(d). By Lemma 5(c), applied in turn to $t,T_u,T_v$, the vectors $w_b,w_u,w_v$ are uniform, and independent of each other, the secrets, the errors and the rounding words. So all the coefficients of $r,e,\varepsilon_b,e_1,\varepsilon_u,s,e_2,w_v$ are independent.

Apply Markov's inequality to $e^{\lambda\langle\mathsf{c},\zeta^{\circ}\rangle}$. The terms $e_2$ and $w_v$ give the second and third summands of $\Gamma$. The rest of $\zeta^{\circ}$ is a sum of products $\pm xy$, where $y$ is an entry of $e+\varepsilon_b$ or of $s$ and has $v_x$-subgaussian coefficients. For each product,

```math
\langle\mathsf{c},xy\rangle=\langle\mathsf{c}(X)x(X^{-1}),y\rangle,\qquad\Vert\mathsf{c}(X)x(X^{-1})\Vert^2=4x^{\top}\Omega x,
```

where the matrix $\Omega$ has each $`\nu_{\omega}`$ twice as an eigenvalue, and has $\Vert\mathsf{c}\Vert^2/4=1$ all along its diagonal. So averaging over $y$ leaves at most $e^{\vartheta_xx^{\top}\Omega x/2}$.

Tilting accounts for the diagonal exactly: the mean of this quantity is $Z_x^{256}$ times the tilted mean of $e^{\vartheta_xx^{\top}(\Omega-I)x/2}$. The tilted distribution is symmetric, and so $`v'_x`$-subgaussian by comparing series. The remaining exponent is affine in each coordinate of $x$. We may therefore replace the coordinates, one at a time, by normal variables of variance $`v'_x`$, and the normal integral gives the last sum. ∎

Multiplying a pattern by one of the 512 powers of $X$ does not change $\nu$, and can bring any of its four terms to $+1$. So the whole sum is 128 times the sum over the $8\binom{255}{3}$ patterns that contain $+1$. [Our program](../../code/delivery/lwe-diversified-addresses/failure_gaussian.c) enumerates these in floating point, with $\lambda$ on a grid, and gives $\delta=2^{-278.6}$ for L34 and $2^{-204.3}$ for L35. In $`v'_x`$ it needs only $`i<30`$. The later terms are below the variance, because $|x_0|\le\eta$ for $r$ and $|x_0|\le\eta+2$ otherwise. [A plainer bound](../../code/delivery/lwe-diversified-addresses/failure_plain.c), without the tilting, gives $2^{-267}$ and $2^{-199}$.

These bounds take $s$ and $e$ to follow $\chi$ exactly. The real KEM draws each from one run of $\mathsf{Smp}$, so its mean failure rate is at most $\delta$ plus twice the distance in Lemma 4. That is below $2^{-192}$ in both sets.

Here and in the next section, $\delta$ is a mean over the public dithers $T$ as well, while a network has just one $T$. By Markov's inequality, all but a fraction $2^{-a}$ of the values of $T$ give a mean of at most $2^a\delta$.

## F. The five facts for D87

The heart of this section is Fact 4. Recall that a key is a short pair $(s,e_0)$, and that each row of an address has the error $\rho e_0-\varepsilon s+e'$, for fresh Gaussian $\rho$, $\varepsilon$ and $e'$.

**Theorem 3 (eight samples give any number).** Under the ideal distributions, let an adversary make $D$ adaptive calls, each of which names one of $n_W$ keys. Either every call returns $(A,As+f)$ under that key, with a fresh uniform $A$ and a fresh error $f$, or every call returns uniform values. The advantage in telling which is at most

```math
(30.2D+n_W)\,\mathrm{Adv}^M+n_W\beta+2^{-135.7}D,
```

where $\beta=2^{-128.2}$. The adversary may be quantum, with classical calls. Fact 4 holds with this bound as $\epsilon_k$.

We give the idea now, and the proof at the end of the section.

### Why the reduction needs negative weights

If each row of $A$ were $\rho A_0+\varepsilon$, with the same $\rho$ and $\varepsilon$ as in its error, the key would matter only through one ordinary public key $b_0=A_0s+e_0$. But real rows are uniform and independent of their errors. So we must show that $\rho A_0+\varepsilon$ looks uniform, even to someone who holds the key and sees the error.

Now $\rho A_0+\varepsilon$ is itself a Module-LWE instance, with the secret $x=(\rho,\varepsilon)$, and the error is a noisy hint about $x$. Given the hint, $x$ is still a discrete Gaussian, though off center and narrower in some directions. At our parameters its variance starts at 196 and, except for rare bad keys, stays above 20 in every direction. So $x$ is very nearly a spherical Gaussian of variance 14, plus a Gaussian *remainder* that the reduction can sample. If the secret of its own challenge followed $`\mathsf{D}_{14}`$, the reduction could add the remainder to it by linearity, and we would be done.

The secret in ML-DSA-87's instance follows $\mathsf{U}$, the uniform distribution on five values. We would like to top it up to $`\mathsf{D}_{14}`$ by adding independent noise to each coefficient, from some distribution $\kappa$, the *kernel*. No kernel can do this exactly. A value from $\mathsf{U}$ is uniform modulo 5, and stays so whatever independent noise we add. But $`\mathsf{D}_{14}`$ gives the multiples of 5 a mass of about $\frac{1}{5}+6\cdot 10^{-6}$, and we want an error near $2^{-138}$.

So we aim at a slightly different target. We correct the mass of each class modulo 5, and spread the correction thinly, under a much wider Gaussian. The result is $`\mathsf{D}_{14}`$ plus a faint, wide ripple of period 5, and some $\kappa$ takes $\mathsf{U}$ to it exactly. The ripple does no harm, because the remainder is still to be added. Along any one coordinate, with the others fixed, the remainder has variance at least 131, which smooths a ripple of period 5 away almost perfectly.

The catch is that the ripple outlasts the tails of $`\mathsf{D}_{14}`$. So the target is negative in places, and so is $\kappa$. Its negative weights total only $1.7\cdot 10^{-4}$, but that again is far too much to ignore.

A reduction cannot draw a value with negative probability. It can, however, *subtract an advantage*, by flipping its answer. Suppose that a kernel has weight $1.1$ at one value and $-0.1$ at another, and that a distinguisher has signed advantages $a$ and $b$ when these values are added. The reduction draws them with probabilities $11/12$ and $1/12$, and flips the distinguisher's bit on the second. Its own advantage is then $(1.1a-0.1b)/1.2$. That is the signed mixture that we wanted, divided by the sum of the absolute weights. For our kernel, over all 3,584 coefficients of $x$, this sum is below 3.3.

### Rounding and Gaussian sums

**Lemma 10 (rounding).** Write $py+j=uq+t$ with $t\in[0,q)$, so that $`u=\mathrm{Cp}_p(y;j)`$, and let $g=(t-\frac{q-1}{2})/p$. Then $`\mathrm{Dp}_p(u)=y-g-o`$, for an offset with $`|o|<1`$. For even $p$ and a bit $C$, $`\mathrm{Dp}_p\big((u+Cp/2)\bmod p\big)\equiv y+qC/2-g-o'\pmod q`$, with $`|o'|<1`$. If $y$ and $j$ are uniform, so is $u$. If $y$ is uniform and $j$ is fixed, $t$ is uniform.

*Proof.* Since $y=(uq+t-j)/p$, the offset $o$ is the fractional part of $(2u+1)q/2p$, minus $(j+\frac{1}{2})/p$. The same holds for $o'$, with another fractional part. For the last two claims, $py+j$ is uniform on $[0,pq)$, and $p$ is a unit modulo $q$. ∎

For a positive definite matrix $\Sigma$ and a real center $\mathbf{c}$, let $\mathsf{D}(\Sigma,\mathbf{c})$ be the distribution on $\mathbb{Z}^N$ with mass proportional to $\exp(-(x-\mathbf{c})^{\top}\Sigma^{-1}(x-\mathbf{c})/2)$. We write $`*`$ for convolution, an $N$-th power for the product of $N$ copies, and $\Vert\cdot\Vert_1$ for the sum of absolute values.

Discrete Gaussians behave like continuous ones if they are wide enough. It suffices that each coordinate is wide when the others are fixed, and the diagonal of $\Sigma^{-1}$ measures just that.

**Lemma 11 (Gaussian sums).** Let $\Pi$ be positive definite of size $N\le 2^{12}$, with diagonal entries at most $1/w$ for some $w\ge 1$, and let $\xi=2.1e^{-2\pi^2w}$.

(a) The sum of $\exp(-(x-\mathbf{c})^{\top}\Pi(x-\mathbf{c})/2)$ over $\mathbb{Z}^N$ is $(2\pi)^{N/2}(\det\Pi)^{-1/2}$, up to a factor in $[(1-\xi)^N,(1+\xi)^N]$. For $w\ge 12.6$, we have $`N\xi<2^{-345}`$.

(b) For $w\ge 12.6$, $\mathsf{D}(\Pi^{-1},\mathbf{c})$ can be sampled coordinate by coordinate, to within distance $2^{-344}$.

(c) If $1/v+1/w\le 1/12.6$, then $`\Vert\mathsf{D}_v^N*\mathsf{D}(\Pi^{-1},\mathbf{c})-\mathsf{D}(\Pi^{-1}+vI,\mathbf{c})\Vert_1\le 2^{-344}`$.

*Proof.* (a) Complete the square in $x_1$. By Poisson summation, the sum over $x_1$ is $`\sqrt{2\pi/\Pi_{11}}`$ up to a factor $1\pm\xi$. The remaining quadratic form is a Schur complement, whose diagonal is no larger, so we can induct.

(b) Sample the coordinates in the reverse order, each from its one-dimensional Gaussian. The product of their masses is the target's weight divided by $N$ such sums. So its ratio to the target varies by a factor of at most $((1+\xi)/(1-\xi))^N\le 1+2^{-344}$.

(c) By completing the square, the convolution at $z$ is the weight of $\mathsf{D}(\Pi^{-1}+vI,\mathbf{c})$ at $z$, times a constant, times a sum as in (a) for $\Pi+I/v$. ∎

**Lemma 12 (ideal distributions).** Fact 2 holds with $\epsilon_s=2^{-139.6}D+2^{-84}$. Also, the density of up to 1,010 uniform blocks against tilted ones is at most $1+2^{-110}$. That is enough for a key, a table, $T$ and one randomness string.

*Proof.* The sampler costs $2^{-170}$ per address. Next write $`e'=(x_{15}+6x_{16})+15(x_{17}+6x_{18})`$. [Summing with 120 digits](../../code/delivery/lwe-diversified-addresses/kernel.py) puts a coefficient of $`x_{15}+6x_{16}`$ within $2^{-151.5}$ of $`\mathsf{D}_{7252}`$, and the 3,584 such coefficients of an address cost less than $2^{-139.69}$. For $y,y'$ from $`\mathsf{D}_{7252}`$, the mass of $y+15y'$ at $z$ is the weight of $`\mathsf{D}_{v_2}`$ times a one-dimensional sum with $w=7252/226>32$. By Lemma 11(a), that step costs less than $2^{-900}$.

For one block, the density of the uniform distribution against the tilted one has mean 1, and takes two values that differ by $W/2^{512}\le 2^{-121}$. This gives the second claim. The density's variance is at most $2^{-244}$, and bounds the Kullback–Leibler divergence. Draw all the blocks in advance, in order of use. Divergences add, so by Pinsker's inequality $n$ blocks cost at most $\sqrt{n2^{-245}}$.

In each of $\epsilon_1$ and $\epsilon_2$ we have $n\le 867\cdot 2^{64}$, which gives $2^{-85.6}$. In $\epsilon_3$ we have $n\le 23\cdot 2^{64}$, which gives $2^{-88.2}$. Counted as in Fact 2, these sum to less than $2^{-84.3}$. ∎

### Good keys

The hint says most about $x$ at the complex roots where the key is large. So we measure the key $\mathbf{h}=(e_0,-s)$ by

```math
\mathcal{H}(\omega)=\sum_{j\le 14}|\mathbf{h}_j(\omega)|^2/512,
```

whose mean over keys is 14. A key is *good* if $\mathcal{H}(\omega)\le 140$ for every $\omega$.

In the next lemma, $\Sigma_0$ is the covariance of $x$ given the hint, and $\Sigma'$ is that of the remainder. The hint narrows at most 256 of the 3,584 directions, and says little about any one coefficient. That is how the remainder can be narrow in some directions and yet wide along every coordinate.

**Lemma 13 (good keys).** Under the ideal distributions a key is bad with probability below $2^{-128.27}$, and so below $\beta=2^{-128.2}$ even for untilted blocks. For $x\in R^{14}$ let $`\mathsf{H}x=\sum_jx_j\mathbf{h}_j`$, and let $\Sigma_0=(I/v_1+\mathsf{H}^{\top}\mathsf{H}/v_2)^{-1}$. For a good key, $\Sigma'=\Sigma_0-14I$ is positive definite, and the diagonal entries of its inverse are at most $1/131$.

*Proof.* Lemma 2(e) gives $\mathbb{E}e^{0.9\mathcal{H}(\omega)}\le 10^{14}$. By Markov's inequality at each pair of roots, a key is bad with probability at most $`128\cdot 10^{14}e^{-126}<2^{-128.27}`$.

Evaluation at $\omega$ turns $\Sigma_0^{-1}$ into a $14\times 14$ matrix. Its eigenvalue is $\pi_0=1/v_1$, except along the conjugate of $\mathbf{h}(\omega)$, where it is $\pi_1=\pi_0+512\mathcal{H}(\omega)/v_2$. A good key has $1-14\pi_1\ge 0.316$, so $\Sigma'$ is positive definite. Its inverse has the eigenvalues $\pi_i/(1-14\pi_i)$, and so at $\omega$ its $(j,j)$ entry is

```math
\frac{1}{182}+\frac{|\mathbf{h}_j(\omega)|^2}{v_2(1-14\pi_1)(1-14\pi_0)}.
```

A diagonal entry in the basis of coefficients is the mean of this over $\omega$. Since $`\Vert\mathbf{h}_j\Vert^2\le 1024`$, it is at most $1/131.1$. ∎

### Spread, the sender and failures

**Lemma 14 (spread and sender).** Facts 1 and 5 hold with $`p_{*}=p_{\mathrm{col}}=2^{-4160}`$ and $\epsilon_c=\mathrm{Adv}^M$.

*Proof.* We argue as in Lemma 6. A non-zero $r-r'$ has coefficients in $[-4,4]$, so by Lemma 3 the set $Z$ of slots where all its entries vanish has at most 66 elements. The seven entries of $(r-r')A$ are independent and uniform on the elements that vanish on $Z$, so their top 190 coefficients are uniform.

Two residues that round to the same 10-bit value are at most 8,184 apart. For $r$ and $r'$ to give the same $u$, each of those coefficients must then lie in a window of 16,377 values, less than a fraction $2^{-8.99}$ of the residues. That has probability below $2^{-11956}$, against $`9^{1792}<2^{5681}`$ values of $r-r'$. So for all but a fraction $2^{5681-11956}$ of the matrices, $u$ determines $r$, whose mass is $`5^{-1792}<2^{-4160.8}`$. Lemma 12 covers untilted blocks.

For Fact 5, write the challenge's matrix as $Y=(A\mid\bar{b})$, draw $b$ uniformly, and set $T_b=\mathrm{Dp}(b)-\bar{b}$. Then $(A,T_b,b)$ is uniform. Take tilted blocks with the digits of $(A,T_b)$, add $T$ to the challenge's vector, and round with fresh $j_u,j_v$. Lemma 10 covers the uniform case. ∎

For the failure bound, write $g_b,g_u,g_v$ for the values $g$ of the three roundings. By Lemma 10, $z\equiv\frac{q}{2}\mathcal{C}(\mu)+\zeta$, where $\zeta$ is

```math
\zeta^{\circ}=r(f-g_b)-(e_1-g_u)s+e_2-g_v
```

plus the effect of the offsets. Two of these are multiplied by $r$ and $s$, so together they move a coefficient by at most $2\cdot 2\cdot 1792+1=7169$. We call the randomness *good* if the $|\zeta_i^{\circ}|$ at every four distinct indices sum to less than $q'=q-4\cdot 7169$.

Again we add up a Chernoff bound for each pattern. What is new is that $f$ contains the key, so $rf$ has three random factors. To handle this, we sort the good keys into four *layers* by their largest $\mathcal{H}(\omega)$. The higher layers give more noise, but they are rarer, and the factor $\Xi_i$ below takes credit for that.

**Lemma 15 (failure).** Let $b,u,v$ have $p_b,p_u,p_v$ levels, with $p_v$ even. Let $v_b=(q/p_b)^2/12$ and $v_u=(q/p_u)^2/12+2$, and let the layers have the boundaries $`(\mathcal{H}_0,\ldots,\mathcal{H}_4)=(0,\,50,\,80,\,110,\,140)`$. For a pattern $\mathsf{c}$, a layer $`i<4`$, a parameter $\lambda>0$ and a root $\omega$, put $y=|\mathsf{c}(\omega)|^2$ and

```math
\varphi(t)=-7\ln\big(1-2\lambda^2y\,(v_2+v_b+512v_1t)\big),\qquad\kappa_0=\frac{\varphi(\mathcal{H}_{i+1})-\varphi(0)}{\mathcal{H}_{i+1}},
```

```math
\kappa_1=\kappa_0+2\lambda^2yv_u,\qquad\Psi(\tau)=\big((1-\kappa_0-\tau)(1-\kappa_1-\tau)\big)^{-7}.
```

Let $\Xi_0=1$. For $i\ge 1$ let $`\Xi_i=\min\big(1,\min_{\tau\ge 0}128e^{-\tau\mathcal{H}_i}\Psi(\tau)/\Psi(0)\big)`$, evaluated at the pattern's largest $y$. Take the fraction of randomness strings that are bad, counted as zero on bad keys. Under the ideal distributions, its mean over the key, the table and $T$ is at most

```math
\sum_{\mathsf{c}}\sum_{i<4}\min_{\lambda}\ e^{-\lambda q'+4\lambda^2}\,\mathrm{shc}\Big(\frac{\lambda q}{2p_v}\Big)^4\,\Xi_i\prod_{\omega}e^{\varphi(0)}\Psi(0),
```

where $\lambda$ and $\tau$ must keep the argument of the logarithm and both factors of $\Psi$ positive. The bound also holds if $e'$ is the four-term sum of Section B, with its terms from $`\mathsf{D}_{v_1}`$.

*Proof.* By Lemma 10, applied in turn to $T_b,T_u,T_v$, the vectors $g_b,g_u,g_v$ are uniform, and independent of each other, the secrets and the errors. Both forms of $e'$ are $v_2$-subgaussian, since $v_2=(1+6^2+15^2+90^2)v_1$. Apply Markov's inequality to $e^{\lambda\langle\mathsf{c},\zeta^{\circ}\rangle}$ on the layer where $`\max_{\omega}\mathcal{H}(\omega)`$ lies in $`(\mathcal{H}_i,\mathcal{H}_{i+1}]`$, with 0 included in the first layer. The terms $e_2$ and $g_v$ give the factors $e^{4\lambda^2}$ and $\mathrm{shc}(\lambda q/2p_v)^4$.

Write $|s(\omega)|^2$ and $|r(\omega)|^2$ for sums over the entries. Averaging over $e_1-g_u$, and over the $x_j$, $e'$ and $g_b$, leaves at most

```math
\prod_{\omega}\exp\Big(2\lambda^2yv_u\frac{|s(\omega)|^2}{512}\Big)\cdot\prod_{\omega}\exp\Big(2\lambda^2y\big(v_2+v_b+512v_1\mathcal{H}(\omega)\big)\frac{|r(\omega)|^2}{512}\Big).
```

Lemma 2(e) for $r$ turns the second product into $`\prod_{\omega}e^{\varphi(\mathcal{H}(\omega))}`$. By convexity, $\varphi(\mathcal{H}(\omega))\le\varphi(0)+\kappa_0\mathcal{H}(\omega)$ on the layer. Bound the layer's indicator by 1 or, for $i\ge 1$, by $`\sum_{\omega}e^{\tau(\mathcal{H}(\omega)-\mathcal{H}_i)}`$. Then Lemma 2(e) for $(e_0,s)$ gives $\Psi(\tau)$ at the root that this sum picks out, and $\Psi(0)$ at each of the others. Both $\kappa_0$ and $\kappa_1$ grow with $y$, and so does $\Psi(\tau)/\Psi(0)$. ∎

For D87, with $(p_b,p_u,p_v)=(2^{11},2^{10},2^4)$, [we compute](../../code/delivery/lwe-diversified-addresses/failure_eight_sample.c) that the sum is below $2^{-227.4}$, by enumerating the patterns in floating point with $y$ rounded up to a grid. So Fact 3 holds with $\beta=2^{-128.2}$ and $\delta=2^{-227}$, and by Lemma 12 the same $\delta$ serves for untilted blocks.

A real address also uses one run of $\mathsf{Smp}$. Adding the distance in Lemma 4 puts the real KEM's mean failure rate below $2^{-170}$, apart from bad keys.

### The signed kernel

We now build the kernel. Below, $\gamma$ is the corrected target and $\sigma$ is the ripple. We need two cases, one for a row beside its hint and an easier one for the last step of Theorem 3, where no hint remains.

**Lemma 16 (signed deconvolution).** Let $(v,w,N)$ be $`(14,\,131,\,3584)`$ or $`(40,\,156,\,3840)`$. There is a real function $\kappa$ on $\mathbb{Z}$, with sum 1, such that

```math
\Vert\mathsf{U}^N*\kappa^N*\mathsf{D}(\Sigma',\mathbf{c})-\mathsf{D}(\Sigma'+vI,\mathbf{c})\Vert_1\le 2\epsilon
```

for every $\mathbf{c}$ and every positive definite $\Sigma'$ whose inverse has diagonal entries at most $1/w$. With $L=\Vert\kappa\Vert_1^N$, the first case has $`L<3.3`$ and $`\epsilon<2^{-138.58}`$, and the second has $`L<1.01`$ and $`\epsilon<2^{-190.8}`$.

*Proof.* Let $V=1200$ be the variance of the wide Gaussian, and put

```math
\psi(x)=\frac{\mathsf{D}_v(x+5\mathbb{Z})-\frac{1}{5}}{\mathsf{D}_V(x+5\mathbb{Z})},\qquad\sigma(x)=\psi(x)\mathsf{D}_V(x),\qquad\gamma=\mathsf{D}_v-\sigma.
```

Then $\gamma$ has mass $\frac{1}{5}$ on each class modulo 5. Define

```math
\kappa(x)=5\sum_{i\ge 0}\big(\gamma(x-2-5i)-\gamma(x-3-5i)\big).
```

As $x\to-\infty$ this is a sum of Gaussian tails. Since the classes have equal mass, it also equals minus the same sum over $`i<0`$, and so it decays as $x\to\infty$ too. The average of $\kappa(x-2),\ldots,\kappa(x+2)$ telescopes twice, to $\gamma(x)$. So $`\mathsf{U}*\kappa=\gamma`$, and $\kappa$ sums to 1.

*One coordinate at a time.* In $`\gamma^N*\mathsf{D}(\Sigma',\mathbf{c})`$, replace $\gamma$ by $`\mathsf{D}_v`$ in each coordinate in turn. The $j$-th step costs at most $`L_{\gamma}=\Vert\gamma\Vert_1^N`$ times the norm of $\mathsf{D}(\Sigma',\mathbf{c})$ convolved with $\sigma$ in coordinate $j$. On each line in that direction, $\mathsf{D}(\Sigma',\mathbf{c})$ is the line's mass times a one-dimensional $\mathsf{D}(w',c')$ with $w'\ge w$. So it suffices to bound $`\Vert\sigma*\mathsf{D}(w',c')\Vert_1`$.

*The ripple is faint.* Let $\theta=2\pi/5$, and let $\phi_v(k)=\mathbb{E}e^{\iota k\theta x}$ under $`\mathsf{D}_v`$, where $\iota^2=-1$. For $|k|\le 2$ and $v\ge 14$, Poisson summation gives

```math
0\le\phi_v(k)\le\sum_ne^{-v\theta^2(k-5n)^2/2}\le 1.001e^{-vk^2\theta^2/2}.
```

The class of $x$ has mass $`\frac{1}{5}\sum_{|k|\le 2}\phi_v(k)e^{\iota k\theta x}`$, and $V\theta^2/2>947$. So $`\psi(x)=\sum_{0<|k|\le 2}\phi_v(k)e^{\iota k\theta x}`$, up to an error of $e^{-947}$.

*The remainder smooths it away.* By completing the square, $`(e^{\iota k\theta x}\mathsf{D}_V)*\mathsf{D}(w',c')`$ at $z$ is a positive weight times $\sum_xe^{\iota k\theta x}e^{-(x-c_z)^2/2m'}$, for some center $c_z$ and

```math
m'=\frac{Vw'}{V+w'}\ge m_0=\frac{Vw}{V+w}.
```

By Poisson summation, the absolute value of this sum is at most $1.002e^{-m_0k^2\theta^2/2}$ times its value for $k=0$, and for $k=0$ the convolution is a probability distribution. Adding over $k$ gives $`\Vert\sigma*\mathsf{D}(w',c')\Vert_1\le 2.02e^{-(v+m_0)\theta^2/2}`$.

Lemma 11(c) then takes $`\mathsf{D}_v^N*\mathsf{D}(\Sigma',\mathbf{c})`$ to $\mathsf{D}(\Sigma'+vI,\mathbf{c})$, so that

```math
\epsilon=1.01NL_{\gamma}e^{-(v+m_0)\theta^2/2}+2^{-345}.
```

[Sums with 120 digits](../../code/delivery/lwe-diversified-addresses/kernel.py) give $`L<3.292`$ and $`L_{\gamma}<1.044`$ in the first case, and put both below $1+10^{-9}$ in the second. ∎

The kernel and the flipped answer take us from ML-DSA-87's instance to one whose secret follows any wide enough Gaussian, even a Gaussian that the attacker chooses after seeing the matrix.

**Lemma 17 (one sample).** Let $n=7$ in the first case of Lemma 16 and $n=8$ in the second, so that $N=256(7+n)$. For $Y\in R_q^{7\times n}$ and $x=(\rho,\varepsilon)\in R^7\times R^n$, write $[x]=\rho Y+\varepsilon$. A test, which may be quantum, sees a uniform $Y$ and outputs a classical $(\Sigma',\mathbf{c})$ that meets the condition of Lemma 16. It then gets either $[x]$, with $x$ from $\mathsf{D}(\Sigma'+vI,\mathbf{c})$, or a uniform vector. Its advantage in telling which is at most $`L\,\mathrm{Adv}^M+\epsilon'`$, where $\epsilon'=2^{-138.55}$ for $n=7$ and $2^{-190}$ for $n=8$.

*Proof.* The reduction keeps $n$ columns of its challenge $(Y,y)$. It draws $t$ with mass $|\kappa^N(t)|/L$ and, once the test has chosen, $t'$ from $\mathsf{D}(\Sigma',\mathbf{c})$. It hands the test $y+[t+t']$, and outputs the test's bit, flipped if $`\kappa^N(t)<0`$.

Let $P(t)$ be the probability that the test says 1 when $y$ is real. Let $P_0$ be that probability when $y$ is uniform, which does not depend on $t$. Since $\kappa^N$ sums to 1, the reduction's signed advantage is

```math
\frac{1}{L}\sum_t\kappa^N(t)\big(P(t)-P_0\big)=\frac{1}{L}\Big(\sum_t\kappa^N(t)P(t)-P_0\Big).
```

Condition on the test's run before it gets its vector, which is independent of $t$ and of the challenge's secret. Let $a(x)\in[0,1]$ be the probability that it then says 1 on $[x]$. The sum $\sum_t\kappa^N(t)P(t)$ is the mean, over such runs, of

```math
\sum_xa(x)\,\big(\mathsf{U}^N*\kappa^N*\mathsf{D}(\Sigma',\mathbf{c})\big)(x).
```

The difference in Lemma 16 sums to 0, so putting $\mathsf{D}(\Sigma'+vI,\mathbf{c})$ in place of the convolution moves this by at most $\epsilon$.

The reduction samples $t'$ by Lemma 11(b). It works with enough precision, and cuts the tails far enough out, that its sampling errors stay below $2^{-300}$. These fit in the room between $\epsilon$ and $\epsilon'$. ∎

### From one sample to any number

*Proof of Theorem 3.* Draw one uniform $A_0\in R_q^{7\times 7}$, and put $b_0=A_0s+e_0$ for each key. The calls return $7D$ rows in all. A real row is $(a,as+y)$, where $a$ is uniform and the error is $y=\mathsf{H}x+e'$ over the integers, with $x=(\rho,\varepsilon)$ from $`\mathsf{D}_{v_1}^{3584}`$.

*Step 1: tie each row to its error.* Set $a=\rho A_0+\varepsilon$, with the same $x$ as in $y$. Given $y$, the mass of $x$ is proportional to $\exp(-\Vert x\Vert^2/2v_1-\Vert y-\mathsf{H}x\Vert^2/2v_2)$. This is $\mathsf{D}(\Sigma_0,\Sigma_0\mathsf{H}^{\top}y/v_2)$, as in Lemma 7 of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623).

For this step only, let the games before and after it output 0 when a bad key is named. Each loses a probability in $[0,n_W\beta]$, so we pay $n_W\beta$ once. Now change the rows one at a time, by Lemma 13 and by Lemma 17 with $n=7$ and $Y=A_0$. The test holds all the keys and makes the other rows itself. For the row in question it draws $y$ from a fresh $(x',e')$, discards $x'$, asks for the distribution of $x$ given $y$, and uses the vector that it gets as $a$. If a bad key has been named by then, it asks for $\mathsf{D}(131I+14I,0)$ and outputs 0. The game after this step is defined for all keys, and the next two steps start from it without the stop. The step costs $`7D(3.3\,\mathrm{Adv}^M+2^{-138.55})+n_W\beta`$.

*Step 2: remove the keys.* Now

```math
as+y=\rho A_0s+\varepsilon s+\rho e_0-\varepsilon s+e'=\rho b_0+e',
```

so a key enters only through its $b_0$. Make each $b_0$ uniform in turn, using seven columns of a challenge with $Y=A_0^{\top}$. This costs $n_W\mathrm{Adv}^M$.

*Step 3: make the rows uniform.* By Lemma 11(c), draw $e'$ as a sum $e''+e'''$ of terms from $`\mathsf{D}_{v_1}`$ and $`\mathsf{D}_{v_2-v_1}`$, at a cost of $2^{-344}$ per row. Apart from the independent noise $e'''$, a row is then $[x]$ for $Y=(A_0\mid b_0)$, with $x=(\rho,\varepsilon,e'')$ from $\mathsf{D}(156I+40I,0)$. This is where we need the eighth sample.

Make the rows uniform in the order of the calls. All the rows before the one being changed are already uniform, so $A_0$ and every $b_0$ are still unread. Whichever key is named for that row can therefore take the last column of $Y$ as its $b_0$, and the reduction need not guess it. By Lemma 17 with $n=8$, this costs $`7D(1.01\,\mathrm{Adv}^M+2^{-190})`$.

Adding up, $7(3.3+1.01)\le 30.2$ and $`7(2^{-138.55}+2^{-190}+2^{-344})<2^{-135.7}`$. Every reduction runs the adversary once, without rewinding, so the adversary may be quantum.

For Fact 4, draw $T_b$ and $j_b$, round, and take tilted blocks with the digits of $(A,T_b)$. Lemma 10 covers the uniform case. ∎

Beyond answering the calls, a reduction's main work is to factor one covariance matrix for Lemma 11(b). We estimate about $3584^3\approx 2^{36}$ operations on 400-bit numbers.

## G. Parameters, bounds and costs

### Where the parameters come from

D87 is fitted to Theorem 3. Setting aside a variance of $v=14$ keeps the kernel's loss $L$ near 3, and $w=131$ puts the error of Lemma 17 at $2^{-138.55}$. The threshold of 140 for good keys puts $\beta$ at $2^{-128.2}$. The variances $v_1$ and $v_2$ are then chosen to meet Lemma 13, and give the address error a standard deviation of about 1,745. Both sides have ML-DSA-87's block size, 863.

In the Gaussian sets, the deviation 23 is the least integer whose width exceeds the guide of Section C. Under that rule, rank 3 is the least at which the key side reaches ML-DSA-65's block size of 624, and it gives 937 by [the core-SVP estimate](../../code/delivery/lwe-diversified-addresses/sizes.py). The sender side has 624 in L34 and 860 in L35. Appendix J explains the bit widths, and reaches shorter ciphertexts at rank 2 with a wider error or a smaller modulus.

These estimates see a distribution only through its variance. The 937 lets the primal attack use up to $3\cdot 768$ scalar samples, and twice as many leave it unchanged.

### The margin against many samples

At $2^{64}$ wallets and addresses, Lemma 7 puts about $2^{75}$ scalar samples on one secret. That no algorithm can exploit so many is part of what we assume in $\mathrm{Adv}^G$. To see how far the known ones are from doing so, [we evaluate](../../code/delivery/lwe-diversified-addresses/many_samples.py) their published cost formulas on the key side, with no limit on the samples ([output](../../code/delivery/lwe-diversified-addresses/many_samples.out)). The table gives $\log_2$ of the number of operations.

| | L34 and L35 | L24 (Appendix J) |
|-|-|-|
| Primal attack, by core-SVP | 274 | 182 |
| Coded-BKW, as published | 386 | 274 |
| Coded-BKW, with real-valued step sizes and ideal quantizers | 364 | 263 |
| Arora–Ge, by linearization | 5,352 | 4,266 |
| Arora–Ge, a floor for Gröbner bases | 838 | 799 |

Coded-BKW is Theorem 1 of [Guo, Johansson and Stankovski](https://eprint.iacr.org/2016/310), and our script reproduces the costs in their Table 1. The third row favors the attacker, and it still needs $2^{349}$ samples for L34. Adding sieving lowers the exponent by about 4% at Regev's parameters ([Guo, Johansson, Mårtensson and Stankovski Wagner](https://eprint.iacr.org/2019/009)), which is well inside the gap to the first row.

Arora–Ge follows Section 5.6 of Albrecht, Player and Scott, with linear algebra in quadratic time. It assumes that errors lie in $[-t,t]$, and gets equations of degree $2t+1$. The floor charges only for solving at that degree, and for the chance that as many errors as there are unknowns lie in the range. So at these parameters the lattice attacks, which use few samples, remain the cheapest that we know.

### What the bounds come to

Here are the main statistical terms of $\Delta_k$ that depend on the set, rounded up, with every count at its maximum. The four privacy notions of Section C double them.

| | L34 | L35 | D87 |
|-|-|-|-|
| Failure at $Q=0$, fixed owners | $2^{-150}$ | $2^{-76}$ | $2^{-99}$ |
| Failure at $Q=0$, adaptive owners | $2^{-86}$ | $2^{-12}$ | $2^{-35}$ |
| Failure per query, fixed owners | $2^{-214}$ | $2^{-140}$ | $2^{-163}$ |
| Failure per query, adaptive owners | $2^{-150}$ | $2^{-76}$ | $2^{-99}$ |
| Ideal distributions, $\epsilon_s$ | $2^{-128}$ | $2^{-128}$ | $2^{-75}$ |
| Bad keys, $2n_W\beta$ | none | none | $2^{-63}$ |
| The last term of Theorem 3 | none | none | $2^{-71}$ |

In every set, the terms $Q_D2^{-256}$, $n_W^22^{-256}$ and $Dn_d2^{-256}$ are at most $2^{-128}$ each. Guessing a detection key, $\mathsf{sd}$ or a tag adds at most $2^{-191}$ per query. Guessing a seed adds $m2^{-247}$ per query or payment, where $m=1$ if labels are unique.

So L35 pays for its larger sender side in the failure term. At these counts, with adaptive owners, its privacy bound is vacuous from about $2^{75}$ queries. In Theorem 2 its failure term reaches 1 at $2^{102}$ queries against an attacker who holds one key, at $2^{70}$ against one who holds $2^{64}$ keys, and at $2^{68}$ against one who chooses the key. All these figures mark where a proof from the mean failure rate gives out, and none of them is an attack.

### Time and bandwidth

A scanning wallet runs Dec on every payment's ciphertext.

| | L34 | L35 | D87 |
|-|-|-|-|
| Bytes scanned per payment | 1,656 | 1,656 | 2,552 |
| A day's scan at 1 payment per second | 0.14 GB | 0.14 GB | 0.22 GB |
| A day's scan at 50,000 per second | 7.2 TB | 7.2 TB | 11 TB |
| Dec, with AVX2; with SSE | 49; 107 µs | 61; 128 µs | 0.41; 0.91 ms |
| Enc, with AVX2; with SSE | 25; 57 µs | 28; 67 µs | 0.11; 0.25 ms |

[The times](../../code/delivery/lwe-diversified-addresses/time.out) are those of the implementations below, on one ciphertext at a time. With AVX-512, Dec takes 46 µs, 57 µs and 0.35 ms. At 50,000 payments per second, one wallet's trials with AVX2 would keep 2.5 cores busy on L34, and 21 on D87. Each further detection key costs as many trials again. Since filler cannot be told from payments, only fees limit the junk that a wallet must try.

A wallet can hand the work to a server, which needs $\mathsf{dt}$ and can then link all of its addresses. Given only that key, the server runs a whole trial for each wallet, unless ciphertexts carry the check field of Appendix K.

A payer samples no Gaussians. A small device that displays one of its own addresses does need the sampler, with about 10 kB of tables in the Gaussian sets: 139 entries of 4 bytes and 400 of 24. None of these addresses fits in Zcash's 512-byte memo field.

### The implementations

L34 and L35 have [a Rust implementation](../../code/shared/cell-prototype/delivery) with cSHAKE256. A C version agrees with it when given the same hash functions, and a Python version written from the byte-level definitions reproduces its test vectors. The measured decryption noise of L34 has the predicted standard deviation, [$0.0266q$](../../code/shared/cell-prototype/delivery/tests.out).

D87 has [a C implementation](../../code/delivery/lwe-diversified-addresses/d87.h) of its defining text, and [a Python one](../../code/delivery/lwe-diversified-addresses/d87.py) that agrees with it on the test vectors. Its noise too is as predicted, at [$0.0289q$](../../code/delivery/lwe-diversified-addresses/d87.out). About a third of a trial goes to the sampler, and a fifth to expanding the matrix.

Leakage deserves care here, since Dec samples an address error at a $d$ that the attacker chooses, and none of our assumptions covers a leak from that step. [Taint tracking](../../bench/ct/README.md) follows the key and the ciphertext through three builds each of the Rust Dec and of D87. It finds no address that depends on them, and one branch, where the Rust code tests bits that the decoder has cleared. It also finds masked loads in the AVX-512 builds, and we assume that each reads its entire operand. That page also states the limits of our timing tests.

### Wrapped ML-KEM at its best

The 48 µs in the opening table is for [the library of note 000003](../../../000003-fast-mlkem-mldsa/README.md) with precomputed keys, and falls to 33 µs with AVX-512. It leaves out the eight encapsulations that [the wrapper's proof](../wallets/scan-stateless-wallet.md) has the wallet run afterward, as a check.

Each standard decapsulation also contains ML-KEM's own Fujisaki–Okamoto re-encryption. A trial that steps outside the standard's interface can decrypt under every key and re-encrypt only once. [A version with its own ciphertext format](trial-decapsulation.md) tries eight keys in 6.7 µs per ciphertext in batches of 16, and each further key adds 0.32 µs. On a lone ciphertext it takes 99 µs, or 60 in plain C, against L34's 49.

So wrapped ML-KEM at its best is faster than our sets, and what they offer is unlinkability. In the time of one trial on D87, such a wrapper could try about a thousand keys. Even then, a wallet that keeps no state would give any two addresses the same key about one time in a thousand.

## H. Quantum queries

The reductions in Lemmas 7, 8 and 14 and Theorem 3 never rewind, and they hold against quantum adversaries. Theorems 1 and 2 are classical because their proofs read the list of the adversary's oracle queries, and queries in superposition leave no such list.

For the Gaussian sets, Theorem QD of [the proofs for quantum queries](delivery-kem-quantum.md) takes the place of Theorem 1. In its Ideal game, an address accepts $c$ exactly when some seed encrypts to $c$ there. For $Q$ queries made in $Q'$ sequential rounds, its lattice terms are

```math
\mathrm{Adv}^G+\epsilon_C+2\sqrt{Q'\epsilon_C},\qquad\text{where }\epsilon_C=Dn_1\epsilon_c.
```

The key side loses no factor. The sender side goes under a square root, and is vacuous once $Q'\epsilon_C$ nears $\frac{1}{4}$. Both advantages are taken at longer running times than in Theorem 1, since these reductions take time of order $Q(Q+Q_D)$ and keep a database of at least $Q$ entries in quantum memory. So model an advantage as $Q^2$ divided by the quantum [core-SVP cost](../../conventions.md#lattices), with $Q'=Q\ge Q_D$. Then [we compute](../../code/delivery/lwe-diversified-addresses/bounds.out) that the key side reaches 1 near $2^{124}$ queries. The rooted term does so near $2^{54}$ for L34 and $2^{75}$ for L35, even with one address and one payment.

Take L34 with $2^{64}$ wallets, addresses and payments, $m\le 2^{10}$ and $Q'=Q$. The other terms of the bound between Real and Ideal [then start](../../code/delivery/delivery-kem-quantum/bounds.out) at $2^{-57}$. Those for guessing a secret reach 1 at $2^{95}$ queries, and the failure term does so at $2^{106}$ with fixed owners, or $2^{74}$ with adaptive ones. The same page bounds lost payments. For a single wallet whose detection key the attacker holds, that bound reaches 1 at $2^{68.1}$ queries. Against one who chooses the key, a proof sketch gives about $2^{44}$, where Theorem 2 gives $2^{93}$ classically.

For D87 we leave a question. Do the steps of Theorem QD that handle Dec and adaptively chosen diversifiers carry over? If they do, the same two bounds on lost payments would reach 1 near $2^{55}$ and $2^{36}$ queries.

## I. Related work and Lean

**Diversified addresses** come from Sapling and Orchard, in the Zcash protocol specification. In [Lelantus Spark](https://eprint.iacr.org/2021/1173), Jivanyan and Feickert give one secret many unlinkable addresses and recover the diversifier on receipt, as we do. [Liu and Tromer](https://eprint.iacr.org/2021/1256) have the other half of our scheme: they resample LWE public keys under one secret, for oblivious message retrieval, with Zcash's diversified addresses in mind. [Eaton, Lamontagne and Matsakis](https://eprint.iacr.org/2024/946) study chosen-ciphertext security when one Kyber key is expanded into many, each with its own secret. The post-quantum stealth addresses of [Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148) and of [Mikić, Srbakoski and Praška](https://eprint.iacr.org/2025/112) have a neighboring goal, unlinkable payments to one address.

**The transform and the notions.** Spread, and a failure term paid at every query, are as in the analysis of Fujisaki–Okamoto by [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604). [Duman et al.](https://eprint.iacr.org/2021/1351) treat many keys and challenges, and the second bound of their Theorem 3.1 also pays the failure rate for every key at every query. [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) study anonymity, robustness and collision freeness for post-quantum KEMs, and Theorem 2(d) is a form of robustness, for keys that the attacker may choose. [Xagawa](https://eprint.iacr.org/2021/1323) gets anonymity by way of pseudorandom ciphertexts, as Theorem 1 does, and our filler hiding is close to that notion. Theorem 2(e) is the property called sparseness there.

**Stretching samples.** Theorem 3 follows the pattern of [Döttling](https://eprint.iacr.org/2015/013), who turns a few LPN samples into any number by using a leaky form of LPN in place of a leftover hash lemma. The statistical route needs about $n\log q$ samples in dimension $n$, or a much wider error. It is taken by [Genise, Micciancio, Peikert and Walter](https://eprint.iacr.org/2020/337), and in Theorem 13 of [Han, Yi, Liu and Gu](https://eprint.iacr.org/2025/1613).

Our leaky problem is a form of the Hint-MLWE of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623). [Espitau, Niot and Prest](https://eprint.iacr.org/2024/959) extend it to matrices, and [Hwang et al.](https://eprint.iacr.org/2026/1585) to adaptively chosen hints. All three reductions start from Gaussian secrets. Lemma 9 of [note 000001](../../../000001-threshold-ml-dsa/proofs/ladder-lemmas.md#changing-the-distribution-of-the-secret) proves in Lean a reduction from Hint-MLWE with Gaussian secrets and ML-DSA's challenges to ML-DSA-65's instance. [Boudgoust, Jeudy, Tairi and Wen](https://eprint.iacr.org/2025/1472) handle hints on general bounded distributions, for the search problem.

**The signed kernel.** Theorem 2 of [Hoffmann, Méaux, Rossi and Standaert](https://eprint.iacr.org/2025/2225) changes the error distribution of LWE by deconvolution, with a kernel that is a probability distribution. The Fourier transform of $\mathsf{U}$ vanishes at $2\pi/5$, where a Gaussian's does not, and Lemmas 16 and 17 get past this with the ripple, the negative weights and the flipped answer. [Note 000001](../../../000001-threshold-ml-dsa/ideas/ground/assumptions.md#decomposing-a-wide-gaussian) meets the same obstruction, as unequal weights of the residue classes. It proves in Lean that a log-concave distribution is a standard secret plus noise up to the ratio of those weights, and pays for the ratio as a factor or by Rényi divergence. It marks the instance of ML-DSA-87, where Theorem 3 ends, as rung 2\*. Sampling from signed weights, at the cost of their $\ell_1$ norm, is also the quasi-probability method by which [Temme, Bravyi and Gambetta](https://arxiv.org/abs/1612.02058) cancel errors in quantum circuits.

**Other tools.** Lemma 7 applies the map in Lemma 4.24 of [Langlois and Stehlé](https://eprint.iacr.org/2012/090), stated there for discrete Gaussians, to disjoint samples. They adapt it from Lemma 2 of [Applebaum, Cash, Peikert and Sahai](https://doi.org/10.1007/978-3-642-03356-8_35). [Lyubashevsky, Peikert and Regev](https://eprint.iacr.org/2013/293) round the errors and pass to normal form for Ring-LWE in their Lemmas 2.23 and 2.24, and Han, Yi, Liu and Gu treat many instances of LWE in their Theorems 12 and 13. Dithered rounding is the basis of the Learning With Quantization problem of [Lyu, Liu and Ling](https://eprint.iacr.org/2024/714), and of a KEM by [Lyu, Ma and Lai](https://eprint.iacr.org/2026/2136). Our failure bounds follow the analyses of NewHope by [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) and by [Plantard, Sipasseuth, Susilo and Zucca](https://eprint.iacr.org/2019/1451).

**Lean and programs.** Lemma 1 is [proved in Lean](../../lean/delivery/lwe-diversified-addresses), for the encoder and decoder of Section A. The other proofs on this page are on paper, and the failure bounds of Lemmas 9 and 15 are evaluated in floating point. The programs behind our figures are in [the code folder](../../code/delivery/lwe-diversified-addresses).

## Appendix J. More parameter sets

### Ciphertexts of about a kilobyte

Nine tenths of an L34 ciphertext is $u$, which has one ring element for each entry of $s$. So the way to a shorter ciphertext is a secret of rank 2.

The Gaussian construction of Section B makes sense for any rank $k_s$ of $s$, any standard deviation $\sigma$ in $\chi$, and any bit widths $B_b,B_u,B_v$ for $b,u,v$. In dimension $n=256k_s$, the guide of Section C asks for a width $\sigma\sqrt{2\pi}$ above $2\sqrt{n}$. At rank 2 the least integer that meets it is $\sigma=19$. With $q=65537$ that gives the key side a block size of 552, while we aim to be about level with the 624 of ML-DSA-65. We can make up the difference by widening the error (L24 and L25) or by shrinking the modulus (L24a).

| | L34 | L35 | L24 | L25 | L24a |
|-|-|-|-|-|-|
| $q$ | 65537 | 65537 | 65537 | 65537 | 32257 |
| Key: $k_s$, $\sigma$ | 3, 23 | 3, 23 | 2, 29 | 2, 29 | 2, 19 |
| Width over $2\sqrt{n}$ | 1.04 | 1.04 | 1.61 | 1.61 | 1.05 |
| Sender: $k'$, $\eta$ | 4, 2 | 5, 3 | 4, 2 | 5, 1 | 4, 1 |
| $B_b$, $B_u$, $B_v$ | 11, 14, 4 | 11, 14, 4 | 10, 14, 4 | 10, 14, 3 | 11, 13, 4 |
| Ciphertext, bytes | 1,488 | 1,488 | 1,040 | 1,008 | 976 |
| Address, bytes | 1,507 | 1,859 | 1,379 | 1,699 | 1,507 |
| [Failure bound](../../code/delivery/lwe-diversified-addresses/failure_gaussian.out) $\delta$ | $2^{-278.6}$ | $2^{-204.3}$ | $2^{-205.8}$ | $2^{-217.5}$ | $2^{-194.3}$ |
| [Core-SVP block size](../../code/delivery/lwe-diversified-addresses/sizes.py), key side | 937 | 937 | 623 | 623 | 628 |
| Core-SVP block size, sender side | 624 | 860 | 632 | 792 | 629 |

Except in L35, the sender's rank $k'$ is the least that reaches the same target at the set's $\eta$. [With the dual and hybrid attacks](../../code/shared/lattice_prices.out), the sender side costs 5 bits less than ML-DSA-65 in L34 and L24, and 8 less in L24a. The bit widths give the shortest ciphertext, and then the shortest address, that [keep $\delta$ below](../../code/delivery/lwe-diversified-addresses/search.out) $2^{-256}$ for L34 and $2^{-192}$ for the others.

L24 invites a comparison with the wrapper around ML-KEM-768, whose block size is 625. That has a 1,136-byte ciphertext and a 1,283-byte address. So L24 saves 96 bytes on every payment and adds 96 to an address. In return for the many-sample assumption, it offers any number of unlinkable addresses in place of eight. The proofs carry over to it with small changes.

**Theorem D (three Gaussian sets).** Against classical queries, Theorems 1 and 2 hold for L24 as well as for L34 and L35. Its constants are those of L34, with these exceptions.

- $\mathrm{Adv}^G$ is taken at rank 2 and standard deviation 29, so that $\alpha q=4.54$, and $\mathrm{Adv}^B$ is taken with $Y\in R_q^{4\times 3}$.
- The failure bound is $\delta=2^{-205.8}$.
- In Theorem 2(d) the term $2^{-1800}$ becomes $2^{-1116}$, and the bound in Theorem 2(e) is $2^{375-8320}$.

*Proof.* We go through the five facts for L24.

*Spread.* In the proof of Lemma 6, $fA$ now has two entries in place of three. The union bound for one set of zero slots is at most $(9^4\cdot 17^2\cdot 2^{-32})^{161}$, and there are at most $2^{256}$ sets. So $u$ determines $r$ except with probability $2^{-1500}$ over $A$. This is weaker than the $2^{-2200}$ of Fact 1. But the theorems use that figure only in union bounds over the $2^{384}$ names or the $`D^{*}`$ tables, and these come to at most $2^{-1116}$, which is still tiny. The distribution of $r$ is that of L34, so $`p_{*}`$ and $`p_{\mathrm{col}}`$ are unchanged.

*Ideal distributions.* For $\sigma=29$ the sampler takes $`(n_0,J,T_0)=(174,\,11,\,504)`$, with $p_e=2^{-24.5}$. For up to 1,024 values, [we compute](../../code/delivery/lwe-diversified-addresses/sampler.out) that the terms of Lemma 4 are below $2^{-202}$, $2^{-194}$ and $2^{-212}$. Their sum is again below $2^{-193}$.

*Failure.* Lemma 2(d) holds with $`v_{\chi}=29^2+\frac{1}{12}`$, since $`e^{-2\pi^2\cdot 841}`$ is smaller than the term that it replaces. Lemma 9 then applies with two entries in $e_1+\varepsilon_u$ and with $`v_x=v_{\chi}+(q/2^{10})^2/12+\frac{1}{4}`$ for the entries of $r$. The dither has as many coefficients as in L34, and $u$ has the same 14 bits, so the factor 1.02 and the bound on $|x_0|$ stand. The same program gives $\delta$.

*Keys and sender.* Lemma 7 takes pairs of samples in place of triples. With fewer entries in a row, its tries fail less often, and the reduction of Lemma 8 gives up less often. So both bounds stand. ∎

L24 pays in the failure term of $\Delta_k$ and on the key side. At the extreme counts of Section C, with adaptive owners, the failure term is $2^{-13}$ before any queries, against $2^{-86}$ for L34, and it reaches 1 near $2^{78}$ queries. With fixed owners it starts at $2^{-77}$. In the model of Section D, the key's Module-LWE term reaches 1 at times near $2^{181}$, against $2^{273}$ for L34, and the sender's exceeds 1 at these counts, as it does for L34. A trial takes [8% less time](../../code/delivery/lwe-diversified-addresses/time.out) than on L34 in [a C prototype](../../code/shared/cell-prototype/delivery/c/kem.c), which simplifies the hashing and the handling of invalid inputs.

L25 and L24a are sized in the table, but the theorems do not cover them. With $\eta=1$ the likeliest $r$ has probability $2^{-1280}$ or $2^{-1024}$, against $2^{-1448}$ in L24, so the constants of Fact 1 do not carry over. L24a also gives up the modulus $2^{16}+1$, and with it the exact expansion of $A$ from 16-bit words. It would need 32-bit words, and versions of Lemmas 7 and 8 that reproduce their slight bias by discarding samples.

### Other roundings of D87

Theorem 3 concerns samples before they are rounded, so D87 can change its bit widths and keep its assumption. We [evaluated the bound of Lemma 15](../../code/delivery/lwe-diversified-addresses/failure_eight_sample.out) for two variants.

| | $B_b$, $B_u$, $B_v$ | Ciphertext, bytes | Address, bytes | $\delta$ |
|-|-|-|-|-|
| D87 | 11, 10, 4 | 2,384 | 2,563 | $2^{-227}$ |
| D87s, with a shorter address | 10, 10, 5 | 2,416 | 2,339 | $2^{-181}$ |
| D87q, with fewer failures | 11, 11, 4 | 2,608 | 2,563 | $2^{-336}$ |

At the extreme counts, with adaptive owners and before any queries, one more bit in each coefficient of $u$ takes the failure term of $\Delta_k$ from $2^{-35}$ to $2^{-144}$. That leaves the $2^{-63}$ for bad keys as the largest statistical term. With the shorter address, the bound is vacuous under the same conditions.

## Appendix K. A check field for servers

A server that holds a million wallets' detection keys runs a million trials on every ciphertext. Nearly all the time in a trial goes to rebuilding an address and re-encrypting, usually to learn that the payment was for somebody else. Decoding alone cannot tell, since even the wrong key yields some seed and some diversifier.

So we add a hash by which the right key can recognize its own result. The variant **L34t** uses one more random oracle $G_t$, with outputs of $\ell=192$ bits. Enc appends the *check field*

```math
\mathsf{tg}=G_t(\mu,\mathsf{ad},d,\mathsf{sg}),
```

and Dec recomputes it with the rest of the ciphertext. The ciphertext grows from 1,488 to 1,512 bytes, and filler is still uniform bytes. This makes a new parameter set, which the whole network would have to use.

The server can now try a whole list of keys with a single re-encryption. It first merges equal keys, which then share one answer, and pads the list back to its length with entries that never pass. Its algorithm Dec$`^{*}`$ then has two stages.

1. For every key, decode $\mu$, unmask $d$ and derive $\mathsf{sg}$. The key *passes* if these give the ciphertext's $\mathsf{tg}$.
2. Select the first key that passed, or a dummy key if none did, by masks. Run Addr and Enc for that key, and accept for it if it passed and $(u,v)$ is reproduced. Every other key rejects.

The new risk is that two keys pass on one ciphertext, so that the first hides a payment to the second. A malicious sender can make many keys decode the same $\mu$ and $d$, by choosing a $u$ that lifts to nearly zero. But their tags $\mathsf{sg}$ will still differ, and the lemma below shows that a double pass takes a collision or a lucky guess.

To state it, we let $\mathcal{A}$ call Dec$`^{*}`$ in Real, on lists that may mix the game's wallets with keys of its own. It sees the answers, but not which keys passed. Each key on a list counts as one call in $Q_D$.

**Lemma T (check field).** Take L34t, and an adversary that makes classical queries, with $Q_1\le 2^{127}$. Put $\bar{Q}=Q_1+n_C$.

(a) With Dec, Theorems 1 and 2 hold as for L34.

(b) Dec$`^{*}`$ gives every key the same answer as Dec, unless two keys pass on one ciphertext. Even if $\mathcal{A}$ holds all the keys, that has probability at most

```math
\tau_{\mathrm{all}}=2Q_D2^{-\ell}+\bar{Q}^22^{-\ell}+(\bar{Q}+D)^22^{-256}.
```

Suppose instead that the game's detection keys are hidden, and that $Q_1$ includes the queries needed to try $\mathcal{A}$'s own keys. Then a hidden key passes together with another key with probability at most

```math
\tau_{\mathrm{hid}}=2Q_D2^{-\ell}+\bar{Q}D\,2^{7-\ell}+(\bar{Q}+D)\,n_W2^{-255}.
```

*Proof.* (a) Validity gains one more test, which anybody can make from $\mu$, $\mathsf{ad}$ and the name. We count $G_t$ among the oracles in the event $\mathsf{Hit}$. Like its mask, a challenge's check field is then private and uniform from Game 8 on.

(b) If Dec accepts under a key, that key passes. If only one key passes, stage 2 finishes its trial. It remains to bound the probability of a double pass.

Call a tag *known* once $\mathcal{A}$ has obtained it from $F$ or from Issue, and an oracle input *read* once $\mathcal{A}$ or Chal has queried it. We count $M$ as read at $(\mu,\mathsf{ad})$ just before $G_t$ is read at any input that starts that way. Each of these two oracles is then read at fewer than $2^{128}$ inputs. So except with probability $`2\cdot 2^{128}/128!<2^{-587}`$, neither takes any one value at more than 128 read inputs.

Now change the game so that a key passes, or accepts, only with a known tag and at a read input of $G_t$. The other tags and values of $G_t$ are then independent of the run. In one trial, an unknown tag completes a read input with the right value with probability at most $128\cdot 2^{-256}$, and an unread input has the right value with probability $2^{-\ell}$. So the change costs at most $2Q_D2^{-\ell}$, with room to spare for the $2^{-587}$.

In the new game, two keys that pass at the same input of $G_t$ have equal known tags. Two that pass at different inputs give a collision among the read values of $G_t$. These two birthday bounds complete $`\tau_{\mathrm{all}}`$.

For $`\tau_{\mathrm{hid}}`$, we exclude three events: $\mathcal{A}$ queries a hidden $\mathsf{dt}$, it queries $G_t$ at a name that is issued only later, or an issued tag equals another key's known tag for the same $d$. Together they have probability at most $(\bar{Q}+D)n_W2^{-255}$. A hidden key now passes only at an issued name, and the other key at a different input.

Few pairs of inputs can do this, since the two must share a label and the value $x=d\oplus M(\mu,\mathsf{ad})$. The other key's input, one of at most $\bar{Q}$, fixes both. Each of the $D$ issued names then leaves at most 128 read seeds that give this $x$. So there are at most $128\bar{Q}D$ pairs, and in each pair the later value of $G_t$ is fresh. ∎

A double pass between two of its own keys tells $\mathcal{A}$ nothing, since it can simulate that itself. So using Dec$`^{*}`$ adds $`\tau_{\mathrm{hid}}`$ to $\Delta_k$. Take the privacy bound without its Module-LWE terms, at the extreme counts. Before any queries it rises from the $2^{-85}$ of Section D to about $2^{-56}$, and each query adds about $2^{-120}$. Against an attacker who holds the keys, the probability of a missed payment grows by $`\tau_{\mathrm{all}}`$. That reaches 1 at $2^{96}$ queries, the birthday bound for the field. A 128-bit field would lower it to $2^{64}$.

**Whether a key passed must stay secret,** and reach no log, clock or client. Stage 1 does not re-encrypt, so a ciphertext with an altered $v$ passes for as long as it decodes to the same seed, which is the kind of leak that Section B rules out. An attacker who saw the passes could also link addresses in our scheme. It would encrypt to one address, but compute $x$ and $\mathsf{tg}$ from the name of a second. The first address's key would then pass if it also owned the second, and otherwise almost never.

[Our implementation](../../code/delivery/lwe-diversified-addresses/check_field.c) of Dec$`^{*}`$ merges and selects keys by masks, and [gives the answers of Dec](../../code/delivery/lwe-diversified-addresses/check_field.out) on valid, altered and crafted ciphertexts. With AVX-512 and 256 keys, [it takes](../../code/delivery/lwe-diversified-addresses/time.out) 0.56 µs per key for stage 1 and about 50 µs for stage 2, against 46 µs per key for a whole trial. With 65,536 keys, which no longer fit in cache, both stages take 0.73 µs per key. So a single wallet gains nothing, while a large server saves a factor of more than 60. With AVX2 the time per key is 1.39 µs, against the 49 µs trial of Section G, which is a factor of 35.

From these times, [we estimate](../../code/delivery/lwe-diversified-addresses/bounds.out) that 73 cores, or 139 with AVX2, would serve a million wallets at 100 payments per second, with 3.1 GB of expanded keys. The times leave out the merge of equal keys, which is done once for each list. Our code compares every pair, which makes $5\cdot 10^{11}$ pairs for a million keys. For comparison, [a server for wrapped ML-KEM](../sets/cell-light-clients.md) tries eight keys for each wallet, and its first stage takes about 3.1 µs per wallet.

## Appendix L. The terms that the cell design uses

The cell design treats its KEM as a replaceable part. [Its specification](../systems/cell-specification.md) lists the properties that it needs, and [its delivery proofs](cell-labeled-kem.md) are written in terms of their error probabilities. Here are those terms for L34, L35, L24 and D87, with one parameter set in use, classical queries and the counts of Section C.

| Property | In words | Error | From |
|-|-|-|-|
| DK1 | A payment to an honest address is found | $e_f=\Delta_k-\epsilon_k$ | Theorem 2(a) |
| DK2 and DK2′ | Real looks like Ideal, where addresses and ciphertexts are uniform | $`e_{\mathrm{DK}}=\Delta_k+\Delta_c`$ | Theorem 1 |
| DK3 | Under one label, a ciphertext belongs to one address | $`Q^2(2^{-257}+p_{*})`$ and a tiny term | Theorem 2(d) |
| Filler | A wallet rejects filler | $2^{375-\vert c\vert}$ per trial | Theorem 2(e) |

In $e_f$, take $Q_1=Q+1$ if the adversary only outputs the lost payment and never submits it to Dec. [The cell design's privacy theorem](../zero-knowledge/cell-privacy-theorem.md) is evaluated at smaller counts than ours, with $`D^{*}=2^{70}`$. There each query adds at most $2^{-207}$ to the failure term of $2\Delta_k$ for L34, and $2^{-133}$ for L35.

The delivery proofs take wrapped ML-KEM as their example, and four things differ here.

- **No two addresses share an encryption key.** Those proofs let an observer see an address's *class*, the set of addresses with the same key. Here each address is alone in its class, and Ideal holds no keys at all.
- **Seeds have 247 bits.** The terms that count $m$ payments per label therefore carry $2^{-247}$ in place of $2^{-256}$. The note key still has 256 bits, so Lemma S and Theorem KE there, on the secrecy of a note's contents, need no other change.
- **Holding the detection key helps an attacker find failures.** In wrapped ML-KEM a diversifier only selects one of eight fixed keys, so Theorem C(b) there keeps the bound $e_f$ against such an attacker. Here every $d$ gives a new matrix and a new error to try, and parts (b) and (c) of Theorem 2 take its place.
- **Binding rests on random oracles.** Theorem C(a) there derives DK3 from collision resistance alone, while Theorem 2(d) takes $G$ and $X$ to be random. As those proofs state it, DK3 concerns a ciphertext beside a note commitment, which fixes $(\mu,\mathsf{ad},d)$ by collision resistance. Two different triples $(d,\mathsf{sg},b)$ then need a collision in $H$, or an event of probability about $2^{-261}$ over $X$ and $G$ (see the remarks after Lemma 18). That form holds against quantum queries too, for all four sets, with the hash collisions priced for such queries.

The cell design, [the sealed-cell design](../systems/sealed-cell-design.md) and [the proofs for quantum queries](delivery-kem-quantum.md) also need to know that certain collisions in $u$ do not exist at all, however many queries an attacker makes. The sender's secret has enough entropy for union bounds to give this.

**Lemma 18 (no collisions in $u$).** Take L34, L35, L24 or D87.

(a) Except with probability $2^{-1116}$ over $X$, the value $u$ determines $r$ at every name and for every $T$. An unread value of $G$ then gives any fixed $u$ with probability at most $`p_{*}`$.

Fix such an $X$, at most $2^{64}$ wallets, and all the other oracles except $G$. The remaining probabilities are over $G$.

(b) Except with probability $2^{-782}$, no two points that share a label give the same $u$, among the points of all the addresses $(\mathsf{nm},b)$ that the wallets could issue.

(c) Except with probability $2^{-709}$, for every wallet and every $(\mu,\mathsf{ad},d)$, no two values of $\mathsf{sg}$ give the same $u$. Here $b$ is what the wallet would compute from each tag.

(d) For any one $(\mu,\mathsf{ad},d)$, two of the points that start with it give the same $u$ with probability at most $2^{-424}$.

*Proof.* (a) The proofs of Lemma 6, Theorem D and Lemma 14 bound the probability of failure at one name by $2^{-3455}$ for L34, $2^{-2208}$ for L35, $2^{-1500}$ for L24 and $2^{5681-11956}$ for D87. There are $2^{384}$ names.

(b) Distinct points have independent randomness. As in Game 2, they give the same $u$ with probability at most $`p_{\mathrm{col}}\le 2^{-1915}`$, even at different names. Each of the $2^{256}$ labels has at most $2^{64+128+247}$ points, so there are fewer than $2^{1133}$ pairs in all.

(c) This is the union bound of Game 2, over $2^{1206}$ pairs.

(d) There are $2^{512}$ choices of $\mathsf{sg}$ and $H(b)$, and $`2^{1024}p_{*}\le 2^{-424}`$. ∎

By (b), outside its exception and that of (a), two addresses with different names never accept the same ciphertext under one label. The count is the same in Ideal, where we draw the pairs $`(\mathsf{sg}_i,b_i)`$ in advance and let $d$ vary. DK2′ asks that at most one address accept, and for that it is enough that the issued names differ. In Ideal they do, except with probability $Dn_d2^{-256}$.

The wallets in the lemma are fixed before $G$, but keys chosen later cost little more. Counting all $2^{256}$ detection keys gives $2^{1517}$ pairs in (b) and $2^{1398}$ in (c), so these parts hold for all keys at once, except with probability $2^{-398}$ and $2^{-517}$. In (d), using $`p_{\mathrm{col}}`$ for the fewer than $2^{1023}$ pairs gives $2^{-892}$. There are $2^{631}$ values of $(\mu,\mathsf{ad},d)$, so no two points that start with the same one give the same $u$, except with probability $2^{-261}$ ([output](../../code/delivery/lwe-diversified-addresses/bounds.out)).

## Appendix M. Other routes

The estimates in this appendix are from [the script of bounds](../../code/delivery/lwe-diversified-addresses/bounds.out), unless another program is linked.

### Could the ciphertext be much shorter?

At the targets of Appendix J for width, block size and failure rate, [a search](../../code/delivery/lwe-diversified-addresses/search.py) finds nothing below the 976 bytes of L24a. It covers every prime $q\equiv 1\pmod{512}$ below $2^{17}$, a sample of larger ones, $\eta\le 4$, $B_u\ge 6$ and $B_v\le 8$. Even with $b$ unrounded and the last sum of Lemma 9 left out, the best shorter set has a failure bound of only $2^{-168}$ ([output](../../code/delivery/lwe-diversified-addresses/search.out)). That figure is for rank 2. At rank 3 the bound is vacuous, even for a sender of rank 2. The search keeps our ring, the code of Section A with its 247-bit seed, and the 16-byte mask, so a stronger code with a shorter seed lies outside it. What the search shows is that Lemma 9 certifies no shorter set among those tried, not that such a set fails more often.

Decryption multiplies the rounding error of $u$ by $s$, so a wider secret needs a more precise $u$. Across the Gaussian sets, a coefficient of $u$ takes about $9+\log_2\sigma$ bits. In dimension 512, with $\sigma=19$, that is 13 bits, or 832 bytes in all.

A smaller dimension does not help. In dimension 384, at the ratios $q/\sigma$ of the rank-2 sets in Appendix J, [the core-SVP estimate](../../code/delivery/lwe-diversified-addresses/sizes.out) gives block sizes of 583 and 619 at $\sigma=2^9$, still short of 624. A wider $\sigma$ takes more than 18 bits a coefficient, so $u$ has more than 864 bytes.

### Could the sender run standard ML-KEM?

It would be pleasant if each address were an ordinary ML-KEM-1024 public key, made with a wider secret and error. But its modulus of 3329 leaves no room. With standard deviation $\sigma$ in the key, the decryption noise has deviation at least $\sigma\sqrt{2048}\approx 45\sigma$, against a margin of 832 and with no code to help. At $\sigma=2.3$, with the rounding of the ciphertext counted, the deviation is about 118, and a normal approximation already puts the failure rate near $2^{-31}$. The width $2\sqrt{n}$ would need $\sigma=25.5$. Dec would also have to expand the matrix by rejection from a decoded name, which Section B rules out.

We could instead give each address an independent ML-KEM key, and have the sender attach an encrypted *locator* that tells the wallet which key to derive. But one secret must open the locators of many unlinkable addresses, which is the problem that we started with. A locator from Appendix J beside the 1,088 bytes of an ML-KEM-768 ciphertext would come to about 2 kB.

### Could the sender use Gaussians too?

The Gaussian sets rest on two forms of Module-LWE, with a wide Gaussian for the key and a narrow binomial for the sender. If $r$, $e_1$ and $e_2$ were rounded Gaussians, the maps of Lemma 7 would put the sender's side under the definition of Langlois and Stehlé as well. The reduction would use about $k'+4$ samples in place of four. We would assume the definition for those samples only, since a deviation near 1 is far below the 25.5 that the guide of Section C asks in dimension 1,024. The price is that Enc must run the sampler, even on a small device that only makes payments.

Giving the sender the key's width as well would raise the noise in proportion, and need a larger modulus and longer addresses. In return, at a width that meets the guide, we could assume many samples on this side too. Disjoint samples would give each address its own secret, as they do each wallet in Lemma 7. One hybrid would then treat the $t$-th challenge to every address at once, and the factor $2Dn_1$ in $\Delta_c$ would fall to $2n_1$.

### Why ML-DSA-87's instance?

An address error of the shape $\rho e_0-\varepsilon s+e'$ is large, and decryption multiplies it again by $r$. Take ML-KEM-1024, with all its secrets and errors of standard deviation 1, and let $\rho$ and $\varepsilon$ be no wider. The address error then has deviation about $\sqrt{2048}$, and the decryption noise is $\sqrt{1024}$ times that, or $0.44q$. Nothing could be decoded. ML-DSA's modulus is some 2,500 times larger. So even with the wide Gaussians that Theorem 3 needs, D87 has noise of deviation only $0.03q$.

The other two ML-DSA sets fit less well. The proof of Theorem 3 needs one sample more than the rank, since it treats $b_0$ as one more column of the matrix, and ML-DSA-44 has rank 4 and only four samples. ML-DSA-65 has the spare sample, but its secrets range over nine values in place of five, and the Gaussians must widen with them. Scaling our widths to match, we estimate noise of about $0.07q$, more than twice that of D87.

### Could a simpler argument stretch the samples?

Used directly, eight samples cover one address of seven rows. The familiar ways of getting more do not fit in a 23-bit modulus.

One is to make each new row *statistically* uniform, by a leftover hash lemma, as in the self-reduction of [Genise, Micciancio, Peikert and Walter](https://eprint.iacr.org/2020/337). That would draw seven uniform ring elements out of fifteen short ones, whose coefficients would need a width of about $q^{7/15}\approx 1{,}700$. Ours have width 35. At the larger width, the decryption noise has a deviation of about $0.4q$.

Another is to hide the part of the error that depends on the key, by flooding it with wider noise or by rounding it away as [Banerjee, Peikert and Rosen](https://eprint.iacr.org/2011/401) do. The usual statistical argument needs a margin proportional to the number of coefficients published for rounding, and to its square root for Gaussian flooding, divided in both cases by the distance that we want. For $2^{64}$ addresses of 1,792 coefficients each, that is about $2^{75}$ or $2^{37}$ before the division. [Bogdanov et al.](https://eprint.iacr.org/2015/769) avoid the division, but their margins grow with the count in the same two ways.

An argument by Rényi divergence for one address at a time would need a margin of only about $\sqrt{1792}\approx 42$. For a distinguishing problem, however, [Bai et al.](https://eprint.iacr.org/2015/483) need public sampleability, and it is not evident here, since the hidden $\rho$ and $\varepsilon$ fix the row.

D87 needs no such margin, because it leaves that part of the error in the address. Its factor of about $30D$ falls on the reduction's advantage instead.
