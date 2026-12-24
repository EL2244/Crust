# A lossy key wrap from ML-DSA-87's lattice problem

Can a reduction read the secrets behind every payment without extracting them from proofs? In [our ledger from the soundness of single proofs](../systems/one-proof-ledger.md), each prover masks its secrets with a 256-bit key, *wraps* that key by encrypting it under a public string, and proves that it did both.

The string in use comes from a hash, so nobody holds a decryption key. Indeed, a typical uniform string is *lossy*: a wrap made with true randomness carries almost no information about its key. Only in the security proof is the string replaced by a *planted* one, whose secret the reduction knows. Here we build such a wrap in 3,008 bytes. Under all but $2^{-60}$ of planted strings every valid wrap opens, and telling the two kinds of string apart means solving the Module-LWE problem of ML-DSA-87.

The wrap is Regev encryption with rounding. The prover picks a short vector $r$ and publishes the high bits of $A^\top r$ and $T^\top r$, with the key's bits, scaled by about $q/2$, added to the second. If $T=AS_1+S_2$ for short $S_1$ and $S_2$, subtracting $S_1^\top$ times the first part leaves the key and some noise. If $T$ is uniform, the 24,576 bits of $r$ are hashed down to 24,064, and they drown the key.

Hiding thus needs wide coefficients in $r$, and the wrap must open even for the worst $r$ that a malicious prover could choose. Noise of about $q/4$ brings a coefficient to the midpoint between a 0 and a 1, and such an $r$ can cause more than that. So we encode the key in a code of distance 61, and decode without first rounding to bits. Getting halfway to another codeword now takes as much *total* squared noise as reaching 61 midpoints, and a cap on the prover's randomness keeps the total below that.

## 1 Construction

Let $q=8{,}380{,}417$ and $R_q=\mathbb Z_q[Y]/(Y^{256}+1)$. The string consists of $A\in R_q^{8\times7}$, $T\in R_q^{8\times2}$ and an offset $a=(a_u,a_v)\in R_q^7\times R_q^2$, 60 kB in all. A random oracle $G$ derives it from a tag, the network and the parameter set. The sampler is *explainable*: a reduction can draw oracle answers that yield a given string. Each type of proof is identified by a hash that covers the string and the parameters below.

A prover recomputes the string from the tag and never takes it from a file or another party, since whoever supplied a planted one could read its secrets.

The codeword $C(w)$ of a key $w$ is its product with the generator polynomial of the binary BCH code $[511,259,\ge61]$, read as two ring elements. The wrap is $(u,v)$, with 12 bits per coefficient of $u$ and 5 per coefficient of $v$. The circuit's witness holds $w$ and vectors $r$, $e$, $e'$ of 8, 7 and 2 ring elements, whose coefficients are two's-complement integers of 12, 11 and 18 bits. It checks:

- **X1.** $A^\top r+a_u=2^{11}u+2^{10}+e$ in $R_q^7$.
- **X2.** $T^\top r+a_v+\frac{q-1}2C(w)=2^{18}v+2^{17}+e'$ in $R_q^2$.
- **X3, the cap.** $4\sum_r(\mu+1)^2+\sum_e(\mu+1)^2\le9\cdot2^{17}$. The sums run over coefficients, and $\mu$ is a coefficient's rough magnitude: the four bits below its sign, each XORed with the sign. This gives $`\|(r,e)\|^2\le9\cdot2^{29}`$, where the ranges alone allow $19.5\cdot2^{29}$.
- **X4.** Block $i$ of the ciphertext $\mathit{ct}$ is block $i$ of the secrets XORed with $h(w,\text{type},\text{first words of }u;i)$. Here $h$ is a hash, called under a tag of its own, which we assume to be a PRF.

An honest prover reduces the left sides of X1 and X2 fully into $[0,q)$, and drops 11 and 18 low bits. The constraints also admit 8,191 *aliases*, the values in $[q,2^{23})$. A wrap that uses them still opens, but hiding needs the full reduction.

X1 and X2 take 72 products in $R_q$ by public elements, which is 17 NTTs and 72 pointwise products. For comparison, [the ring equation of an ML-DSA-87 signature](../signing/stock-signer-row-lemmas.md#the-ring-equation) under an expanded key takes 16 NTTs and 64 pointwise products.

### Seeded randomness

A prover can derive $(w,r)$ by applying $h$ to a key $k_p$ and 32 fresh bytes. The other inputs are a label, the proof type, the prover's build, the statement, the values that the proof exposes, an untruncated hash of the witness and a counter, leaving out whatever depends on $(w,r)$. The prover takes the first counter that passes X3, and derives the rest of its randomness from all the same inputs.

A replay then repeats a wrap exactly or gets fresh randomness. That matters, because one $r$ with two keys reveals $w\oplus w'$, one wrap with two values of the secrets repeats the stream of X4, and one $(w,r)$ under two parameter sets loses statistical hiding.

The key $k_p$ is the wallet's key for proof randomness, $\mathsf{hp}$, or a delegated prover's own, and is never part of a witness or a delegated job. Hiding now needs $h$ to be a PRF under $k_p$ or under the fresh bytes. Whoever learns both can test guesses at the witness, and $\mathsf{hp}$ derives from the *view root*, a part of the full viewing key (Appendix A, §1, of [the recursive design's specification](../systems/recursive-design-specification.md)).

[The ledger](../systems/one-proof-ledger.md#2-the-ledger-ad) uses X1 to X3 with a stream of its own, which takes a nonce. For its proof $V$ it keeps one wrap across the versions of a payment, derives it from a salt in the payment's plan, and masks the part that changes under a fresh nonce (its Sections 2 and 4).

## 2 Why it hides and why it opens

A planted string has $T=AS_1+S_2$, where the coefficients of $S_1$ and $S_2$ are uniform in $`\{-2,\dots,2\}`$. Each column of $T$ is an instance of decisional Module-LWE with ML-DSA-87's dimensions $(8,7)$ and $\eta=2$ (FIPS 204; [Ducas et al.](https://eprint.iacr.org/2017/633), Section 4.1). So a distinguisher between planted and uniform strings, classical or quantum, has at most twice the corresponding Module-LWE advantage. Among [the assumptions of note 000001](../../../000001-threshold-ml-dsa/ideas/ground/assumptions.md) this is rung 2\*: a standard's own lattice instance, but that of ML-DSA-87, where rung 2 is ML-DSA-65's.

The three lemmas are unconditional, and [a short script](../../code/delivery/lossy-key-wrap/) computes their figures. Let $Q$ be the distribution of $(u,v)$ when the left sides of X1 and X2 are uniform. Rounding cuts $[0,q)$ into cells, of which the last is short, so $Q$ is not uniform. Simulated and dummy wraps must be drawn from $Q$.

**Lemma R (regularity).** For each $w$, with $r$ uniform in its range, the $\chi^2$ divergence of $(u,v)$ from $Q$ is at most $X=2^{-266.8}$ on average over a uniform string. Take $N$ wraps with independent uniform $(w,r)$, each redrawn until it passes X3. Jointly with their keys, they are on average within statistical distance $\sqrt{NX/2}+N2^{-184}$ of $Q^N$ with independent uniform keys.

For $N=2^{64}$ this is $2^{-101.9}$. For the string in use, apply Markov's inequality to the quantity under the root and to the second term, allowing $2^{-42}$ for the one and $3\cdot2^{-42}$ for the other. The distance is then at most $2^{-79}$, except with probability $g2^{-40}$ if the string was picked from $g$ candidates. Once the keys are independent of the wraps, hiding the secrets in the $N$ ciphertexts of X4 costs $N$ PRF terms for $h$, and no lattice term.

*Proof.* We count collisions, as in the leftover hash lemma. The difficulty is that $Y^{256}+1$ splits modulo $q$, so a difference of two vectors $r$ may vanish at some of its roots.

*Step 1: collisions.* Fix $w$. Let $y\in R_q^9$ be the left sides of X1 and X2 under $r$, and $y'$ those under an independent $r'$. Let $o$ and $o'$ be the wraps. For a fixed string, $1+\chi^2=\sum_o\Pr[o]^2/Q(o)=\mathbb E[\mathbf 1(o=o')/Q(o)]$, and we average this over the string too.

Fix $r$ and $r'$. Let $Z$ be the set of roots at which all eight entries of $r-r'$ vanish, let $s=|Z|$, and let $I_Z$ be the ideal of elements that vanish on $Z$. It has $q^{256-s}$ elements. Each entry of $y-y'$ is the inner product of $r-r'$ with one column of $(A,T)$. At a root in $Z$ it is zero, and at any other root it is uniform, independently over roots and columns. So $y-y'$ is uniform on $I_Z^9$. The offset makes $y$ uniform and independent of $y-y'$.

*Step 2: one ring element.* Take a coefficient where $y-y'$ equals $d$, centered modulo $q$. A cell $c$ is an interval shorter than $q/2$, so $\max(0,|c|-|d|)$ of its points stay in it when shifted by $d$, and $Q$ gives it the weight $|c|/q$. Averaging over $y$, the coefficient contributes the factor

```math
k(d)=\sum_{\text{cells }c}\max(0,1-|d|/|c|).
```

Since $\sum_dk(d)=\sum_c|c|=q$, the function $k/q$ is a probability distribution. A ring element contributes the mean of $\prod_jk(D_j)$ over $D\in I_Z$, which is $\rho_Z=q^s\Pr[D\in I_Z]$ for $D$ with independent coefficients drawn from $k/q$. The Fourier transform of $k/q$ is

```math
\hat k(b)=\frac1q\sum_c\frac{\sin^2(\pi|c|b/q)}{|c|\sin^2(\pi b/q)}\ge0,\qquad\hat k(0)=1,
```

because $k$ is a sum of autocorrelations of intervals. By Poisson summation, $\rho_Z$ is the sum of $\prod_j\hat k(b_j)$ over the vectors $b$ orthogonal to $I_Z$. So $\rho_Z\ge1$, and $`\rho_\emptyset=1`$.

Let $P_Z(W)$ be the probability that two uniform points of a box of side $W$ differ by an element of $I_Z$. The eight entries of $r-r'$ all lie in $I_Z$ with probability $P_Z(2^{12})^8$, which bounds the probability that their common zeros are exactly $Z$. Hence

```math
\mathbb E\chi^2\le\sum_{Z\ne\emptyset}P_Z(2^{12})^8\,\bigl(\rho_Z(u)^7\rho_Z(v)^2-1\bigr).
```

Let the cells have width $W$, apart from the last, of width $`W'<W`$. Their number $n_c$ satisfies $n_cW=q+W-W'$, so $k(d)/q\le(1+(W-W')/q)\max(0,W-|d|)/W^2$. The last factor is the distribution of the difference of two uniform points of an interval of length $W$. Therefore $\rho_Z\le q^s(1+(W-W')/q)^{256}P_Z(W)$.

*Step 3: boxes.* Let $P_n(s)$ be the largest $P_Z(W)$ over sets of $s$ roots of $Y^n+1$, for $n$ a power of two up to 256 and $`W<q/2`$. We take the best of three bounds.

1. Fix one point and all but $s$ consecutive coefficients of the other. The $s$ conditions then form a Vandermonde system in distinct nonzero roots, which has one solution modulo $q$. So $P_n(s)\le W^{-s}$.
2. Write a difference as $D_0(Y^2)+YD_1(Y^2)$. The roots of $Y^{2n}+1$ come in pairs $\pm\zeta$, with $\zeta^2$ a root of $Y^n+1$. If $Z$ holds $t$ whole pairs, then $D_1$ vanishes at $t$ points, and given $D_1$, the values of $D_0$ are prescribed at $s-t$ points. A difference of two independent points with one distribution is likeliest to lie in the zero coset, by Cauchy–Schwarz. So $`P_{2n}(s)\le\max_tP_n(t)P_n(s-t)`$, over $\max(0,s-n)\le t\le s/2$.
3. The prime $q$ splits completely in the cyclotomic ring $\mathbb Z[Y]/(Y^n+1)$. A nonzero integer polynomial $f$ in $I_Z$ lies in $s$ of its prime factors, so its algebraic norm is at least $q^s$. The squares of its $n$ complex values sum to $`n\|f\|^2`$, so $`\|f\|^2\ge q^{2s/n}`$ by AM–GM. If $nB^2$ is less than that, a box of side $B+1$ holds at most one point of each coset of $I_Z$. Covering the large box by such boxes gives $P_n(s)\le(\lceil W/(B+1)\rceil/W)^n$.

*Step 4: the sum.* For $s\ge2$ we bound each of the $\binom{256}s$ terms by steps 2 and 3, dropping the $-1$. For $s=1$ that would give only $2^{-134}$ in all, so we evaluate the Fourier sum. For $`Z=\{\zeta\}`$ the vectors orthogonal to $I_Z$ are $(b\zeta^j)_j$, and $`\rho_Z-1=\sum_{b\ne0}\prod_{j<256}\hat k(b\zeta^j)`$. As $\hat k$ is even, the product depends only on the coset of $b$ modulo the 512th roots of unity, and not on $\zeta$. Summing over the 16,368 cosets, in floating point, gives $`\rho_Z-1<2^{-5130}`$ for both widths. The total over all $s$ is below $X$, with its largest term at $s=2$.

*Step 5: many wraps.* Fix the string, and leave out X3 for now. The pairs of a key and a wrap are independent. Relative entropy adds over them, and for each it is the mean over $w$ of a divergence that $\chi^2$ bounds. Pinsker's inequality, and Jensen's for the average over strings, give $\sqrt{NX/2}$.

Redrawing conditions a pair on passing X3, which moves its distribution by at most the probability of failing. On average over the offset, the coefficients of $e$ are independent of each other and of $r$, and each value has probability at most $4093/q$, which is below $1+1/4092$ times the uniform $2^{-11}$. For a uniform coefficient of $r$ or $e$, $\mu+1$ is uniform in $`\{1,\dots,16\}`$. With $M(t)=\frac1{16}\sum_{j=1}^{16}e^{tj^2}$, Chernoff's bound on a failure is

```math
\min_{t>0}\ e^{-9\cdot2^{17}t}\,M(4t)^{2048}\,\bigl((1+1/4092)M(t)\bigr)^{1792}\le2^{-184}.
```

∎

Opening depends on how far the planted secret can stretch a vector. Stack $S_1$ on $S_2$ to form a $15\times2$ matrix $S$.

**Lemma S (spectrum).** The operator norm satisfies $`\|S(\zeta)\|^2\le512x^2`$ at every complex root $\zeta$ of $Y^{256}+1$, except with probability at most

```math
\delta=128\min_{0<\lambda,\varepsilon<1}(1-\lambda)^{-15}\exp\bigl(-\lambda x^2(1-\varepsilon)\bigr)/\varepsilon.
```

At $x^2=95$ this is $2^{-60.7}$.

*Proof.* A coefficient $s$ has even moments $(2+2\cdot4^j)/5\le2^j(2j-1)!!$, so $\mathbb E\exp(ts)\le\exp(t^2)$. Fix a unit vector $z\in\mathbb C^2$. Since $`\sum_{j<256}\zeta^{2j}=0`$, the real and imaginary parts of an entry of $S(\zeta)z$ are orthogonal linear forms in the coefficients, each of squared norm 128. Linearizing the squares with Gaussians gives $`\mathbb E\exp(\lambda\|S(\zeta)z\|^2/512)\le(1-\lambda)^{-15}`$. A uniform $z$ has squared overlap at least $1-\varepsilon$ with the top singular vector with probability $\varepsilon$. Apply Markov's inequality, and sum over the 128 conjugate pairs of roots. ∎

**Lemma D (exact opening).** Let $T=AS_1+S_2$, where $S$ meets the bound of Lemma S at $x^2=95$. For every solution of X1 to X3, aliases included, $w$ can be recovered with at most 122 BCH decodings from

```math
y=2^{18}v+2^{17}-a_v-S_1^\top(2^{11}u+2^{10}-a_u).
```

*Proof.* We have $y=\frac{q-1}2C(w)+n-e'$, with noise $n=S_2^\top r+S_1^\top e$. Let $m=q/4-2^{17}-1/2$, the margin that $e'$ leaves in each coefficient. By the cap, $`\|n\|^2\le512\cdot95\cdot9\cdot2^{29}<61m^2`$.

Center $y_i$ modulo $q$, and give it the score $\sigma_i=(q/4-|y_i|)/m$, clipped to $[-1,1]$. A clean 0 scores 1, and a clean 1 scores $-1$. A codeword $C$ misses the score by $d_i=1-(-1)^{C_i}\sigma_i$. For the true codeword $d_i\le|n_i|/m$, so $`\sum d_i^2<61`$. No other codeword passes this test, since it differs in at least 61 places, where $d_i+d_i'=2$ and so $d_i^2+d_i'^2\ge2$.

To find the codeword, we use Forney's generalized minimum distance decoding. Erase the places with $`|\sigma_i|<\theta`$, for a random threshold with $\Pr[\theta>t]=(1-t)^2$. Count 1 for an erasure and 2 for an error. At $|\sigma_i|=t$, the mean count is $(1-t)^2$ if the sign is right and $2-(1-t)^2\le(1+t)^2$ if it is wrong, so at most $d_i^2$. Some threshold therefore counts at most 60 in all. Filling its erasures with all zeros or with all ones leaves at most 30 errors. So we erase the $j$ least reliable places for $j=0,\dots,60$, decode both fillings, and keep the codeword that passes the test. ∎

### A longer code

A longer code brings $\delta$ down to $2^{-179}$, in a wrap of 2,976 bytes. This *long-code set* of parameters gives $T$ four columns, uses the code $[1023,258,213]$, drops 12 bits in X1, keeps 4 in X2, and caps $`\sum_{r,e}(\mu+1)^2`$ at 430,848. The same formulas, with $\varepsilon^3$ as the divisor in Lemma S, give $X=2^{-269}$ and $x^2=198$. The price is four Module-LWE terms in place of the main set's two, and $2^{-142}$ in place of $2^{-184}$ in Lemma R. For $2^{64}$ wraps the distance is then $2^{-78}$ on average, and $2^{-37.6}$ for all but $2^{-40}$ of strings. The string also grows from 60 to 73 kB, the products in X1 and X2 from 72 to 88, and the decodings in Lemma D from 122 to 426.

## 3 Related work

[Peikert, Vaikuntanathan and Waters](https://eprint.iacr.org/2007/348) build dual-mode encryption from lossy keys, and their Section 7 puts several keys on one matrix, as our columns of $T$ do. [Liu and Sakzad](https://eprint.iacr.org/2025/1583) run a code across such columns. Lemma S is a concrete counterpart of Fact 6 of [Ducas and Micciancio](https://eprint.iacr.org/2014/495). Boudgoust, Jeudy, Roux-Langlois and Wen give leftover hash lemmas over rings ([2020](https://eprint.iacr.org/2020/1020), [2022](https://eprint.iacr.org/2022/472)), adapting a proof of [Micciancio](https://eprint.iacr.org/2004/286) that step 1 of Lemma R also follows. Their lemmas use the first bound of step 3. Here that alone would give about $(1+q^9/2^{209})^{256}>2^{81}$ in place of $X$, where $209=8\cdot12+7\cdot11+2\cdot18$.

[Kosba et al.](https://eprint.iacr.org/2015/1093) and [Baghery and Sedaghat](https://eprint.iacr.org/2020/474) extract by having the prover encrypt its witness. [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204) and [Branco, Döttling and Srinivasan](https://eprint.iacr.org/2024/1716) use strings with two modes for statistical zero knowledge, and [Arte and Bellare](https://eprint.iacr.org/2020/629) study which properties carry over between modes.
