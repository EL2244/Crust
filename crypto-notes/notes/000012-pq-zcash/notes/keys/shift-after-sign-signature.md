# A lattice signature that the host shifts after signing

In Tachyon, each spend is signed under a fresh-looking key $rk$, a random shift of the owner's key, and a zero-knowledge proof ties $rk$ to the hidden coin, or *note* ([Chapter 3](../../03-keys.md)). This divides the work neatly. A small *device* holds the seed and signs. The *host*, the computer that drives it and is not trusted with funds, picks the shift and makes the proof. The proof and the signature do not depend on each other, so [signing and proving can come in either order](../../goals.md#r6). Can a lattice signature do the same?

Here is one that can, for a single signer, if each shifted key is used for at most two signatures. The device signs with its own secret, and the host shifts the signature afterward. This costs 3,280 bytes per *action* (a spend or an output), against 96 with curves. The shifted keys are unlinkable for ideal hashes, with no lattice assumption.

## The idea

Schnorr's signature is built on a linear one-way map $f$, and its public key is $t=f(s)$. The signer picks a *nonce* $y$, hashes $f(y)$ with the message to get a challenge $c$, and gives the *response* $z=y+cs$. The verifier recovers $f(y)$ as $f(z)-ct$ and checks the hash. Now take any *randomizer* $r$, and shift both the key and the response:

```math
rk=t+f(r),\qquad Z=z+cr.
```

Then $`f(Z)-c\,rk=f(z)-ct`$, so $(c,Z)$ is a signature under $rk$. The host can do this without knowing $s$.

[Lyubashevsky's lattice signature](https://eprint.iacr.org/2011/537) has the same algebra. Its map takes a vector with two *blocks*, $x=(x_1,x_2)$, to $f(x)=Ax_1+x_2\bmod q$, for a public matrix $A$. [Esgin, Ersoy and Erkin](https://eprint.iacr.org/2020/845) add a short vector to its finished response to build adaptor signatures. But this $f$ is one-way only on short inputs, and that pulls $r$ in two directions.

The randomizer must be short, or the host could steal. It would pick a secret $s'$ of its own and take $r=(0,f(s')-t)$, which makes $rk=f(s')$. So the proof shows that $r$ is short. A forged response $Z$ then gives back a fairly short $Z-cr$, which is a forgery under $t$ at a larger norm.

The randomizer must also be long enough to hide the key. We want $rk$ to be nearly uniform, as a shifted curve key is, so that it [stays private against later readers](../../goals.md#r19). That takes more entropy in $r$ than there are bits in $f(r)$. In our main parameter set, set II, $r$ is about 160 times as long as $s$.

This is why we shift after signing. A lattice signer hides its secret by *rejection sampling*: it draws a wide Gaussian nonce, and discards responses with just the probability that makes the survivors almost independent of the secret. The nonce must grow in proportion to the secret, so hiding $s+r$ in this way would take one about 160 times as wide. We let rejection sampling hide only $s$, and let each signature leak a little about $r$.

### How much a signature leaks

Look at one coordinate of the first block, in set II. There $r$ has *width* (standard deviation) 133. A challenge is a polynomial with 31 coefficients $\pm1$, so multiplying by it acts roughly like multiplying by $\sqrt{31}$. The response $z$ has width 1,201. It is so wide because rejection sampling sizes every coordinate by the length of the whole vector $cs$, which is about 260.

So $Z=z+cr$ is like a measurement of $r$ with an error of about $1201/\sqrt{31}\approx216$, more than the width of $r$ itself. An observer who sees it narrows $r$ from width 133 to 113, and learns about a quarter of a bit.

Over all 2,176 coordinates the leak is far from negligible, up to about 600 bits. But $r$ has entropy to spare. It starts with 1,300 more bits of collision entropy than $f(r)$ has bits. Our bound leaves it a surplus of 702 after one signature and 273 after two, and would leave none after a third. While a good surplus remains, the leftover hash lemma makes $f(r)$ nearly uniform even to someone who has seen the responses, and $rk$ says almost nothing about $t$.

The host therefore counts the signatures that it publishes under each $rk$. The second lets a changed transaction be signed again under the same key. A third needs a new $rk$ and a new proof.

### A grid and a tag

Two more pieces complete the scheme. The first nearly halves the key. A uniform $rk$ would take about 18 bits per coordinate. Since $r_2$ enters $f(r)$ unmultiplied, the host can use it to steer every coordinate of $rk$ onto a public *grid*, which has 891 points in set II and so takes under 10 bits. The shifted key is then nearly uniform on the grid.

The second ties a signature to its note. Nothing in $rk=t+f(r)$ says which of the owner's notes is being spent, so a host could attach one key and signature to a second note in the same transaction. Each action therefore carries a *tag*, a salted hash of its note commitment. The device computes the tag of the note that the owner approves, and hashes it into the challenge. The proof shows that the tag belongs to the note that it spends.

## What we prove

The three theorems cover quantum attackers, and model the challenge hash as a random oracle.

**Actions cannot be linked (Theorem 1).** A shifted key, its tag and its signatures reveal neither the owner nor [whether the action is a spend or an output](../../goals.md#r14). The observer may hold every seed and compute without limit. We bound only its queries to the *expansion hash*, which stretches seeds and salts into randomness. That hash and the tag's are modeled as random too. The rest of a transaction needs its own privacy argument, and so does the channel between host and device. The observer sees no timing.

**The host cannot steal (Theorem 2).** This is *spend authority*: a note cannot be spent unless its owner approved it together with the *sighash*, the digest of the transaction. The host may choose $r$, clone or roll back devices, and ignore the count of signatures per $rk$. The theorem takes the witness of the host's proof as given. It assumes a pseudorandom function, collision resistance, Module-LWE and SelfTargetMSIS, a variant of Module-SIS in which a hash picks the target. For $N$ keys the reduction loses a factor $N$, and then the further bits in the table below.

**Third parties cannot sign under a published key (Theorem 3),** or alter its signatures, even if they hold the owner's seed, since they lack $r$. This assumes SelfTargetMSIS and Module-SIS, and the same model of the expansion hash. For $q_c$ actions the reduction loses a factor of at most $2^6q_c$, beside statistical terms.

## What it costs

Set I is the smallest, and allows one signature per shifted key. Set II allows two. Set III allows two as well, and has longer digests and challenges.

| | Set I | Set II | Set III | For comparison |
| --- | --- | --- | --- | --- |
| Bytes of key, signature and tag | 3,078 | 3,280 | 3,604 | 96 with curves |
| Linking advantage per action, one signature | $2^{-64}$ | $2^{-129}$ | $2^{-129}$ | |
| The same, two signatures | $2^{-3}$ | $2^{-128}$ | $2^{-128}$ | |
| Bits lost in Theorem 2, at $2^{64}$ signatures per key | 1.8 | 1.5 | 1.7 | |
| Quantum queries to guess a challenge, about | $2^{65}$ | $2^{65}$ | $2^{128}$ | $2^{113}$ for ML-DSA-65 |
| BKZ block size, Module-LWE | 625 | 624 | 686 | 624 for ML-DSA-65 |
| BKZ block size, SelfTargetMSIS | 638 | 674 | 638 | 638 for ML-DSA-65 |

The linking figures are [upper bounds](../../code/keys/shift-after-sign-signature/bounds.py) for $2^{30}$ keys, for all but a fraction of about $2^{-20}$ of the public parameters, and for samplers as precise as Section H specifies. They add up over actions. Over a year at 50,000 four-action transactions per second, the bound is only $2^{-22}$ in set I, against $2^{-86}$ in the others. Queries to the expansion hash add a term of their own, at most $2^{-125}$ for one action at $2^{128}$ queries.

The row on guessing a challenge is for one key, and guessing gains nothing from many keys. The proofs do lose. For $N=2^{30}$ keys, the bound of Theorem 2 is of use only up to about $2^{49}$ quantum queries in sets I and II, and $2^{113}$ in set III. For a year's actions, that of Theorem 3 stops at about $2^{41}$ and $2^{105}$ (Section H). A search for one of $2^{30}$ seeds of 256 bits also takes about $2^{113}$ queries (Section A).

The last two rows are [core-SVP estimates](../../code/keys/shift-after-sign-signature/sizes.py) of the block size that BKZ lattice reduction needs, and do not absorb the factor $N$ either. The Module-LWE row counts the primal attack. [With the dual and hybrid attacks](../../code/shared/lattice_prices.out), sets I and II cost 4 to 6 bits less than ML-DSA-65, and up to 3 more than ML-KEM-768. The estimates size SelfTargetMSIS as a short-vector problem at its own norm. Reducing it to Module-SIS, as the Corollary in Section F does for classical attackers, doubles the norm, and there the block sizes are 541 to 576.

Verification in [our prototype](../../code/keys/shift-after-sign-signature/README.md), whose samplers are less precise, runs in about 0.1 ms. On average the signer needs about 16 to 18 rejection-sampling trials, and it sends the host a single *reply* of about 2 kB. On an emulated Cortex-M4, [our firmware](../../code/keys/shift-after-sign-signature/device/README.md) signs in 46–48 million cycles on average, with 20–25 kB of RAM. A curve key requires one scalar multiplication in the proof. By our count, ours requires 59–66 *hash calls* (compressions in the circuit) plus some lattice arithmetic. We estimate the arithmetic as equivalent to about 6 additional calls over a large prime field, and to 170 to 1,100 over a binary field. The basis for these figures is given in Section H.

## Where it stops

The device is *stateless*: it holds nothing but its seed. That seed may be copied onto other devices, on condition that all implementations derive keys bit for bit alike and each has a separate nonce stream. The host, on the other hand, holds state: the count. A host that has been cloned or rolled back may publish more signatures under a single $rk$ than its set allows. Theorems 1 and 3 then no longer protect that action. The other actions keep their protection as long as the host's randomness is still fresh, since the proofs treat actions one at a time and the extra signatures only add to the counts of salts and queries. Theorem 2 keeps funds safe regardless.

The host's request and the device's reply would each link the action, so both must stay secret. And the device [recomputes what it signs](../../goals.md#r5) only in part: it checks the note, but takes the digest of $rk$ on trust unless it is given $r$.

The scheme is for one signer. Its natural threshold variant needs state on the device, and one rollback of that variant can reveal the key (Proposition 4).

The keys and signatures stay on chain. Checking them in an aggregate proof and then dropping them would put the challenge hash in a circuit, which our theorems do not cover.

A simpler design divides the work in the same way: commit to a Merkle tree of fresh keys, and show one for each spend. Section H sketches it, at an estimated 2.8 kB. What the shift buys is unlimited spends, and keys that stay unlinkable after the seed is exposed.

Other pages take the shift further. [List rejection](list-rejection-signature.md) brings the size down to 2.9 kB, [another variant](stock-verifier-key-shift.md) works with an unmodified ML-DSA-87 verifier at 7.2 kB, and [a different signer](rerandomisable-lattice-signatures.md) removes the count at 8.0 kB, with a forgery proof for classical attackers.

## A. Notation and assumptions

**The ring.** Let $d\ge 4$ be a power of two, $R=\mathbb{Z}[x]/(x^d+1)$, $q\equiv 5\pmod 8$ a prime, and $R_q=R/qR$. We identify elements of $R^{\ell}$ with their coefficient vectors, and $\Vert\cdot\Vert$ is the Euclidean norm. A vector $x=(x_1,x_2)\in R^{\ell_1}\times R^{\ell_2}$ has two blocks, and $\ell=\ell_1+\ell_2$ ring components $x^{(1)},\ldots,x^{(\ell)}$. The blocks have $m_1=\ell_1d$ and $m_2=n=\ell_2d$ integer coordinates, and $m=m_1+m_2$. In set II, $d=128$, $\ell_1=9$, $\ell_2=8$ and $q=288733$. Section H lists all the parameters.

Multiplication is easiest to understand at the $d$ complex roots $\zeta$ of $x^d+1$. The matrix of multiplication by $a\in R$ is normal, with eigenvalues $a(\zeta)$, and all such matrices commute. Its transpose is multiplication by $`a^{*}(x)=a(x^{-1})`$. Parseval's identity says that $`\sum_{\zeta}|a(\zeta)|^2=d\Vert a\Vert^2`$. We define the *spectral norm* by $`\mathrm{spec}(x)^2=\max_{\zeta}\sum_i|x^{(i)}(\zeta)|^2`$. It bounds the product of $x$ with any $c\in R$, since

```math
\Vert cx\Vert^2=\frac{1}{d}\sum_{\zeta}|c(\zeta)|^2\sum_i|x^{(i)}(\zeta)|^2\le\Vert c\Vert^2\,\mathrm{spec}(x)^2.
```

**Gaussians.** For a positive definite $\Lambda$ put $`\rho_{\Lambda}(x)=\exp(-x^T\Lambda x/2)`$, extended to sets by summation. The discrete Gaussian on $\mathbb{Z}^m$ with center $\mu$ is $`D_{\Lambda,\mu}(x)=\rho_{\Lambda}(x-\mu)/\rho_{\Lambda}(\mathbb{Z}^m-\mu)`$. Each block has its own width. For a pair of widths $\sigma=(\sigma_1,\sigma_2)$, the matrix $`\Lambda_{\sigma}`$ is diagonal with $`\sigma_{\iota}^{-2}`$ on block $\iota$, and $`D_{\sigma}=D_{\Lambda_{\sigma},0}`$. Nonces have integer widths $\sigma$, and randomizers have widths $\varrho=(\varrho_1,\varrho_2)$. The bounds use a Gaussian sum and a tail bound:

```math
\vartheta(a)=\sum_{j\in\mathbb{Z}}e^{-aj^2},\qquad\psi(u)=\exp\Big(-\frac{m}{2}(u-1-\ln u)\Big).
```

We write TV for total variation distance, $\Vert\cdot\Vert_1$ for the $\ell_1$ norm of a signed measure, $|\alpha|$ for total mass and $[E]$ for the indicator of $E$. A uniform distribution is $U$, and a uniform average is avg. Letters introduced inside a lemma, theorem or proof are local to it.

**Public parameters.** These are $A\in R_q^{\ell_2\times\ell_1}$ and an offset $b\in R_q^{\ell_2}$, uniform and independent. Put $f(x)=Ax_1+x_2\bmod q$. The grid is $`T=\{\lfloor jq/J_T\rceil:0\le j<J_T\}\subset\mathbb{Z}_q`$, and shifted keys lie in $b+T^n$. The proofs hold for any nonempty $T$. The challenge set $\mathcal{C}$ holds the elements of $R$ with exactly $k$ coefficients $\pm 1$ and the others zero. Secret coordinates come from the distribution $\mathcal{S}$ of ML-KEM-768, the sum of four bits minus 2, which has variance 1.

All keys share $A$, since the verifier needs it and a matrix for each key would identify the owner. [Zakharov, Kudinov, Balatska and Chopa](https://eprint.iacr.org/2026/1628) make the same point about derived Dilithium keys. [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) name two concerns with a shared matrix: it could be generated with a trapdoor, and one very costly lattice reduction would serve against every key. In practice $A$ and $b$ are hashed from a public seed, which is the usual countermeasure to the first. The second remains.

Our games draw $A$ and $b$ uniformly, and do not let the attacker choose them. To cover the hashing, model it as one more random oracle, read at a seed fixed in advance. Discarding draws of $q$ or more makes $A$ and $b$ exactly uniform, and a reduction plants them by setting the accepted draws before the game starts. Suppose that the attacker may instead pick one of $N_A$ seeds listed in advance. Then the bounds of Theorems 2 and 3 are multiplied by $N_A$. Theorem 1 holds with $N_AN'$ in place of its number $N'$ of signers, and its part (b) excludes a fraction of the lists of pairs.

**Rounding.** The challenge hash reads only the high part of $f(y)$. For $J\le q$, and coordinate by coordinate, let $\mathrm{hi}(w)=\lfloor wJ/q\rceil\bmod J$, and let $\mathrm{rep}(j)=\lfloor jq/J\rceil$ be the representative of a high part. The map rep is injective, and each fiber of hi has at most $K_0=\lceil q/J\rceil$ points per coordinate. The rounding error $\mathrm{rep}(\mathrm{hi}(w))-w$ has a lift to the integers of absolute value at most $q/(2J)+1/2$.

**Hashes.** Digests have $\lambda$ bits: 256 in sets I and II, and 384 in set III. A signature is bound to three of them, the digest $\rho$ of the shifted key (a Gaussian $`\rho_{\Lambda}`$ always has a subscript), the tag $\tau$ and the sighash $\mathsf{m}$. We call the triple $j=(\rho,\tau,\mathsf{m})$ a *slice*, since fixing it selects a slice of the challenge hash's domain. There are $N_J=2^{3\lambda}$ slices.

- The *challenge hash* $`H:\mathbb{Z}_J^n\times\{\text{slices}\}\to\mathcal{C}`$ is a random oracle, and is never evaluated inside a proof.
- The hashes $H_k$ of keys, $`H_{\rho}`$ of shifted keys and $G$ of tags are fixed functions. So is the note commitment $\mathrm{Cm}(ak,\omega)$, also of $\lambda$ bits, where $ak$ is the digest of the owner's key and $\omega$ is the rest of the note's opening. The commitment includes the step $pk=\mathrm{hash}(ak,nk)$ that combines $ak$ with the nullifier key. We write $`\varepsilon_{\mathrm{cr}}`$ for the probability that the reduction finds a collision in $H_k$, $G$ or $\mathrm{Cm}$.
- The expansion hash $F$ has a long output. Theorem 2 treats it as a pseudorandom function keyed by the seed, with multi-user advantage $`\varepsilon_{\mathrm{prf}}`$. Theorems 1 and 3 treat it as a random oracle.

The length of the seed sets a floor for $`\varepsilon_{\mathrm{prf}}`$. Our code takes seeds of 256 bits, and keys of different seeds may share every other input of KeyGen. So an attacker who holds $N$ such public keys, in a memory that it can read in superposition, finds one of the seeds with probability about $NQ^2\,2^{-256}$ in $Q$ key generations. For $2^{30}$ seeds this reaches 1 at $Q=2^{113}$. Seeds of 384 bits move that point to $2^{177}$, beyond the $2^{128}$ of set III.

The string $pid$ is a digest of the parameter set and of $(A,b)$. Both $H$ and $H_k$ take it as a constant prefix, which we suppress; it is precomputed, and costs nothing in a circuit. Equal values of $H_k$ under two prefixes count as a collision. The string $ver$ names one bit-exact implementation of the signing loop.

**Assumptions.** Each $\varepsilon$ refers to a reduction that runs the attacker once, and may itself use a random oracle.

- *Module-LWE.* The advantage in telling $(A,f(s))$, for $s\gets\mathcal{S}^m$, from uniform is $`\varepsilon_{\mathrm{LWE}}`$.
- *Module-SIS.* The probability of finding $x\ne 0$ with $f(x)=0$ and $\Vert x\Vert\le\beta$ is $`\varepsilon_{\mathrm{SIS}}(\beta)`$.
- *SelfTargetMSIS.* This is the problem of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), here in the Euclidean norm. Given uniform $A$ and $t^{\circ}$, and a random oracle $H'$ from $`R_q^{\ell_2}\times\{\text{slices}\}`$ to $\mathcal{C}$, find $(x,c,j)$ with $\Vert x\Vert\le\beta$ and $H'(f(x)-ct^{\circ},j)=c$. The probability of success is $`\varepsilon_{\mathrm{ST}}(\beta)`$.

The last assumption says, in effect, that nobody can forge under a uniform key without seeing any signatures. Theorem 2 adds the real key, the signatures, and a host that chooses the shift.

## B. Construction

For each action, the host first runs Rand and Tag, which fix $rk$ and $\tau$. It can then prove the relation below while the device runs Sign. Last, it runs Shift on the device's reply.

**KeyGen** (device; input the seed and a key identifier $id$). Draw $s\gets\mathcal{S}^m$ from $F(\mathrm{seed};\text{key},pid,id)$ until it passes the *key filter*, a test given below that keeps only secrets that rejection sampling hides well. This derivation is bit-exact, and common to all implementations. Put $t=f(s)$ and $ak=H_k(t)$. The host caches $t$. The device reruns KeyGen for every signature.

**Rand** (host; input $t$). We want a Gaussian $r$ that puts $rk$ on the grid and passes a shortness test $\mathrm{ok}(r)$, also given below. We draw $r_1$ freely, and then use $r_2$ to step to a nearby grid point. Some positions have a little more Gaussian weight within reach than others, and a rejection step accounts for that. For $`a\in\mathbb{Z}_q`$ let $`E_a=\{x\in\mathbb{Z}:a+x\bmod q\in T\}`$ be the steps that reach the grid, $`\mathcal{N}(a)=\sum_{x\in E_a}e^{-x^2/2\varrho_2^2}`$ their weight, and $`\mathcal{N}_{\mathrm{max}}=\max_a\mathcal{N}(a)`$. One *pass* is as follows.

1. Draw $r_1$ from the first block of $`D_{\varrho}`$, and put $u=t+Ar_1-b$.
2. Continue with probability $`\prod_i\big(\mathcal{N}(u_i)/\mathcal{N}_{\mathrm{max}}\big)`$, and otherwise restart.
3. Draw each coordinate $`r_{2,i}\in E_{u_i}`$, giving $x$ the weight $e^{-x^2/2\varrho_2^2}$.
4. Restart unless $\mathrm{ok}(r)=1$. Output $r$ and $rk=t+f(r)\in b+T^n$.

In our sets this takes about 62 passes on average.

**Tag** (host; input a note commitment $cm$ and a type, spend or output). Draw a string $\theta$ of $\lambda+272$ truly random bits, and put $\tau=G(\theta,\mathrm{type},cm)$. The extra 272 bits make the tag statistically hiding for a random $G$ (Lemma 10). The sighash $\mathsf{m}$ covers $`\rho=H_{\rho}(rk)`$ and $\tau$ for every action.

**Relation.** The proof's statement contains $(rk,\tau)$. It may hold $\rho$ in place of $rk$, so that the scheme gives recursion just two digests to carry per action. For a spend, the witness $(t,r,\theta,\omega)$ satisfies

```math
rk=t+f(r),\qquad\mathrm{ok}(r)=1,\qquad\tau=G(\theta,\text{spend},\mathrm{Cm}(H_k(t),\omega)),
```

with ok computed over the integers. For an output, $t=0$ and $\tau=G(\theta,\text{output},cm)$.

**Sign** (device; input $id,\rho,\mathrm{salt},\theta,\omega,\mathsf{m}$, where the host's salt has 512 bits). Recompute $cm=\mathrm{Cm}(ak,\omega)$ and $\tau=G(\theta,\text{spend},cm)$, and get the owner's approval of $(cm,\mathsf{m})$. Put $j=(\rho,\tau,\mathsf{m})$, and draw 256 fresh bits $\mathrm{rnd}$. All further randomness, including that of the decisions to accept, comes from the stream

```math
F(\mathrm{seed};\text{nonce},pid,ver,id,ak,\mathrm{salt},\mathrm{rnd},j).
```

Repeat the following *trial* at most $L=128M$ times. The parameter $M$ is roughly the expected number of trials.

1. Draw a nonce $`y\gets D_{\sigma}`$, and compute the *nonce commitment* $w=\mathrm{hi}(f(y))$.
2. Put $c=H(w,j)$ and $z=y+cs$.
3. Accept with probability $`\mathrm{acc}(y,c)=\min(1,D_{\sigma}(z)/(MD_{\sigma}(y)))`$.

On acceptance, reply with $(c,z_1,w-\mathrm{hi}(Az_1-ct))$. After $L$ rejections, reply $\bot$. The reply's last part is a *hint* that stands in for $z_2$: since $Az_1-ct=f(y)-z_2$, its high part needs only a small correction to become $w$.

An output needs no device. The host runs one trial itself, with $s=0$ and $M=1$.

**Shift** (host). Recover $w$ from the reply. Put $z'=z_1+cr_1$, compute a new hint $`h=w-\mathrm{hi}(Az'-c\,rk)\bmod J`$, and output $\Sigma=(c,z',h)$. If the reply is $\bot$, or if $\Sigma$ fails verification or exceeds the fixed encoding length, output $\bot$ instead, and start again with fresh $\theta$, $r$ and salt.

**Verify** $(rk,\tau,\mathsf{m},\Sigma)$. Put $`u=Az'-c\,rk`$ and $w=\mathrm{hi}(u)+h$. Let $e'$ be the centered lift of $\mathrm{rep}(w)-u$, which plays the part of the missing second block. Accept if all of the following hold.

- The received bytes of $rk$ and $\Sigma$, padding included, equal the re-encoding of the decoded values.
- $rk\in b+T^n$.
- $`c=H(w,(H_{\rho}(rk),\tau,\mathsf{m}))`$.
- $\Vert(z',e')\Vert\le B$.

### Rules

**Fresh values.** The values $\theta$ and $r$ are fresh for every attempt, and the salt is fresh for every call of Sign. None is derived from the wallet's seed, which the observer may hold. The host may expand from $F$ the randomness of Rand and that of each signature of an output, each under a fresh 512-bit salt of its own. The prover's randomness must not come from the seed either.

**The count.** At most $\nu_0$ signatures are published per $rk$: one in set I, and two in sets II and III. The host keeps this count beside $r$, for one action, and a host in doubt draws a new $r$.

**Encodings.** The hashes $H_k$ and $`H_{\rho}`$ read the coordinates of $t$ and the grid indices of $rk$ at a fixed width. Transaction identifiers do not cover $\Sigma$.

**A private channel.** The request to Sign opens the tag, so it must stay secret. So must the reply. With the published signature it gives $cr_1=z'-z_1$, and hence $r_1$, since $R$ is a domain. Then $rk-Ar_1=t+r_2$ is the owner's key with a little noise. In [our runs](../../code/keys/shift-after-sign-signature/test.out) of set I, two such values differ by 168 per coordinate (root mean square) if they come from one key, and by 92,000 if they come from two. So the reply is encrypted to the holder of $r$, who alone can finish the signature.

The games leave this channel out. Its keys cannot come from the seed, which the observer may hold, and the device stores nothing else. So either the link is one that the observer cannot record, or each session starts with a fresh key exchange, which needs good randomness on the device. An observer who records such a session is held off only by that exchange's assumption. Our counts of bytes and cycles do not include the channel.

A device that is also given $r$ can recompute $rk$ and run Shift itself. Its output is then a function of the request and the reply, so all the theorems still apply.

### Three shortcuts that fail

We tried three simplifications of the hash inputs in [our own signer](../../code/keys/shift-after-sign-signature/test.c), one at a time, and each allows an attack. None of the attacks succeeded with the inputs restored.

*Leaving the key and tag out of the nonce stream.* Suppose that the stream reads none of $id$, $ak$ and $\tau$, and that $\mathrm{rnd}$ is fixed. A host can repeat one request under new tags, and get the same nonces with new challenges. Two responses $z$ and $\tilde{z}$ from the same trial, with challenges $c$ and $\tilde{c}$, give $z-\tilde{z}=(c-\tilde{c})s$. One known key then exposes nonces that the other keys share. Between 5 and 9 signatures revealed four keys of one seed, in each of 50 runs per set.

*Sharing one $ver$ between implementations.* With $\mathrm{rnd}$ fixed, two samplers of different precision can turn one stream into almost the same nonce, which then meets two different challenges. This is the effect that [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) produce with faults. With sampler tables of 53 and 24 bits, 10, 17 and 41 of 300 pairs of calls revealed our signer's key, in sets I, II and III. With distinct $ver$ or fresh $\mathrm{rnd}$, none did.

*Leaving the tag out of the challenge.* One pair $(rk,\Sigma)$ then authorizes a second note of the same key in the same transaction, which the device never displayed.

### Two integer tests

The tests on $r$ and $s$ are both about values at complex roots, yet both must be exact. The first runs inside a proof, and the second decides which key a seed gives. So we compute with a table of rounded cosines, $`C_{au}=\lfloor 2^{16}\cos(\pi u(2a+1)/d)\rceil`$, and allow for every rounding error on the safe side.

**Randomizer test.** This certifies that $\mathrm{spec}(r)\le B_s$, so that $cr$ is short for every challenge. For $r\in R^{\ell}$ let $`g=\sum_ir^{(i)}r^{(i)*}\in R`$, computed over the integers. Put $\mathrm{ok}(r)=1$ if

```math
(2^{16}+d/2)g_0+2\sum_{u=1}^{d/2-1}g_uC_{au}\le 2^{16}B_s^2\quad\text{for all }0\le a<d/2.
```

Its pass rate is $`p_{\mathrm{ok}}=\Pr_{r\gets D_{\varrho}}[\mathrm{ok}(r)=1]`$.

**Key filter.** Gaussian rejection sampling is slightly imperfect, and more so when $cs$ is long. The filter certifies that a key's *rejection error*, averaged over challenges, is at most a target $\bar{\delta}$. Lemma 3 bounds that error by a quantity $\Delta(s)$, and its proof shows where the following constants come from.

Fix integers $\gamma\ge 1$ and $M\ge 2$, and put $`\lambda_{\gamma}=\gamma(\gamma+1)/2`$ and $`C_{\gamma}=\gamma^{\gamma}/(1+\gamma)^{1+\gamma}`$. Let $p=k/d$ be the density of a challenge, $`p_{\mathrm{wt}}=\binom{d}{k}p^k(1-p)^{d-k}`$, and $v=\hat{v}/2^{16}$ with $\hat{v}=\lfloor 2^{16}\sqrt{p/3}\rfloor+1$. We require $p\le 1/3$ and $5v\ge 1$. For $s\in R^{\ell}$ let $`P_s(\zeta)=\sum_i|s^{(i)}(\zeta)|^2/\sigma_{(i)}^2`$, where $`\sigma_{(i)}`$ is the width of the block of component $i$, and let $`\bar{P}_s`$ be its average over $\zeta$. Then

```math
\Delta(s)=C_{\gamma}M^{-\gamma}p_{\mathrm{wt}}^{-1}e^{\lambda_{\gamma}k\bar{P}_s}\prod_{\zeta}\big(1-2\lambda_{\gamma}v(P_s(\zeta)-\bar{P}_s)\big)^{-1/2},
```

read as $\infty$ unless every bracket is positive. The filter is the following integer test, and no other may be used in its place. Let $\hat{S}=\sigma_1^2\sigma_2^2$, $`\hat{g}=\hat{S}\sum_is^{(i)}s^{(i)*}/\sigma_{(i)}^2\in R`$ and $`\hat{E}_a=(d/2)\hat{g}_0+2\sum_{u=1}^{d/2-1}\hat{g}_uC_{au}`$.

1. For the exponential, start with $`\hat{X}=\lfloor 2^{256}(1-\lambda_{\gamma}k\hat{g}_0/(2^{16}\hat{S}))\rfloor`$, and replace $\hat{X}$ by $\lfloor\hat{X}^2/2^{256}\rfloor$ sixteen times.
2. For the product, take $a=0,\ldots,d/2-1$ in turn. Put $`\hat{X}_a=\lfloor 2^{256}(1-2\lambda_{\gamma}v\hat{E}_a/(2^{16}\hat{S}))\rfloor`$, and replace $\hat{X}$ by $`\lfloor\hat{X}\hat{X}_a/2^{256}\rfloor`$.
3. The key passes if the starting value and all the $`\hat{X}_a`$ are positive, and the final $\hat{X}$ is at least $`2^{256}C_{\gamma}M^{-\gamma}/(p_{\mathrm{wt}}\bar{\delta})`$.

Let $p_K$ be the probability that $s\gets\mathcal{S}^m$ passes. In our sets we measure about one in three for $p_K$, and about one in eight for $`p_{\mathrm{ok}}`$.

### The algebra

Parts (c) and (d) of the next lemma are the two halves of the idea. By (c), a published signature depends on the secret only through $rk$, $c$ and the *shifted response* $Z$. By (d), any accepted signature can be shifted back to $t$, whichever valid $r$ the host chose.

**Lemma 1 (algebra).**

- (a) If $\mathrm{ok}(r)=1$, then $\mathrm{spec}(r)\le B_s$.
- (b) Rand outputs $`D_{\varrho}`$ conditioned on $t+f(r)\in b+T^n$ and $\mathrm{ok}(r)=1$.
- (c) Let $(r,rk)$ come from Rand and $(y,c,z)$ from an accepted trial, and put $Z=z+cr$. Then $`f(y)=f(z)-ct=f(Z)-c\,rk`$, and the output of Shift is a function of $(A,b,rk,c,Z)$. The signature verifies if it fits the encoding and $\Vert(Z_1,Z_2+e)\Vert\le B$, where $e$ is the centered lift of $\mathrm{rep}(w)-f(y)$.
- (d) If Verify accepts under $rk=t+f(r)$ with $\mathrm{ok}(r)=1$, then $x=(z',e')-cr$ satisfies $\mathrm{rep}(w)=f(x)-ct$ and $\Vert x\Vert\le\beta:=B+\sqrt{k}B_s$.

*Proof.* (a) Since $`g=g^{*}`$ and $x^{-u}=-x^{d-u}$, we have $`g_{d-u}=-g_u`$ and $`g_{d/2}=0`$. So at $\zeta=e^{\pm\pi i(2a+1)/d}$,

```math
\sum_i|r^{(i)}(\zeta)|^2=g(\zeta)=g_0+2\sum_{u=1}^{d/2-1}g_u\cos(\pi u(2a+1)/d).
```

Each $g_u$ is the inner product of $r$ with an isometric image of $r$, so $|g_u|\le g_0$. Rounding the cosines therefore changes $2^{16}g(\zeta)$ by at most $\sum_u|g_u|\le(d/2)g_0$, which the test adds.

(b) The factors $\mathcal{N}(u_i)$ of steps 2 and 3 cancel. So one pass outputs $r$ with probability proportional to $`\rho_{\Lambda_{\varrho}}(r)\prod_i[r_{2,i}\in E_{u_i}]\,\mathrm{ok}(r)`$.

(c) The identity is linearity of $f$. Hence $z'=Z_1$ and $`w=\mathrm{hi}(f(Z)-c\,rk)`$. The verifier's $u$ equals $f(y)-Z_2$, so $e'\equiv Z_2+e$, and the centered lift is the shortest lift. The hash check holds by construction, so both ways of failing, by norm and by length, depend only on $(rk,c,Z)$.

(d) We have $\mathrm{rep}(w)=u+e'=f(z',e')-ct-cf(r)$, and $\Vert cr\Vert\le\sqrt{k}B_s$ by (a). ∎

## C. Games

### Unlinkability

The attacker knows every secret key, names two actions, and must tell which one an honest host and device carried out.

Draw $A$, $b$, $H$ and keys $s_1,\ldots,s_N$ independently. Index 0 denotes the signer of an output, with $s_0=0$ and $M=1$, so there are $N'=N+1$ signers. The attacker is unbounded, and receives $A$, $b$, the whole table of $H$ and all the $s_i$. Up to $q_c$ times it submits two choices, $(i_0,cm_0)$ and $(i_1,cm_1)$. The challenger holds a bit $\beta_0$. It runs Tag and Rand for $`(i_{\beta_0},cm_{\beta_0})`$, and returns $(rk,\tau)$. At any later times the attacker submits up to $`\nu_0\in\{1,2\}`$ messages $\mathsf{m}$ for this action, and receives the outputs of Shift. Its advantage is the difference between its probabilities of outputting 1 under the two bits.

In the *true-randomness game*, Rand and Sign use truly random bits. In the *real game*, $F$ is a random oracle, and keys and randomness are derived as in Section B, from distinct pairs (seed, $id$). There the attacker receives all the seeds, chooses $ver$ and $\mathrm{rnd}$, and makes $q_F$ quantum queries to $F$. The host's salts are then all that hides the nonces, and without a bound on $q_F$ the attacker would enumerate them and link.

A host that starts again after $\bot$ begins a new action, so $q_c$ counts attempts. The challenger's Shift need not query $H$, since its hash check holds by construction (Lemma 1(c)).

The attacker sees no timing, and no count of passes or trials. Such counts would link. An output takes one trial, and a spend about $M$. The number of tries of KeyGen is fixed for each key, and carries [2.6 to 2.9 bits](../../code/keys/shift-after-sign-signature/bounds.py) about it.

The game omits the proof and the rest of its statement. Simulated proofs depend only on the statement, so the proofs add the error of simulating all $q_c$ of them, once for each value of the bit. That error has to hold against this attacker, which calls for statistical zero knowledge ([Chapter 8](../../08-zero-knowledge.md)).

### Unforgeability against the host

The attacker is now the host, and tries to spend a note under a sighash with which that note was never approved.

Draw $A$, $b$, $H$ and $N$ keys with distinct triples (seed, $pid$, $id$). Seeds may repeat, and keys of other parameter sets use their own $A$, $b$ and $H$. The attacker receives $A$, $b$ and all the $t_i$, and makes $q_H$ quantum queries to $H$. It calls Sign classically on inputs of its choice, choosing $ver$ and $\mathrm{rnd}$ as well, at most $q_s$ times per key and $q_t$ times in total. A call records $(i,cm,\mathsf{m})$, and reveals the number of trials along with the reply. Sign is a function of the seed and these inputs, so cloning, restoring or rolling back a device gives the attacker nothing more. The number $q_s$ counts the calls to all copies. A call under any other $id$ counts in $q_t$, and the reduction runs it honestly. The game reveals no seed, a limit that Section F lifts.

The attacker outputs $`(rk^{*},\tau^{*},\mathsf{m}^{*},\Sigma^{*})`$, a spend witness $`(t^{*},r^{*},\theta^{*},\omega^{*})`$ for $`(rk^{*},\tau^{*})`$, an index $i$ and an opening $\omega^{\circ}$. Put $`cm^{*}=\mathrm{Cm}(H_k(t^{*}),\omega^{*})`$. It wins if Verify accepts, the note belongs to key $i$ in that $`cm^{*}=\mathrm{Cm}(ak_i,\omega^{\circ})`$, and $`(i,cm^{*},\mathsf{m}^{*})`$ is not recorded.

A real host outputs a proof rather than a witness. A *straight-line extractor*, which recovers the witness without rewinding, turns it into an attacker of this kind, at the cost of the extractor's error. For real hosts, Theorem 2 takes such an extractor as a hypothesis, and [Chapter 7](../../07-recursion.md) discusses which proofs have one. If the statement holds $\rho$ in place of $rk$, collisions of $`H_{\rho}`$ join $`\varepsilon_{\mathrm{cr}}`$.

The guarantee is for each pair of note and sighash. It does not say what the device should display when several approvals share one sighash.

### Third-party forgery

This is the unlinkability game, in either form, with a single choice $(i,cm)$ per action. The attacker still holds the secret keys, but it is efficient, and makes $q_H$ quantum queries to $H$ instead of reading its table. It wins with a triple $`(\tau^{*},\mathsf{m}^{*},\Sigma^{*})`$ that verifies under one of the returned keys $rk$, in either of two cases.

- (a) The pair $`(\tau^{*},\mathsf{m}^{*})`$ was not submitted for that action.
- (b) It was submitted, Shift never returned $\bot$ for it, and $`\Sigma^{*}`$ differs from the signatures returned for it.

This game omits the proofs too. We simulate them before any other step, which adds the simulation error once, and here zero knowledge against efficient quantum attackers is enough.

## D. Gaussian lemmas

The theorems need three facts about Gaussians: rejection sampling hides $s$ (Lemma 3), $f$ takes a wide Gaussian to a nearly uniform value (Lemmas 4 to 6), and nonce commitments are unpredictable (Lemma 7). Behind them is the fact that a wide Gaussian's sum over the integers is almost exactly its integral.

**Lemma 2 (Poisson).** $`\rho_{\Lambda}(\mathbb{Z}^m-\mu)\le\rho_{\Lambda}(\mathbb{Z}^m)`$. If $\Lambda\preceq 2\lambda_0I$, then $`\rho_{\Lambda}(\mathbb{Z}^m-\mu)\in(1\pm\eta)(2\pi)^{m/2}\det\Lambda^{-1/2}`$, with $\eta=\vartheta(\pi^2/\lambda_0)^m-1$.

*Proof.* Poisson summation gives

```math
\rho_{\Lambda}(\mathbb{Z}^m-\mu)=(2\pi)^{m/2}\det\Lambda^{-1/2}\sum_{a\in\mathbb{Z}^m}e^{-2\pi^2a^T\Lambda^{-1}a}\cos(2\pi\langle a,\mu\rangle).
```

The sum is largest at $\mu=0$. Its term at $a=0$ is 1, and the others total at most $\eta$ in absolute value, since $2\pi^2a^T\Lambda^{-1}a\ge\pi^2\Vert a\Vert^2/\lambda_0$. ∎

We take $`\lambda_0=\max_{\iota}(\varrho_{\iota}^{-2}+2k^2\sigma_{\iota}^{-2})`$, which covers the distribution of $r$ given two shifted responses, and put $\bar{\eta}=(1+\eta)/(1-\eta)^2$. In all our sets $`\eta<2^{-4300}`$, so $\bar{\eta}$ can be read as 1.

### Rejection sampling

Before rejection, $z$ is a Gaussian centered at $cs$, and we want one centered at 0. Rejection can only remove weight. It therefore succeeds exactly wherever the target is at most $M$ times the source, and the rejection error $\delta$ is the weight by which the target sticks out above that. We average this error over challenges rather than taking the worst one, since a rare challenge can stretch $s$ much more than a typical one does.

**Lemma 3 (rejection).** Put $`\delta_c=\sum_z(D_{\sigma}(z)-MD_{\sigma}(z-cs))_{+}`$, $`\delta=\mathrm{avg}_c\,\delta_c`$ and $\bar{p}=(1-\delta)/M$. Consider one trial with a fresh uniform $c$.

- (a) It accepts with output $(c,z)$ with probability $`|\mathcal{C}|^{-1}\min(D_{\sigma}(z-cs),D_{\sigma}(z)/M)`$, and accepts with total probability $\bar{p}$. The accepted distribution is within TV $\delta$ of $`U(\mathcal{C})\times D_{\sigma}`$.
- (b) With $`V_c=(cs)^T\Lambda_{\sigma}(cs)`$, we have $`\delta_c\le C_{\gamma}M^{-\gamma}e^{\lambda_{\gamma}V_c}`$.
- (c) $\delta\le\Delta(s)$.
- (d) A key that passes the filter has $\Delta(s)\le\bar{\delta}$.

*Proof.* (a) Multiply $`D_{\sigma}(y)`$ by acc, and use $`\min(a,a'/M)=(a'-(a'-Ma)_{+})/M`$. Summing over $z$ gives $(1-\delta_c)/M$. The accepted distribution is the ideal one, less an excess of mass $\delta$, divided by $1-\delta$. So at every point it is at least the ideal less the excess.

(b) The maximum of $(1-a)a^{\gamma}$ on $[0,1]$ is $`C_{\gamma}`$, so $`(1-a)_{+}\le C_{\gamma}a^{-\gamma}`$. Take $`a=MD_{\sigma}(z-cs)/D_{\sigma}(z)`$, and complete the square:

```math
\delta_c\le C_{\gamma}M^{-\gamma}\sum_zD_{\sigma}(z)^{1+\gamma}D_{\sigma}(z-cs)^{-\gamma}=C_{\gamma}M^{-\gamma}e^{\lambda_{\gamma}V_c}\,\frac{\rho_{\Lambda_{\sigma}}(\mathbb{Z}^m+\gamma cs)}{\rho_{\Lambda_{\sigma}}(\mathbb{Z}^m)}.
```

The fraction is at most 1 by Lemma 2.

(c) We must average the exponential of a quadratic form in $c$. For a Gaussian $c$ the answer would be a determinant, so we make the coordinates of $c$ first independent and then Gaussian.

We have $V_c=c^T\Gamma c$, where $\Gamma$ is the symmetric matrix of multiplication by $\hat{g}/\hat{S}$, with eigenvalues $P_s(\zeta)$. A multiplication matrix has a constant diagonal, which here is $`\bar{P}_s`$ by the trace. So $`V_c=k\bar{P}_s+c^TOc`$, where $`O=\Gamma-\bar{P}_sI`$ has a zero diagonal.

Let $\tilde{c}$ have independent coordinates, equal to $0,1,-1$ with probabilities $1-p,p/2,p/2$. It has weight $k$ with probability $`p_{\mathrm{wt}}`$, and is then uniform on $\mathcal{C}$. Hence $`\mathrm{avg}_c\,e^{\lambda_{\gamma}c^TOc}\le p_{\mathrm{wt}}^{-1}\mathrm{E}\,e^{\lambda_{\gamma}\tilde{c}^TO\tilde{c}}`$.

For real $a$ and a standard normal $g$,

```math
\mathrm{E}\,e^{a\tilde{c}_i}=1+p\sum_{j\ge 1}\frac{a^{2j}}{(2j)!}\le e^{va^2/2}=\mathrm{E}\,e^{a\sqrt{v}g}.
```

The inequality holds term by term if $p\le v^j(2j-1)!!$. That is true for $j=1$ since $p\le\sqrt{p/3}\le v$, true for $j=2$ since $p\le 3v^2$, and persists since $v(2j+1)\ge 5v\ge 1$. Because $O$ has a zero diagonal, the exponent $`\lambda_{\gamma}x^TOx`$ is affine in each coordinate when the others are fixed. So we may replace $`\tilde{c}_i`$ by $\sqrt{v}g_i$, one coordinate at a time, without lowering the expectation. Finally, $`\mathrm{E}\,e^{\lambda_{\gamma}vg^TOg}=\det(I-2\lambda_{\gamma}vO)^{-1/2}`$ when that matrix is positive definite.

(d) As in Lemma 1(a), $`\bar{P}_s=\hat{g}_0/\hat{S}`$, $`|\hat{g}_u|\le\hat{g}_0`$, and $`P_s(\zeta)-\bar{P}_s\le\hat{E}_a/(2^{16}\hat{S})`$ at both roots $\zeta=e^{\pm\pi i(2a+1)/d}$. So $`\hat{X}_a/2^{256}`$ is a positive lower bound for the bracket of $\Delta(s)$ at both roots. Also $(1-y/2^{16})^{2^{16}}\le e^{-y}$ for $0\le y\le 2^{16}$, and rounding down preserves lower bounds. Hence the final $\hat{X}/2^{256}$ is at most $`C_{\gamma}M^{-\gamma}/(p_{\mathrm{wt}}\Delta(s))`$. ∎

### Hashing a Gaussian

The leftover hash lemma turns a bound on collisions into closeness to uniform. Over a field, two inputs that differ modulo $q$ would collide under $f$ with probability at most $q^{-n}$. Our $R_q$ is a product of two fields, so a difference may also vanish in just one of them. The next lemma accounts for these differences, and shows that a nonzero one has length at least $\sqrt{q}$.

**Lemma 4 (ring).** Write $q=a_1^2+a_2^2$ and $`\pi_{\pm}=a_1\pm a_2x^{d/2}`$. Then $`\Vert\pi_{\pm}u\Vert^2=q\Vert u\Vert^2`$, and for every $e\in R^{\ell}$,

```math
q^n\Pr_A[f(e)=0]-1\le\kappa(e):=q^{n/2}([e\in\pi_{+}R^{\ell}]+[e\in\pi_{-}R^{\ell}])+q^n[e\in qR^{\ell}].
```

*Proof.* Since $\zeta^{d/2}=\pm i$, we have $`|\pi_{\pm}(\zeta)|^2=q`$. This gives the norm, the index $q^{d/2}$ of $`\pi_{\pm}R`$, and $`\pi_{+}\pi_{-}=q`$. The order of $q\equiv 5\pmod 8$ modulo $2d$ is $d/2$. So $x^d+1$ has two irreducible factors modulo $q$, and $R_q$ is a product of two fields of size $q^{d/2}$. Its only ideals of that index are the kernels of the two projections. The ideals $`\pi_{\pm}R`$ contain $q$, and they differ, since otherwise they would contain the coprime integers $2a_1$ and $q$. So the two fields are $`R/\pi_{\pm}R`$, and $A$ has independent uniform images in them.

In one field, $q^{n/2}\Pr[f(e)=0]$ is 1 if $e_1\ne 0$, is $q^{n/2}$ if $e=0$, and is 0 otherwise. Multiply the two factors, and use $`\pi_{+}R\cap\pi_{-}R=qR`$. ∎

We need $t+f(r)$ to be nearly uniform on the grid, which is a tiny part of the whole space. This is what the offset $b$ is for. It makes each grid point a uniform point, so that on average the grid is as good as the whole.

**Lemma 5 (second moment).** Let $\nu\ge 0$ be a summable weight on $R^{\ell}$ that does not depend on $(A,b)$, let $t$ be any function of $A$, and put $X(u)=\sum_r\nu(r)[t+f(r)=u]$. Then

```math
\mathrm{E}_{A,b}\,\mathrm{avg}_{u\in b+T^n}(q^nX(u)-|\nu|)^2=\mathrm{E}_A\,\mathrm{avg}_{u\in R_q^{\ell_2}}(q^nX(u)-|\nu|)^2\le\sum_{r,r'}\nu(r)\nu(r')\kappa(r-r').
```

*Proof.* For each grid point $a\in T^n$, the sum $b+a$ is uniform and independent of $A$, which gives the equality. Since $`\mathrm{avg}_uq^nX(u)=|\nu|`$, the middle term is

```math
q^n\mathrm{E}_A\sum_uX(u)^2-|\nu|^2=\sum_{r,r'}\nu(r)\nu(r')\big(q^n\Pr_A[f(r-r')=0]-1\big).
```

Apply Lemma 4. ∎

It remains to evaluate this sum for a Gaussian. Its main term is $q^n$ times the Gaussian's collision probability, which is at most the $`\kappa_{\Lambda}`$ of the next lemma. Most collisions come from rare vectors that lie unusually near the center, at about half the typical squared distance. We can do better by setting such vectors aside, at the cost of their small probability.

**Lemma 6 (collisions and smoothing).** Let $`\Lambda_{\varsigma}\preceq\Lambda\preceq\lambda_0I`$ for a pair of widths $\varsigma$. Put $`P=D_{\Lambda,\mu}`$, $\mathcal{E}(r)=(r-\mu)^T\Lambda(r-\mu)$, $`\kappa_{\Lambda}=\bar{\eta}\det\Lambda^{1/2}(4\pi)^{-m/2}`$, and $`\Theta_a=\prod_{\iota}\vartheta(q^a/4\varsigma_{\iota}^2)^{m_{\iota}}`$ for $a=1,2$. Let $u\in[1/2,1]$. Then $`\Pr_P[\mathcal{E}<um]\le\bar{\eta}\psi(u)`$. If $0\le\nu\le P\cdot[\mathcal{E}\ge um]$, then

```math
\sum_{r,r'}\nu(r)\nu(r')\kappa(r-r')\le\kappa_{\Lambda}\big(q^n(\psi(2u)+\Theta_2-1)+2q^{n/2}\Theta_1\big).
```

If only $0\le\nu\le P$, the same holds with 1 in place of $\psi(2u)$.

*Proof.* With $1+a=1/u$, Markov's inequality and Lemma 2 give

```math
\Pr[\mathcal{E}<um]\le e^{aum/2}\frac{\rho_{\Lambda/u}(\mathbb{Z}^m-\mu)}{\rho_{\Lambda}(\mathbb{Z}^m-\mu)}\le\bar{\eta}e^{(1-u)m/2}u^{m/2}=\bar{\eta}\psi(u).
```

Next, group the pairs by their difference $e=r-r'$. The parallelogram identity $\mathcal{E}(r'+e)+\mathcal{E}(r')=2\mathcal{E}(r'+e/2)+e^T\Lambda e/2$ and Lemma 2 give

```math
\sum_{r'}P(r'+e)P(r')\le\kappa_{\Lambda}e^{-e^T\Lambda e/4}\le\kappa_{\Lambda}e^{-e^T\Lambda_{\varsigma}e/4}.
```

Summing over $`e=\pi_{\pm}u'`$, which scales each block's norm by $\sqrt{q}$, gives $`\kappa_{\Lambda}\Theta_1`$ for each sign. Summing over $e=qu'\ne 0$ gives $`\kappa_{\Lambda}(\Theta_2-1)`$. The term $e=0$ is at most $`\kappa_{\Lambda}`$. If we keep only $\mathcal{E}\ge um$, then with $1-a=1/(2u)$ that term is at most

```math
e^{-aum}\frac{\rho_{\Lambda/u}(\mathbb{Z}^m-\mu)}{\rho_{\Lambda}(\mathbb{Z}^m-\mu)^2}\le\kappa_{\Lambda}e^{-(2u-1)m/2}(2u)^{m/2},
```

which is $`\kappa_{\Lambda}\psi(2u)`$. ∎

The same estimate, applied to the nonce, shows that nonce commitments rarely collide and so are hard to guess.

**Lemma 7 (nonce commitments).** Let $\varepsilon_y^2$ be the last bound of Lemma 6 for $`\Lambda=\Lambda_{\varsigma}=\Lambda_{\sigma}`$, and put $`\chi(A)=K_0^n\sum_u\Pr_{y\gets D_{\sigma}}[f(y)=u]^2`$. Then $\mathrm{E}\chi\le\bar{\chi}:=(K_0/q)^n(1+\varepsilon_y^2)$. For all $A$ and $u_0$,

```math
\sum_w\Pr[\mathrm{hi}(f(y)+u_0)=w]^2\le\chi(A),
```

so every point mass of $\mathrm{hi}(f(y)+u_0)$ is at most $\sqrt{\chi(A)}$.

*Proof.* The first claim is Lemmas 5 and 6 with $`\nu=D_{\sigma}`$. The second is the Cauchy–Schwarz inequality on each fiber of hi. ∎

## E. Unlinkability

Rejection sampling hides $s$ up to the error $\bar{\delta}$ (Lemma 3). Three other things could betray the signer. The shifted key could be correlated with the responses in a way that depends on $t$ (Lemma 8). The attacker holds the whole table of $H$, so to it the challenges are not fresh (Lemma 9). And the tag could be biased by its note (Lemma 10).

### The key is masked

Start with ideal signatures, in which rejection sampling is perfect and challenges are fresh. The attacker then sees at most $rk$ and the *transcript* $`\xi=(c_a,Z_a)_{a\le\nu_0}`$, where $Z_a=z_a+c_ar$ and the pairs $`(c_a,z_a)\gets U(\mathcal{C})\times D_{\sigma}`$ are independent. Let $`\tilde{P}_t`$ be the distribution of $(rk,\xi)$ for $(r,rk)\gets\mathrm{Rand}(t)$. We compare it with a distribution $\mathsf{Q}$ that involves no key. In $\mathsf{Q}$, the value $rk$ is uniform on $b+T^n$ and, independently, $\xi$ is built from $`r\gets D_{\varrho}`$ conditioned on $\mathrm{ok}(r)=1$.

The comparison works because a Gaussian seen through Gaussian noise is still a Gaussian, only narrower. Each response adds $`k\sigma_{\iota}^{-2}`$, on average over directions, to the inverse variance $`\varrho_{\iota}^{-2}`$. So after $a\le 2$ responses, the collision probability of $`r\gets D_{\varrho}`$ is at most

```math
\kappa_a=\bar{\eta}\prod_{\iota}\Big(\frac{\varrho_{\iota}^{-2}+ak\sigma_{\iota}^{-2}}{4\pi}\Big)^{m_{\iota}/2}.
```

The surplus of entropy that we followed in the opening is $-\log_2q^n\kappa_a$. Take $\Theta_1$ and $\Theta_2$ of Lemma 6 for the widths $\varrho$, and for $u\in[1/2,1]$ put

```math
\varepsilon_0^2=\kappa_0(q^n\Theta_2+2q^{n/2}\Theta_1),\qquad\varepsilon_1^2=\kappa_{\nu_0}\big(q^n(\psi(2u)+\Theta_2-1)+2q^{n/2}\Theta_1\big).
```

The first measures how unevenly $f(r)$ is spread before any response. The second does so after all $\nu_0$ of them, with the vectors nearest the center set aside.

**Lemma 8 (the key is masked).** Let $t_0,\ldots,t_N$ be independent of $b$ given $A$. For every $u\in[1/2,1]$,

```math
\mathrm{E}\max_i\mathrm{TV}(\tilde{P}_{t_i},\mathsf{Q})\le\varepsilon_U:=\big(\bar{\eta}\psi(u)+\sqrt{N'}(\varepsilon_0+\varepsilon_1)\big)/p_{\mathrm{ok}}.
```

For all but a fraction $\phi$ of the pairs $(A,b)$, the expectation over the keys alone obeys the same bound with $2N'/\phi$ in place of $N'$.

We call $\varepsilon_U$ the *masking error*. The second claim is there because a chain picks its public parameters only once.

*Proof.* First let $`r\gets D_{\varrho}`$ without conditioning, and let $\pi(\xi)$ be the distribution of $\xi$. Given $\xi$, the randomizer has weight $`\rho_{\Lambda_{\varrho}}(r)\prod_a\rho_{\Lambda_{\sigma}}(Z_a-c_ar)`$. This is a Gaussian $`P_{\xi}=D_{\Lambda,\mu}`$ for some center $\mu$, where $\Lambda$ has the eigenvalues $`\varrho_{\iota}^{-2}+\sum_a|c_a(\zeta)|^2\sigma_{\iota}^{-2}`$, each $`\ell_{\iota}`$ times. Since $|c_a(\zeta)|\le k$, we have $`\Lambda_{\varrho}\preceq\Lambda\preceq\lambda_0I`$, so Lemma 6 applies. Since $`\mathrm{avg}_{\zeta}|c_a(\zeta)|^2=k`$, the inequality of arithmetic and geometric means gives $`\kappa_{\Lambda}\le\kappa_{\nu_0}`$.

Next we bring in the test and the grid, for one key $t=t_i$. Let $`\nu_{\xi}=P_{\xi}\cdot\mathrm{ok}`$, and let $`X_{\xi}`$ be the sum that Lemma 5 forms from it. For $rk\in b+T^n$, define the weights

```math
\alpha(rk,\xi)=\pi(\xi)\,q^nX_{\xi}(rk)/|T|^n,\qquad\alpha^{\circ}(rk,\xi)=\pi(\xi)\,|\nu_{\xi}|/|T|^n.
```

These are our two distributions before normalizing. By Lemma 1(b), $`\tilde{P}_t=\alpha/|\alpha|`$, while $`\mathsf{Q}=\alpha^{\circ}/p_{\mathrm{ok}}`$ and $`|\alpha^{\circ}|=p_{\mathrm{ok}}`$. Build $`X'_{\xi}`$, $\alpha'$ and $\alpha^{\prime\circ}$ in the same way from $`\nu'_{\xi}=\nu_{\xi}\cdot[\mathcal{E}\ge um]`$, which sets aside the vectors near the center. Passing through $`\alpha/p_{\mathrm{ok}}`$, and then using $\alpha\ge\alpha'$, we get

```math
\begin{aligned}p_{\mathrm{ok}}\mathrm{TV}(\tilde{P}_t,\mathsf{Q})&\le|(\alpha^{\circ}-\alpha)_{+}|+(|\alpha|-p_{\mathrm{ok}})_{+}\\&\le|\alpha^{\circ}-\alpha^{\prime\circ}|+\Vert\alpha^{\prime\circ}-\alpha'\Vert_1+\big|\,|\alpha|-p_{\mathrm{ok}}\big|.\end{aligned}
```

If $\alpha=0$, then Rand never stops. We count the distance as 1, and the bound still holds. Take the three terms in turn.

- The first is the mass set aside. It involves no key, and is at most $\bar{\eta}\psi(u)$ by Lemma 6.
- The second is the unevenness of $f(r)$. By Jensen's inequality its square is at most $`Y_i=\sum_{\xi}\pi(\xi)\,\mathrm{avg}_{rk}(q^nX'_{\xi}(rk)-|\nu'_{\xi}|)^2`$. Fixing the randomness that produces $t_i$ from $A$, Lemmas 5 and 6 give $\mathrm{E}Y_i\le\varepsilon_1^2$.
- The third is the error in normalizing. We have $`|\alpha|=\mathrm{avg}_{rk}\,q^nX(rk)`$ for the weight $`D_{\varrho}\cdot\mathrm{ok}`$, so by the same lemmas its square has expectation at most $\varepsilon_0^2$.

For the maximum over keys use $\mathrm{E}\max_i\sqrt{Y_i}\le(\sum_i\mathrm{E}Y_i)^{1/2}$, and likewise for the third term. For the last claim, average each of these two sums of squares over the keys, and apply Markov's inequality over $(A,b)$ with the factor $2/\phi$. ∎

### A known table of challenges

A real challenge is $H(w,j)$, and the attacker picks its message, and so the slice $j$, after reading all of $H$. Could it find a slice in which one key signs differently from another? The probabilities that matter are sums over nonce commitments $w$, with an independent challenge for each. In our sets, Lemma 7 spreads the weight over vastly more values of $w$ than there are slices. So such a sum stays near its mean in every slice at once.

**Lemma 9 (oracle concentration).** Fix $A$. Call a weight $a\ge 0$ on $`\mathbb{Z}_J^n\times\mathcal{C}`$ *$`\omega`$-spread* if $(\sum_wa(w,c)^2)^{1/2}\le\omega\sqrt{\chi}/|\mathcal{C}|$ for all $c$. Put $S_j(a)=|\mathcal{C}|\sum_wa(w,H(w,j))$. If $a$ is $\omega$-spread and independent of $H$, then

```math
\mathrm{E}_H\max_j(S_j(a)-|a|)^2\le N_J\omega^2\chi.
```

*Proof.* For fixed $j$ the terms are independent. Their sum has mean $|a|$, and variance at most $`\sum_w\mathrm{avg}_c|\mathcal{C}|^2a(w,c)^2\le\omega^2\chi`$. Sum over $j$. ∎

### The tag

**Lemma 10 (tag).** Put $`\varepsilon_{\mathrm{tag}}=\max_{\mathrm{type},cm}\mathrm{TV}(G(\theta,\mathrm{type},cm),U)`$, which is a property of $G$. For a random function $G$ and $\theta$ of $\lambda+272$ bits, $`\mathrm{E}\varepsilon_{\mathrm{tag}}\le 2^{-137}+2^{-260}`$.

*Proof.* Let $\Theta=2^{\lambda+272}$. For one pair $(\mathrm{type},cm)$, the frequency of each output has mean $2^{-\lambda}$ and variance below $2^{-\lambda}/\Theta$. So the mean distance is at most $\frac{1}{2}2^{\lambda}(2^{-\lambda}/\Theta)^{1/2}=2^{-137}$.

Changing one of the $\Theta$ values moves the distance by at most $1/\Theta$. By the bounded-differences inequality, its deviation from the mean is sub-Gaussian with variance proxy $1/(4\Theta)$. There are $2^{\lambda+1}$ pairs, and the expected maximum of their deviations is at most $`((\lambda+1)\ln 2/(2\Theta))^{1/2}<2^{-260}`$. ∎

An iterated hash is not a random function for this purpose. If its last call saw $\theta$ only through a $\lambda$-bit chaining value, the tag would have a constant bias. So $\theta$ is absorbed last and fills the last block, and we assume that this suffices for the hash in use. Likewise, the term $\varepsilon_F$ below needs $F$ to carry at least 512 bits of state from the salt to its output. The terms in $\bar{\chi}$ treat $H$ as ideal on all of $w$, and [the page on list rejection](list-rejection-signature.md) shows what a finite state costs its similar bounds.

### The theorem

The bound has four terms for each action: the rejection error, the masking error, the bias of the tag, and a term $\varepsilon_H$ for the known table and the cap on trials. In our sets $`\varepsilon_H<2^{-188}`$, for up to $2^{64}$ signers.

**Theorem 1 (unlinkability).** Let $`\bar{p}_0=(1-\bar{\delta})/M`$ and

```math
\varepsilon_H=(1+|\mathcal{C}|)(1+\bar{p}_0^{-1}+L)N'\sqrt{N_J\bar{\chi}}+\nu_0(1-\bar{p}_0)^L.
```

- (a) In the true-randomness game, the advantage is at most $`2q_c(\nu_0\bar{\delta}+\varepsilon_U+\varepsilon_{\mathrm{tag}}+\varepsilon_H)`$.
- (b) For all but a fraction $\phi+2^{-100}$ of the pairs $(A,b)$, the same holds for the fixed pair, with $2N'/\phi$ for $N'$ in $\varepsilon_U$ and $2^{100}\bar{\chi}$ for $\bar{\chi}$.
- (c) The real game adds $`\varepsilon_F=4q_F\sqrt{3q_c}\,2^{-256}+9q_c^2\,2^{-512}`$ to both bounds.

The idea is that a real signature is one made with a fresh challenge, and kept only if that challenge happens to agree with $H$. This check reads only public values, so it is the same for every signer. It keeps a fraction $1/|\mathcal{C}|$ of the transcripts, and so might magnify a small distance between two signers $|\mathcal{C}|$ times. Lemma 9 shows that it does not.

Part (c) uses the *one-way-to-hiding lemma* of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3). Let two oracles $\Phi$ and $\Phi'$ agree outside a set $S$. An algorithm with input $\mathsf{z}$ and $Q'$ quantum queries tells them apart with advantage at most $2Q'\sqrt{p_g}$, where $p_g$ is the probability that a random query of the run with $\Phi'$, when measured, lies in $S$.

*Proof.* (a) Switch the actions from bit 0 to bit 1, one at a time. In one switch, fix $A$, $b$, $H$, the keys and all randomness except that of this action. The choices $(i_0,cm_0)$ and $(i_1,cm_1)$ are then fixed. Since $\theta$ is used only in the tag, we can replace $\tau$ by a uniform digest on both sides, at cost $`2\varepsilon_{\mathrm{tag}}`$, and fix it.

Give the attacker $v=(rk,\xi)$, which determines the signatures by Lemma 1(c). The slices are now functions $j_1(rk)$ and $j_2(rk,c_1,Z_1)$. We bound the expectation of the maximum over the index $i$ and over all such functions. Terms that come from Lemma 9 are summed over $i$, which gives the factor $N'$. Write $\mathcal{R}=\sqrt{N_J\bar{\chi}}$, so that $\mathrm{E}\sqrt{N_J\chi}\le\mathcal{R}$. We begin with one signature.

*The acceptance rate hardly depends on the slice.* In slice $j$ it is $`p_j=\sum_yD_{\sigma}(y)\,\mathrm{acc}(y,H(\mathrm{hi}(f(y)),j))`$. This equals $S_j(a)$ for the weight

```math
a(w,c)=|\mathcal{C}|^{-1}\sum_{y:\,\mathrm{hi}(f(y))=w}D_{\sigma}(y)\,\mathrm{acc}(y,c),
```

which is 1-spread by Lemma 7, and has mass $`\bar{p}\ge\bar{p}_0`$ by Lemma 3. So $\mathrm{E}\max_j|p_j-\bar{p}|\le\mathcal{R}$. We remove the cap $L$, which costs $`\max_j(1-p_j)^L\le(1-\bar{p}_0)^L+L\max_j|p_j-\bar{p}|`$ in TV.

*The real distribution is the fresh one, checked.* Let $P$ be the distribution of $v$ when $(c,z)$ comes from one accepted trial with a fresh challenge. By Lemma 3, $`\mathrm{TV}(P,\mathsf{Q})\le\bar{\delta}+\mathrm{TV}(\tilde{P}_t,\mathsf{Q})`$. The check, rescaled, is

```math
I(v)=|\mathcal{C}|\,\big[H(\mathrm{hi}(f(Z)-c\,rk),j_1(rk))=c\big].
```

The uncapped loop outputs $(y,c)$ with probability $`D_{\sigma}(y)\,\mathrm{acc}(y,c)\,[H(\mathrm{hi}(f(y)),j)=c]/p_j`$, and $P$ gives it $`D_{\sigma}(y)\,\mathrm{acc}(y,c)/(|\mathcal{C}|\bar{p})`$. So by Lemma 1(c) the real distribution is $`\mathrm{Real}=PI\bar{p}/p_{j_1}`$, or $\bot$ where $`p_{j_1}=0`$. Hence $\Vert\mathrm{Real}-PI\Vert_1\le\max_j|p_j/\bar{p}-1|$.

*The check does not magnify the distance.* For each $rk$, push $|P-\mathsf{Q}|(rk,\cdot)$ forward to a weight $`a_{rk}`$ on pairs $(w,c)$, with $`w=\mathrm{hi}(f(Z)-c\,rk)`$. Then $`\Vert PI-\mathsf{Q}I\Vert_1=\sum_{rk}S_{j_1(rk)}(a_{rk})`$. To see that $`a_{rk}`$ is spread, use $|P-\mathsf{Q}|\le P+\mathsf{Q}$. The push-forward of $P(rk,\cdot)$ is $P(rk)a/\bar{p}$, so it is $P(rk)/\bar{p}$-spread. That of $\mathsf{Q}(rk,\cdot)$ is, for each $c$, $\mathsf{Q}(rk)/|\mathcal{C}|$ times a mixture over $r$ of distributions of $\mathrm{hi}(f(z)+u_0)$. So it is $\mathsf{Q}(rk)$-spread, by Lemma 7 and the triangle inequality. By Lemma 9, $\Vert PI-\mathsf{Q}I\Vert_1$ is therefore at most $2\mathrm{TV}(P,\mathsf{Q})$ plus a term of expectation at most $(1+1/\bar{p})\mathcal{R}$.

The measure $\mathsf{Q}I$ is the same for both bits. So the distance between the two real distributions is at most the sum, over both sides, of $\frac{1}{2}\Vert\mathrm{Real}-\mathsf{Q}I\Vert_1$. Each side is at most $`\bar{\delta}+\max_i\mathrm{TV}(\tilde{P}_{t_i},\mathsf{Q})`$, plus terms of expectation at most $`(\frac{1}{2}+1/\bar{p}_0)N'\mathcal{R}`$. Lemma 8 applies, because the keys are independent of $b$. For index 0 we have $\delta=0$ and $p_j=1$.

*Two signatures.* Now $P$ uses two independent accepted trials, so $`\mathrm{TV}(P,\tilde{P}_t)\le 2\bar{\delta}`$. There are two checks, and $`\mathrm{Real}=PI_1I_2\bar{p}^2/(p_{j_1}p_{j_2})`$. Removing the two normalizing factors in turn costs $(1+|\mathcal{C}|)\max_j|p_j/\bar{p}-1|$. Indeed, given $(r,c_1,Z_1)$, the second signature has mass 1 with its factor and $`p_{j_2}/\bar{p}`$ without it, and $I_1\le|\mathcal{C}|$.

In $\sum|P-\mathsf{Q}|I_1I_2$, apply Lemma 9 first to the second signature, for each fixed $v_1=(rk,c_1,Z_1)$. Its weight is $(P(v_1)/\bar{p}+\mathsf{Q}(v_1))$-spread for the same reasons as before, and on the deviation we bound $I_1\le|\mathcal{C}|$. Then apply the lemma to the first signature, whose weight is at most $P(v_1)+\mathsf{Q}(v_1)$. The terms in $\mathcal{R}$ grow by the factor $1+|\mathcal{C}|$, and the cap is paid twice.

(b) The proof of (a) averages over $(A,b)$ only in Lemma 8 and in $\mathrm{E}\chi\le\bar{\chi}$. Use the last claim of Lemma 8, and Markov's inequality for $\chi$.

(c) The derived randomness looks true unless the attacker queries one of the host's salts. Fix the bit, and draw the salts first. There are at most $3q_c$ of them, one for each run of Rand and one for each signature, and they collide with probability at most $`\frac{9}{2}q_c^2\,2^{-512}`$. Let $S$ be the set of inputs whose salt field holds one of them. The inputs that derive keys have no salt field.

Take independent random functions $F_0$ and $F_a$, one for each salt $a$. Let $\Phi$ answer from $F_a$, with the salt removed, on inputs that carry $a$, and from $F_0$ elsewhere. Let $\Phi'=F_0$. The challenger reads the keys from $F_0$ and its randomness from the $F_a$. All of this is the input $\mathsf{z}$, which does not contain the salts.

With $\Phi$ this is the real game. With $\Phi'$ the randomness is true, the keys are independent, and $F_0$ can be sampled given the keys, so (a) and (b) apply. That run is independent of the salts, so $p_g\le 3q_c2^{-512}$. Add the costs for both bits. ∎

We leave a third signature under one $rk$ open. Each response uses up more of the entropy, but one could still ask whether $f(r)$ looks uniform to an efficient attacker who sees noisy multiples of $r$. [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623) study questions of that kind under the name Hint-MLWE.

## F. Unforgeability

Both forgery theorems follow the usual route for Fiat–Shamir signatures. We sign without the secret by programming $H$, replace the key by a uniform one, and read a forgery as a solution of SelfTargetMSIS.

Programming an oracle that takes quantum queries needs the *reprogramming lemma* of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) (their Theorem 1). Suppose that we reprogram $R_0$ times with fresh uniform values, at points drawn from adaptively chosen distributions whose point masses are at most $`p_{\mathrm{max}}`$. Then an attacker with $Q$ queries notices with advantage at most $`\frac{3}{2}R_0\sqrt{Qp_{\mathrm{max}}}`$.

### Signing without the secret

A simulated signature differs from a real one by the rejection error $\bar{\delta}$. Adding that error for each signature would be costly: in set I, $2^{64}$ signatures would add $1/4$ to the forger's probability. But no outcome is much more likely from the real signer than from the simulator, so we can pay with a factor instead. The same signatures then cost 0.4 bit.

The simulator $\mathrm{Sim}(t,j)$ first draws a number $l$ of rejections, as if each trial succeeded with probability $`\bar{p}_0=(1-\bar{\delta})/M`$. If $l\ge L$ it returns $\bot$. Otherwise it draws $`(c,z)\gets U(\mathcal{C})\times D_{\sigma}`$, programs $H(\mathrm{hi}(f(z)-ct),j):=c$, and returns $(l,c,z)$.

**Lemma 11 (signing simulator).** Consider a game that runs $q_s$ signing loops, with independent true randomness, under one filtered key $s$ that is independent of $H$. Let $Q\ge q_sL$ bound the total number of queries to $H$, and put $`\varepsilon_{\mathrm{prog}}=8Q^{3/2}\bar{\chi}^{1/4}`$. For every event $W$ computed in the game,

```math
\Pr[W]\le\varepsilon_{\mathrm{prog}}+(1-\bar{\delta})^{-q_s}\Pr[W\text{ with Sim}].
```

*Proof.* The difficulty is that rejected trials also read $H$. We program every trial, and then undo the rejected ones.

*Step 1.* Reprogram $H$ at $(\mathrm{hi}(f(y)),j)$ in every trial. For fixed $A$ the point masses are at most $\sqrt{\chi}$, by Lemma 7. The reprogramming lemma's distinguisher is unbounded, so it can sample $y$ given the point. The cost is $`\frac{3}{2}q_sL\sqrt{Q}\,\mathrm{E}\chi^{1/4}\le\frac{3}{2}Q^{3/2}\bar{\chi}^{1/4}`$.

*Step 2.* The trials, each a nonce, a challenge and a decision, are now independent of the history. So we draw all $q_sL$ of them first. Let $\Phi(w)$ list the positions and challenges of the rejected trials with $\mathrm{hi}(f(y))=w$, and let $\Phi'$ be always empty. Let $\mathsf{z}$ hold $A$, $b$, the keys, the unprogrammed oracle, the pattern of decisions and the accepted trials. Two calls to $\Phi$ answer a query $(w,j)$: we return the challenge of the latest executed trial with this $w$ and slice $j$, or else the unprogrammed value.

With $\Phi'$, rejected trials are not programmed, and the run depends only on $\mathsf{z}$. Given $\mathsf{z}$, the distribution of a rejected $y$ is at most $`D_{\sigma}/(1-\bar{p})\le 2D_{\sigma}`$, since $\bar{p}\le 1/M\le 1/2$. So $`p_g\le 2q_sL\,\mathrm{E}\sqrt{\chi}`$ in the one-way-to-hiding lemma, and the cost is $`4Q\sqrt{2q_sL}\,\bar{\chi}^{1/4}\le 6Q^{3/2}\bar{\chi}^{1/4}`$.

*Step 3.* A loop is now a draw of $(l,c,z)$ or $\bot$, followed by the same programming as in Sim, by Lemma 1(c). By Lemma 3(a), the probability of $(l,c,z)$ is at most $`(1-\bar{p})^lD_{\sigma}(z)/(M|\mathcal{C}|)`$, and that of $\bot$ is $(1-\bar{p})^L$. Sim gives them $`(1-\bar{p}_0)^l\bar{p}_0D_{\sigma}(z)/|\mathcal{C}|`$ and $`(1-\bar{p}_0)^L`$. Since $`\bar{p}\ge\bar{p}_0`$ and $`1/M=\bar{p}_0/(1-\bar{\delta})`$, each real probability is at most $(1-\bar{\delta})^{-1}$ times the simulated one. The probability of $W$ is the average of a nonnegative function of the $q_s$ independent draws, so the factors multiply. ∎

### The host cannot steal

The host's freedom to choose $r$ costs us only a larger norm, $\beta$ in place of $B$. The reduction reads $r$ from the witness, and shifts the forgery back to $t$.

**Theorem 2 (unforgeability against the host).** With $Q=q_H+q_tL+1$ in $`\varepsilon_{\mathrm{prog}}`$, the host wins with probability at most

```math
\varepsilon_{\mathrm{prf}}+\varepsilon_{\mathrm{cr}}+N\Big(\varepsilon_{\mathrm{prog}}+(1-\bar{\delta})^{-q_s}p_K^{-1}\big(\varepsilon_{\mathrm{LWE}}+\varepsilon_{\mathrm{ST}}(\beta)\big)\Big).
```

If $\mathrm{rnd}$ is fresh and uniform, then this bound plus $`q_t^2\,2^{-257}`$ holds even when different implementations share one $ver$.

*Proof.* Sign is deterministic in $(i,ver,\mathrm{salt},\mathrm{rnd},j)$, so we answer repeated calls from a cache. With fresh $\mathrm{rnd}$ we need no cache, since no tuple repeats except with probability $`q_t^2\,2^{-257}`$. Replace $F$ by random functions, at cost $`\varepsilon_{\mathrm{prf}}`$. Since $pid$ and $id$ are among its inputs, the keys and the randomness of distinct tuples are now independent.

Next we show that a winner uses a slice in which key $i$ never signed. Unless a collision of $\mathrm{Cm}$ or $H_k$ appears, a win has $`t^{*}=t_i`$, in the parameter set of key $i$. (With several sets, take the largest of their brackets in the bound.) Suppose that $`(\tau^{*},\mathsf{m}^{*})`$ occurs in a slice in which key $i$ signed for a note $cm$. Then $`cm\ne cm^{*}`$, because $`(i,cm^{*},\mathsf{m}^{*})`$ is not recorded, and we have a collision of $G$.

So it remains to bound $\sum_i\Pr[W_i]$, where $W_i$ is the event that Verify accepts, $`rk^{*}=t_i+f(r^{*})`$, $`\mathrm{ok}(r^{*})=1`$, and $`(\tau^{*},\mathsf{m}^{*})`$ is new for key $i$. Fix $i$, run the other keys honestly, and apply Lemma 11, computing each reply from $(l,c,z)$ and $t_i$. Now $s_i$ enters only through $t_i$. Dropping the key filter multiplies the bound by $1/p_K$, and replacing $t_i$ by a uniform $t^{\circ}$ adds $`\varepsilon_{\mathrm{LWE}}`$.

Finally, let the unprogrammed oracle be $H(w,j)=H'(\mathrm{rep}(w),j)$, which is uniform because rep is injective. Under $W_i$ the slice $`j^{*}`$ was never programmed. So Lemma 1(d) gives $`H'(f(x)-c^{*}t^{\circ},j^{*})=c^{*}`$ with $\Vert x\Vert\le\beta$. ∎

The proof still applies if the host may ask for seeds at any time, and must win against a key whose seed it has not seen. Set the collisions aside, and take the union bound over $i$ first. Then replace $F$ only under the seed of key $i$, and stop if that seed is asked for. The term $`\varepsilon_{\mathrm{prf}}`$ becomes $N$ times the advantage for one seed.

The reductions to Module-LWE and SelfTargetMSIS do more than run the host. They sign honestly for the other keys, in at most $q_tL$ trials, and cache up to $q_t$ replies. They also answer each quantum query from a table of up to $q_s$ programmed points. This takes a memory of that size that can be read in superposition, or else about $q_Hq_s$ steps in all. For $q_s=2^{64}$ that is $2^{128}$ steps at $q_H=2^{64}$, and $2^{192}$ at $q_H=2^{128}$. The second figure exceeds the classical [core-SVP cost](../../code/keys/shift-after-sign-signature/sizes.py) of SelfTargetMSIS in set III, which is $2^{186}$. At that many queries the bound is of use only with such a memory. In Theorem 3 the table has at most $\nu_0$ points.

Signing honestly would also cost the solver of SelfTargetMSIS about $M$ classical queries to $H'$ per call, but these can be avoided. In the game of Theorem 2 as stated, where no seed is revealed, Step 1 of Lemma 11 can program the trials of every key with $t\ne t_i$ as well, which $Q$ already covers. Barring a collision of $G$, $\mathrm{Cm}$ or $H_k$, such a key never signs in the slice $`j^{*}`$. The table then has about $Mq_t$ points. In Theorem 3 the reduction fixes $rk$ before the game starts, so it passes to $H'$ only the slices with that $\rho$, and answers the others from an oracle of its own. Another action reads those slices only if its shifted key has the same digest. So the counts of queries in Section H are the attacker's.

The proof allows any $\rho$, salt and valid $`r^{*}`$, so the theorem does not need the device to recompute $rk$. The device can also check the transaction's other actions. Since $\mathsf{m}$ covers all tags, a tag that the host opens to the device opens to the same note and type in the proof, or else $G$ collides.

The game shows the host the number of trials, but no other side channel. Nor does it allow faults, such as those of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355), which make one nonce meet two challenges.

For classical attackers, forking reduces SelfTargetMSIS to Module-SIS. As usual, this doubles the norm and loses a square root (Section H).

**Corollary (classical oracle).** Let a solver for SelfTargetMSIS make $Q$ classical queries, counting the one that checks its answer. Let $\varepsilon'$ be the Module-SIS advantage, for the matrix $(A,-t^{\circ})$ at norm $2\sqrt{\beta^2+k}$, of a reduction that runs the solver twice. Then $`\varepsilon_{\mathrm{ST}}(\beta)\le Q/|\mathcal{C}|+\sqrt{Q\varepsilon'}`$.

*Proof.* The general forking lemma of [Bellare and Neven](https://doi.org/10.1145/1180405.1180453) (CCS 2006) gives two solutions $(x,c)$ and $(x',c')$ at one point of the oracle, with $c\ne c'$, with probability at least $`\varepsilon_{\mathrm{ST}}(\varepsilon_{\mathrm{ST}}/Q-1/|\mathcal{C}|)`$. Then $(x-x',c-c')\ne 0$ satisfies $f(x-x')-(c-c')t^{\circ}=0$. Solve the quadratic inequality. ∎

### Third parties cannot sign

The secret behind $rk$ is $s+r$, and someone who holds the seed knows only $s$. If $rk$ is uniform on the grid, then forging under it is SelfTargetMSIS again. Here the offset $b$ helps a second time, since it lets the reduction plant a uniform target on the grid.

We could pass to a uniform $rk$ by adding $\varepsilon_U$. But a forgery bound can afford a constant factor, and in return $\varepsilon_0$ and $\varepsilon_1$ enter squared. For $2^{30}$ keys in set II, on average over $(A,b)$, the added term falls from $2^{-140}$ to $2^{-241}$.

**Theorem 3 (third-party forgery).** Take $Q=q_H+\nu_0(q_c+N')L+1$ in $`\varepsilon_{\mathrm{prog}}`$, let $u\in[1/2,1]$, and put

```math
\varepsilon_3=N'\Big(\frac{2\bar{\eta}\psi(u)}{p_{\mathrm{ok}}}+\frac{\varepsilon_1^2}{2p_{\mathrm{ok}}}+\frac{4\varepsilon_0^2}{p_{\mathrm{ok}}^2}\Big).
```

In the true-randomness game, a third party wins with probability at most

```math
q_c\Big(\varepsilon_{\mathrm{prog}}+(1-\bar{\delta})^{-\nu_0}\Big(\varepsilon_3+\frac{4}{p_{\mathrm{ok}}}\big(\varepsilon_{\mathrm{ST}}(B)+\varepsilon_{\mathrm{SIS}}(2B)\big)\Big)\Big).
```

The real game adds $\varepsilon_F/2$. The Module-SIS term is needed only for case (b), a new signature on a message already signed. For wins under the $rk$ of an output, take $N'=1$ in $\varepsilon_3$.

*Proof.* Pass to true randomness as in Theorem 1(c). Take a union bound over the attacked action, run all the others honestly, and apply Lemma 11 to its $\nu_0$ loops. Its key is chosen adaptively, so Step 2 draws $\nu_0L$ trials for every key, which $Q$ covers, while Step 3 concerns just $\nu_0$ draws made after the choice. An output needs only Step 1. Draw the pairs $(c_a,z_a)$ when $rk$ is made. The game, programmed points included, now uses $r$ only through $`(rk,\xi)\gets\tilde{P}_{t_i}=\alpha_i/|\alpha_i|`$. The notation is that of Lemma 8's proof, with a subscript for the key.

*Passing to a uniform key.* Fix the history, and let $\mathsf{w}(rk,\xi)\in[0,1]$ be the probability of a win. Write $\alpha(\mathsf{w})$ for its sum under a weight $\alpha$. By Chebyshev's inequality, $`|\alpha_i|\ge p_{\mathrm{ok}}/2`$ for all $i$, except with probability $`4N'\varepsilon_0^2/p_{\mathrm{ok}}^2`$. Then $`\tilde{P}_{t_i}(\mathsf{w})\le 2\alpha_i(\mathsf{w})/p_{\mathrm{ok}}`$.

Let $\mathsf{Q}'=\pi(\xi)/|T|^n$, which is $\mathsf{Q}$ without the test ok, so that $\alpha^{\prime\circ}\le\mathsf{Q}'$. The Cauchy–Schwarz inequality and $\mathsf{w}^2\le\mathsf{w}$ give

```math
\sum|\alpha'_i-\alpha^{\prime\circ}|\,\mathsf{w}\le\sqrt{Y_i\mathsf{Q}'(\mathsf{w})}\le\mathsf{Q}'(\mathsf{w})+Y_i/4.
```

Hence, whichever key is chosen, $`\alpha_i(\mathsf{w})\le 2\mathsf{Q}'(\mathsf{w})+\sum_{i'}(Y_{i'}/4+|\alpha_{i'}-\alpha'_{i'}|)`$. This holds for every history, and the sum depends only on $A$, $b$ and the keys, so we can take its expectation over them. We have $`\mathrm{E}Y_{i'}\le\varepsilon_1^2`$, and averaging over $b$ gives $`\mathrm{E}|\alpha_{i'}-\alpha'_{i'}|=\sum_{\xi}\pi(\xi)|\nu_{\xi}-\nu'_{\xi}|\le\bar{\eta}\psi(u)`$. This accounts for $\varepsilon_3$, and it remains to bound $`\mathrm{E}\,\mathsf{Q}'(\mathsf{w})`$.

*Planting the target.* Under $\mathsf{Q}'$, the point $rk-b$ is uniform on $T^n$ and independent of the history. So the reduction draws $a\in T^n$ first, and sets $b=t^{\circ}-a$ and $rk=t^{\circ}$, which leaves the joint distribution unchanged. A forgery at an unprogrammed point is a solution of norm at most $B$, by the argument of Lemma 1(d) with $r=0$.

A programmed point can be used only in case (b). Let $\Sigma=(c,z',h)$ be the last signature programmed there, so that $`w^{*}=w`$ and $`c^{*}=c`$. If $`z^{\prime*}=z'`$, then $`h^{*}=h`$ and so $`\Sigma^{*}=\Sigma`$, byte for byte, since Verify re-encodes. In a win, then, $`(z^{\prime*}-z',e^{\prime*}-e')`$ is a nonzero vector in the kernel of $f$, of norm at most $2B$. ∎

### Samplers of finite precision

So far every draw has been exact. A real sampler may cut off the tails, as long as it makes no outcome much more likely than it should be. We call it an *$`\eta_s`$-sampler* for $P$ if its distribution satisfies $\tilde{P}\le P/(1-\eta_s)$ at every point. The lemma counts one draw for each coordinate, and so also covers a sampler that draws a whole vector at once.

**Lemma 12 (finite samplers).** Let every coordinate and every decision to accept, in Sign and in Rand, use an $\eta_s$-sampler, and let Rand output $\bot$ after $L_R$ passes, which ends the action. Put $`p_{\mathcal{N}}=(\mathrm{avg}_a\mathcal{N}(a)/\mathcal{N}_{\mathrm{max}})^n`$ and $n_s=(L_R+\nu_0L)(m+1)$, which bounds the draws of one action.

- (a) The bracket after $N$ in Theorem 2 is multiplied by $(1-\eta_s)^{-q_sL(m+1)}$, and the bracket after $q_c$ in Theorem 3 by $(1-\eta_s)^{-n_s}$.
- (b) In Theorem 1, $\varepsilon_H$ grows by $`n_s\eta_s+e^{-L_Rp_{\mathrm{ok}}p_{\mathcal{N}}/2}+4N'\varepsilon_0^2/p_{\mathrm{ok}}^2`$, with $2N'/\phi$ for $N'$ in Theorem 1(b).
- (c) Integer weights $\mathsf{n}(x)\le 2^{\kappa}P(x)$ whose sum is at least $2^{\kappa}(1-\eta_s)$ give an $\eta_s$-sampler: draw $\kappa$ random bits, and draw again unless they fall below the sum.

*Proof.* Write $P=(1-\eta_s)\tilde{P}+\eta_sP'$ for a distribution $P'$. An exact draw can then begin with an independent choice, which selects $\tilde{P}$ with probability $1-\eta_s$. Make these choices in advance for all $n'$ possible draws. Given that they all select $\tilde{P}$, the exact game is the implemented game. So every event's exact probability is at least $(1-\eta_s)^{n'}$ times its implemented probability, and the two games are within TV $n'\eta_s$.

For (a), we replace only the draws of key $i$, or of the attacked action, and the cap on Rand only removes mass from $`\tilde{P}_t`$. For (b), one pass of Rand succeeds with probability $`|\alpha_i|p_{\mathcal{N}}`$, because $`\mathrm{avg}_a\mathcal{N}(a)=(|T|/q)\sum_{x\in\mathbb{Z}}e^{-x^2/2\varrho_2^2}`$. Use $`|\alpha_i|\ge p_{\mathrm{ok}}/2`$ as in Theorem 3. In (c), the distribution is $\mathsf{n}(x)/\sum\mathsf{n}$. ∎

## G. A threshold variant needs device state

With curves, [several holders can share control of funds](../../goals.md#r12), because their responses add up to one signature. Ours add up too. The natural variant sums the keys of a set of signers, and hides the policy under $ak$ in a Merkle tree of such sums, as [Maxwell, Poelstra, Seurin and Wuille](https://eprint.iacr.org/2018/068) describe for Schnorr keys. All signers must accept the same trial, so they run $K$ trials side by side, in three rounds.

1. Each device commits to $K$ values $`f(y_{\kappa})`$.
2. After receiving its peers' commitments, it opens its own.
3. For each trial $\kappa$ it answers $`z_{\kappa}=y_{\kappa}+c_{\kappa}s`$ or $\bot$, where $`c_{\kappa}`$ hashes the high part of the sum of that trial's opened values.

A lone signer withstands a rollback, since its nonce stream takes as input everything else that enters the challenge. In the threshold setting, the peers' values arrive once the nonces are already fixed. A device that responded twice would use one nonce with two challenges, and the difference between its two responses would expose $s$. The device therefore has to retain its nonces from one round to the next and respond only once. The paper just cited gives the same warning for Schnorr multisignatures. We do not prove the variant secure, but we can show that rejection sampling does not prevent this attack.

**Proposition 4 (rollback).** In the variant above, let one trial accept with probability $\bar{p}$ under a fresh challenge, and let $H$ be a random oracle. Suppose that a coordinator plays the peers, and can run rounds 2 and 3 twice from one state of round 1, by rollback or because the nonces are derived from the seed and the input of round 1. Then it learns $s$ with probability at least

```math
1-(1-\bar{p}^2+1/|\mathcal{C}|)^K-2K^2(K_0/q)^n.
```

*Proof.* The coordinator opens independent uniform values for the peers in both runs. The $2K$ points at which $H$ is read are distinct except with probability $2K^2(K_0/q)^n$, and then the challenges are independent and uniform. Given $`y_{\kappa}`$ and any randomness that the two runs share, let $a$ be the probability that one run accepts trial $\kappa$. Both accept with probability $a^2$, and $\mathrm{E}a=\bar{p}$, so overall they do with probability at least $\bar{p}^2$. If their challenges $c$ and $\tilde{c}$ differ, the responses give $z-\tilde{z}=(c-\tilde{c})s$. This determines $s$, since $R$ is a domain. The first block suffices, as $t$ then gives the second. ∎

For example, $\bar{p}=1/4$ and $K=48$ give 0.955. That is about the rate at which two honest signers both accept some trial, so the trials that make signing reliable make the attack reliable too.

In addition, the variant locks the set of signers into $rk$ before proving, a step that [Gouvêa and Komlo's rerandomized FROST](https://eprint.iacr.org/2024/436) recommends but does not require. A stateless alternative is to publish one pair $(rk,\Sigma)$ per signer, in the way [the either-order signing page](either-order-signing.md) handles other keys. This multiplies the size, and its security with these keys is open.

## H. Parameters and costs

We chose the three sets for few bytes, subject to $\beta\le q/2$, to targets for $\bar{\delta}$ and $\varepsilon_U$, and to BKZ block sizes at least those of ML-DSA-65 for the two lattice problems of Theorem 2.

| | Set I | Set II | Set III |
| --- | --- | --- | --- |
| Degree $d$; ranks $\ell_1,\ell_2$ | 128; 9, 7 | 128; 9, 8 | 256; 5, 4 |
| Modulus $q$ | 319733 | 288733 | 464413 |
| Challenge weight $k$; $\log_2\vert\mathcal{C}\vert$ | 31; 129.6 | 31; 129.6 | 60; 257.0 |
| Digest bits $\lambda$ | 256 | 256 | 384 |
| Nonce widths $\sigma_1,\sigma_2$ | 793, 913 | 1201, 1431 | 1659, 2213 |
| Randomizer widths $\varrho_1,\varrho_2$ | 67, 121 | 133, 193 | 86, 214 |
| Grid points $J_T$; high parts $J$ | 1552; 102 | 891; 70 | 1290; 56 |
| Rejection parameters $M,\gamma$ | 18, 30 | 16, 58 | 16, 60 |
| Norms $B,B_s,\beta$ | 57750, 5415, 87900 | 91550, 9475, 144305 | 146000, 10925, 230625 |
| Rejection error $\bar{\delta}$; sampler precision $\eta_s$ | $2^{-66}$; $2^{-96}$ | $2^{-131}$; $2^{-160}$ | $2^{-131}$; $2^{-160}$ |
| Signatures per shifted key $\nu_0$ | 1 | 2 | 2 |

### Lattice estimates

These are the [BKZ block sizes](../../code/keys/shift-after-sign-signature/sizes.py) by the core-SVP method, which uses the standard primal and short-vector estimates with the geometric series assumption.

| | Set I | Set II | Set III | ML-DSA-65 |
| --- | --- | --- | --- | --- |
| Module-LWE (Theorem 2) | 625 | 624 | 686 | 624 |
| SelfTargetMSIS, as a short vector of norm $\beta$ (Theorem 2) | 638 | 674 | 638 | 638 |
| Module-SIS at $2B$ (Theorem 3, case (b)) | 597 | 638 | 605 | 602 |
| Module-SIS at $2\sqrt{\beta^2+k}$ (the Corollary) | 541 | 576 | 548 | |

We did not size the sets for the last two rows, where the doubled norm makes Module-SIS easier. In sets II and III the Corollary's norm is just under $q$, the length of the trivial solutions. The 602 of ML-DSA-65 is its figure for strong unforgeability.

None of the rows absorbs a reduction's loss. For the Corollary the loss is a square root. Count the reduction's work as $Q$, and model its Module-SIS advantage as $Q$ divided by the classical [core-SVP cost](../../conventions.md#block-sizes) of the last row, 0.292 bit per unit of block size. Then the Corollary's bound reaches 1 at about $2^{79}$, $2^{84}$ and $2^{80}$ classical queries, before the factor $N$ of Theorem 2.

### The bounds

[We evaluate the theorems](../../code/keys/shift-after-sign-signature/bounds.py) with $L_R=2^{14}$, and with $u$ chosen to make each bound smallest. The pass rates $p_K$ and $`p_{\mathrm{ok}}`$ are measured on 200,000 draws each, and every bound lowers them by five standard errors. Exponents of bounds are rounded up, and other figures to the nearest digit.

| | Set I | Set II | Set III |
| --- | --- | --- | --- |
| Pass rates $`p_K,p_{\mathrm{ok}},p_{\mathcal{N}}`$ | 0.365, 0.125, 0.131 | 0.358, 0.126, 0.131 | 0.306, 0.112, 0.143 |
| $\log_2q^n\kappa_a$ for $a=0,1,2,3$ | −542, −95, 239, 507 | −1300, −702, −273, 63 | −1083, −616, −269, 11 |
| Masking: $\log_2\varepsilon_U$, one and two signatures | −70, −4 | −300, −132 | −279, −134 |
| Linking: $\log_2$ of the bound per action, one and two signatures | −64.9, −3.9 | −129.8, −128.7 | −129.8, −128.8 |
| Bits lost in Theorem 2 at $q_s=2^{30},2^{64},2^{70},2^{128}$ | 1.5, 1.8, 25, vacuous | 1.5, 1.5, 1.5, 1.7 | 1.7, 1.7, 1.7, 1.9 |
| $\log_2\varepsilon_3$ at $N'=1,2^{30}$ | −133, −103 | −271, −241 | −268, −238 |
| $`\log_2(4/p_{\mathrm{ok}})`$ in Theorem 3 | 5.0 | 5.0 | 5.2 |

The rows for masking and linking come from Theorem 1(b), the latter with Lemma 12. They cover $2^{30}$ keys, and all but a fraction $2^{-20}+2^{-100}$ of the pairs $(A,b)$, so $2N'/\phi$ is taken as $2^{51}$. Within each set's count, the largest term of the linking bound is the rejection error. A second signature in set I uses up the surplus of entropy, and the masking error takes over. Over $2^{42.5}$ actions, which is a year at 50,000 four-action transactions per second, the bound comes to $2^{-22}$ in set I and $2^{-86}$ in sets II and III. For that many actions and $q_F=2^{128}$, the real game adds $`\varepsilon_F<2^{-103}`$.

The masking error grows with $2N'/\phi$. At each set's count, the linking bound per action is $2^{-64}$, $2^{-126}$ and $2^{-127}$ for $2^{43}$ keys, more than a year's actions. It is $2^{-60}$, $2^{-120}$ and $2^{-122}$ for $2^{30}$ keys and a choice among $N_A=2^{32}$ seeds for $(A,b)$ (Section A), and there the masking error is the largest term.

The bits lost are $\log_2((1-\bar{\delta})^{-q_s}/p_K)$. Finite samplers add less than 0.01 bit, up to $q_s=2^{64}$ in set I and $2^{128}$ in the others. These figures assume that implementations have distinct $ver$. With fresh $\mathrm{rnd}$ alone, the extra term $`q_t^2\,2^{-257}`$ is $2^{-129}$ at $2^{64}$ calls, and reaches $1/2$ at $2^{128}$.

The row for $\varepsilon_3$ is averaged over $(A,b)$, at each set's own count. Over $2^{42.5}$ actions and $2^{30}$ keys, $q_c\varepsilon_3$ is $2^{-60}$ in set I. By Markov's inequality, the term that it averages is at most $2^{-40}$ for all but a fraction $2^{-20}$ of the pairs $(A,b)$.

The factors $N$ and $q_c$ also multiply $`\varepsilon_{\mathrm{ST}}`$. A search over slices solves SelfTargetMSIS with probability about $Q^2/|\mathcal{C}|$ in $Q$ quantum queries, so the assumption can be no stronger than that. With this value, the bound of Theorem 2 for $2^{30}$ keys reaches 1 at about $2^{49}$ queries in sets I and II, and $2^{113}$ in set III. That of Theorem 3 for $2^{42.5}$ actions does so at about $2^{41}$ and $2^{105}$. For classical queries the search succeeds with probability about $Q/|\mathcal{C}|$, and these exponents double. The search itself gains nothing from many targets, since a slice names one note and one shifted key unless a hash collides. For a key or an action that is named before the game, the proofs need no union bound, and the factor in front of the bracket is 1.

The other terms are tiny. In every set $`\bar{\chi}<2^{-5946}`$ and $`(1-\bar{p}_0)^L<2^{-189}`$. Hence $`\varepsilon_H<2^{-188}`$ for $N'\le 2^{64}$ with exact samplers, and $`\varepsilon_{\mathrm{prog}}<2^{-1000}`$ for $Q\le 2^{256}$. In Lemma 12 the cap on Rand costs less than $2^{-184}$, and $`n_s<2^{25.6}`$.

### Bytes

[Our prototype](../../code/keys/shift-after-sign-signature/README.md) made 6,000 signatures, and all of them verified. Its samplers have only 53-bit tables and do not run in constant time, so it is a tool for measuring sizes and completeness.

| | Set I | Set II | Set III |
| --- | --- | --- | --- |
| Bytes of $rk$ + padded $\Sigma$ + $\tau$ | 1,188 + 1,858 + 32 | 1,255 + 1,993 + 32 | 1,323 + 2,233 + 48 |
| Bytes of $t$; of the mean reply | 2,128; 1,788 | 2,432; 1,905 | 2,432; 2,165 |
| Mean passes of Rand; trials of Sign | 63; 18.0 | 60; 15.5 | 63; 16.7 |

The key packs its grid indices three or five at a time. The signature holds the index of $c$ in $\mathcal{C}$, the low bytes of $z'$, and an entropy-coded stream for the rest, and is padded to about 30 bytes above its mean length. By normal fits, we estimate that it overflows this length with probability at most $2^{-21}$, and exceeds the norm $B$ with probability at most $2^{-27}$.

These decoders can read different strings as the same value, which is why Verify re-encodes. Without that test, our verifier accepts another state of the coder, nonzero padding, a challenge index out of range, and changes to the key's unused bits and digits.

A transaction with two inputs and two outputs grows by 11.9, 12.7 or 14.0 kB over the curve scheme, in sets I, II and III. Aggregating proofs does not remove these bytes, so they count against [keeping little data on chain](../../goals.md#r35). The count of signatures has a price in joint transactions too. A change to one action changes the sighash of all, so a counterparty who has seen $\nu_0$ signatures per action can force fresh keys and proofs.

### Device, host and circuit

The counts for the verifier and the circuit come from [a script](../../code/keys/shift-after-sign-signature/costs.py).

**Device.** [Our firmware](../../code/keys/shift-after-sign-signature/device/README.md) runs KeyGen, Tag and Sign on an emulated Cortex-M4. A trial takes 2.5–2.7 million cycles. A signature takes 46–48 million on average, and about 200 million at the 99th percentile. The means, here and below, are for the expected number of trials, from costs fitted to [the runs](../../code/keys/shift-after-sign-signature/device/run.out). It needs 20 kB of RAM in sets I and II and 25 kB in set III, and 77–117 kB of flash. As a guard against faults, computing the key and the accepted trial twice brings the mean to 51–55 million cycles, and computing every trial twice brings it to 91–95 million.

The firmware computes $Ay_1$ over the integers, modulo two primes with full transforms. It proposes the whole nonce from 32-bit tables and corrects it by one precise decision, which [gives](../../code/keys/shift-after-sign-signature/device/README.md) $\eta_s=2^{-165}$ in every set for less than 0.3% more trials. It halts if a comparison is too close to call. In a trial that happens with probability at most $2^{-165}$ whatever the key, so the simulator of Lemma 11 can halt with exactly that probability in each trial. This covers the real halts, and lowers its other outcomes by a factor $1-2^{-165}$ per trial.

Extra bytes can cut time. If we [repeat the choice of set II](../../code/keys/shift-after-sign-signature/search.py) under the same constraints, our estimate is that $M=8$ would halve the trials for some 130 extra bytes, and $M=4$ would cut them to a quarter for some 350.

**Verifier and host.** Verify performs 24–80 ring products and 35–38 hash compressions, and it decodes and re-encodes $m$ symbols. Running on one core of a Xeon Platinum 8488C with the matrix held in transformed form, [the prototype's portable C code](../../code/keys/shift-after-sign-signature/time.out) completes it in 0.08–0.11 ms. Shift runs in 0.20–0.26 ms, a figure that includes one verification. Rand needs 0.13–0.15 ms for each pass and 8–9 ms for each action. Its times are for 53-bit tables and floating-point decisions. We have not timed Rand, or the trial of an output, at the precision $\eta_s$ that the linking bounds assume.

**Circuit.** Set II, hashed with BLAKE3, needs 40 hash calls for $t$, 21 for $rk$ and 2 for the tag. The total is 63, compared with 59 in set I and 66 in set III. Because set III has longer digests, it needs a hash with a wider state, and we measure that hash's input in the same 64-byte blocks.

The arithmetic is over the integers. The circuit verifies $Ar_1+r_2+t-rk=qx$ for a quotient $x$, computes $g$, and bounds the $d/2$ sums of the test ok. The coordinates of $t$ are read from the bits that $H_k$ hashes. Those of $rk$ are public, or are computed exactly from the grid indices that $`H_{\rho}`$ hashes, a step that the counts below leave out. Both are therefore bounded. After the coordinates of $r$, $x$ and $g$ and the slack in each of those bounds have been range-checked, to at most 15, 19, 28 and 43 bits, the first two steps can be done modulo any number of 44 bits, and the third modulo any number of 53 bits.

- In a large prime field, linear maps can be handled by the verifier's fixed matrices. The range checks and the products in $g$ then need 50,000–64,000 constraints, roughly the number of AND gates in 5 or 6 calls at [10,416 per call](../zero-knowledge/proof-warden.md).
- In a binary field, we would compute modulo two or three 23-bit primes that have number-theoretic transforms, and this needs 48,000–68,000 modular products. We cost these products using the ring checks for ML-DSA on [the product-lane page](../signing/product-lane-signature-proof.md). The result is 720–1,070 calls with adders, versus 170–260 with the lane.

So in a binary-field prover the total is comparable with checking a whole signature inside the proof, which takes 640 calls for [a ladder hypertree](../signing/ladder-hypertree-signatures.md) and 256 for ML-DSA-87 on the lane. That route puts no signature on chain, but the host must wait for the signature before it proves.

### A simpler baseline (sketch)

Let $ak$ be the root of a Merkle tree over salted hashes of $2^{h_0}$ many-time keys, all derived from the seed. Each spend shows one unused key as its $rk$, and the proof shows that it is in the tree. As with the shift, the device holds only a seed, proving can come first, and the signature is checked outside the circuit. Moreover, a key can sign again without limit, each key can have its own $A$, and the circuit needs only about $15+h_0$ hash calls.

Using the widths and block sizes of set I, and rounding the key to about 8 bits per coordinate, [our estimate](../../code/keys/shift-after-sign-signature/search.py) is 2,760 bytes, of which 932 are the key and 1,828 the signature. A key carrying a separate $A$ is 32 bytes larger. ML-DSA would work too.

The price is $2^{h_0}$ key generations for each $ak$, an index kept by the host, and at most $2^{h_0}$ unlinkable spends. Anyone who obtains the seed, or the table of keys, can link them all.

## Related work

Zcash rerandomizes its spend authorization keys in both Sapling and Orchard. [Fleischhacker et al.](https://eprint.iacr.org/2015/395) introduced signatures with rerandomizable keys, and pair the new key with a zero-knowledge proof of its origin. Shifting a finished Schnorr signature is the Adapt algorithm of [Derler and Slamanig](https://eprint.iacr.org/2016/792), and [Celi et al.](https://eprint.iacr.org/2023/1524) survey such signatures with randomizable keys. Their notion asks that many adapted signatures look fresh under the shifted key. We meet less than that: our shifted responses are wider than fresh ones, and we allow only one or two. [Cini et al.](https://eprint.iacr.org/2021/365) observe that a Schnorr signature and its adapted version reveal the shift, which is also why our reply stays secret.

Several lattice schemes rerandomize the secret itself, and sign with the sum. [Connell et al.](https://eprint.iacr.org/2026/453) give one for Signal's private groups. Their randomizer is as short as the secret, and hides the key under Module-LWE. They handle an attacker's choice of randomizer by extracting $z-cr$, as Lemma 1(d) does. [Seck and Roux-Langlois](https://doi.org/10.62056/ak5wom2hd) rerandomize Dilithium keys, at 5.4 to 8.3 kB for key and signature, and [Zakharov, Kudinov, Balatska and Chopa](https://eprint.iacr.org/2026/1628) describe a variant of 5.3 kB. All three papers deal with rounding a derived key.

Others build such schemes for deterministic wallets ([Alkeilani Alkadri et al.](https://eprint.iacr.org/2020/1149); [Deegan, Fitzwater, Gur and Nugent](https://eprint.iacr.org/2026/380)), for anonymity networks ([Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963)), for stealth payments ([Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148)), for pseudonymous certificates ([Eaton, Lamontagne and Matsakis](https://eprint.iacr.org/2024/946)), and on ML-DSA's rounded keys ([Pellet-Mary and Seck](https://eprint.iacr.org/2026/895)).

Our signer has relatives too. [BLISS](https://eprint.iacr.org/2013/383), by Ducas, Durmus, Lepoint and Lyubashevsky, filters its keys, and HAETAE, by [Cheon et al.](https://eprint.iacr.org/2023/624), both filters them and rounds them against a public uniform offset. [Bai and Galbraith](https://eprint.iacr.org/2013/838) hash only the high bits of the commitment in order to drop the second block of the response. Our hint, a difference of two high parts, has the same form as that of [Raccoon](https://eprint.iacr.org/2024/1291), by del Pino, Katsumata, Prest and Rossi.

The proofs have relatives as well. Bounds like those of Lemma 3(a) are in [del Pino and Niot](https://eprint.iacr.org/2025/872). [Lyubashevsky and Neven](https://eprint.iacr.org/2017/122) take $q\equiv 5\pmod 8$ for the two fields of Lemma 4, and show that short elements are then invertible (their Lemmas 2.1 and 2.2). The first step of Lemma 8, that a Gaussian stays Gaussian given noisy multiples of it, is Lemma 7 of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623).

[Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) found and repaired a gap in how earlier proofs treated rejected trials. Lemma 11 takes the same steps as the repair of Barbosa et al., programming every trial and then undoing the rejected ones. Lemmas 11 and 12 pay for the simulator and the samplers with a factor. This is the Rényi divergence, here of order $\infty$, whose use [Bai et al.](https://eprint.iacr.org/2015/483) develop for search problems such as forgery. [Prest](https://eprint.iacr.org/2017/480) applies it to cut tails and finite precision, and Devevey et al. to the signing simulator.

## What Lean proves

[The Lean files](../../lean/keys/shift-after-sign-signature/README.md) prove parts (a), (c) and (d) of Lemma 1 for the same rings, rounding, norm and randomizer test that this page defines, though not for the byte encodings. The Lean theorem `shift_back_setII` states part (d) for set II specifically, where $\beta=144305$. For the Corollary, and for case (b) in Theorem 3, the algebraic steps are proved over any commutative ring.

For the probabilistic results, Lean works in a model where short vectors are elements of a finite module. Lean's proofs for that model cover Lemma 3(a), the multiplicative step of Lemma 11, Lemma 5 with the counting step of Lemma 4 over a product of two fields, and the one-key case of Lemma 8. Theorem 1(a) appears in the model as `unlink_public_offset`, restricted to one action carrying one signature, with two fixed signers, no limit on trials and no tag. These bounds are in terms of collision probabilities and the rejection error, and their constants differ from the page's. A small example with uniform nonces and no rejection meets their hypotheses. With a uniform randomizer over a field of $Q$ elements the advantage is at most $2\sqrt{3/Q}+3/Q$, and with none it is 1 whenever the two public keys differ. The Gaussian estimates that evaluate these bounds for the parameters we chose, and Theorems 1 to 3 in their stated form, are argued on paper, on this page.
