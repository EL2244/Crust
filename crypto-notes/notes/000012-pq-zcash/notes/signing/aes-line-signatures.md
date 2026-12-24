# Line signatures: an AES-based signature verified in 168 hash calls

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a *device* that holds the seed authorizes each spend with a 64-byte curve signature. The standard hash and lattice signatures, with their keys, run to kilobytes. One way to keep them off the chain is to verify them inside the *wallet proof*, the payment's zero-knowledge proof. It is made by the *host*, the untrusted computer that drives the device ([Chapter 4](../../04-signing.md)). A hash-based signature is then priced mainly by the *hash calls* that its verifier makes, here BLAKE3 compressions, since the circuit has to prove each one.

We build a signature whose verifier makes 168. Like FAEST, it is a zero-knowledge proof that the signer knows a preimage under a one-way function made from AES-128. But where a FAEST verifier recomputes thousands of the signer's leaves, ours follows one path in each of fifteen Merkle trees. The signature has 11 kB, and the device stores nothing but its seed. We prove it unforgeable in the random-oracle model, against classical attackers and, by a much looser reduction, against quantum ones.

## The idea

Start with one AES S-box, whose heart is an inversion in the field of 256 elements. The signer wants to show that two secret bytes satisfy $st=1$. It picks random bytes $a$ and $b$, and builds a Merkle tree with a leaf for every byte $x$, holding the pair $`(a+xs,\ b+xt)`$. The leaves are the points of a line, and the secret is its *slope*. Two points would give the slope away, while one point says nothing about it.

Yet one point is enough to test the slope. In characteristic 2,

```math
(a+xs)(b+xt)+x^2=(st+1)\,x^2+(at+bs)\,x+ab.
```

If $st=1$, the right side has no term in $x^2$. So the signer announces the other two coefficients, the verifier picks $x$, and the signer opens that leaf, from which the verifier computes the left side. If $st\ne 1$, then whatever was announced, the check is a quadratic equation in $x$, and at most 2 of the 256 choices pass. The coefficients would leak something about the secret, so the real scheme masks them with further coordinates of the line. Three steps turn this into a signature.

**Merge fifteen lines.** The real slope $\Theta$ holds the inputs of all 160 S-boxes and their inverses, and the check of the whole cipher has degree 16. Fifteen trees checked one by one would give an error bound of only $(16/256)^{15}=2^{-60}$. Instead we give the fifteen lines the same slope, and add up the opened points with weights from a basis of $`\mathbb{F}_{2^{128}}`$ over the bytes. The sum is one point on one line over the large field, at one of $2^{120}$ places, which is the correlation known as vector oblivious linear evaluation (VOLE). Now we pay for the degree only once, and the error is $16/2^{120}$. *Grinding* brings it to $2^{-128}$: the signer retries until twelve further bits of the hash that gives the challenge are zero.

**Test that they are lines.** A cheater can put anything in the leaves. So once the trees are fixed, and before it chooses the leaves, the verifier picks a random linear hash function. The signer announces the hashes of the slope and of each intercept. These determine the hash of every honest leaf, and the opened leaves must match. Except with small probability, the leaves that would match lie on lines with a common slope.

**Shorten the digests.** Counting its chaining value, a compression takes 96 bytes of input, which is room for three digests of 256 bits or four of 192. We use 192, and the verifier makes 168 hash calls where it would make 199. An attacker with $2^{128}$ queries finds plenty of collisions in such digests, so a tree no longer binds it to one value per leaf. But it is still held to a short list of values, and the test for lines copes with lists. Section D shows that this is enough, even though a list can grow after the challenges are known.

## What we prove

We assume that the function of FAEST-EM-128 is one-way, and we model the compression function as a random oracle. Take $U\le 2^{30}$ signers with 256-bit seeds, and up to $2^{64}$ signatures per key, so $q\le 2^{94}$ in all. The attacker may replay requests, clone devices and choose their random input. Put $`\epsilon=(U/p)\,\mathrm{Adv}^{\mathrm{ow}}+2^{-134.9}`$, where $\mathrm{Adv}^{\mathrm{ow}}$ is the advantage of the inverter that our reduction builds, and $p\ge 0.39$ is the fraction of keys with no zero S-box input. For $Q\le 2^{128}$ classical queries, Theorem 13 bounds the probability of a forgery by

```math
\mathrm{Adv}^{\mathrm{euf}}\le\epsilon+\frac{(1+2^{-33})Q}{2^{128}}+\frac{\binom{Q}{2}}{2^{256}}+\frac{\binom{Q}{3}}{2^{384}}.
```

For $T\le 2^{63}$ quantum queries, Theorem 15 gives

```math
\sqrt{\mathrm{Adv}^{\mathrm{euf}}}\le\frac{2.6T}{2^{96}}+\sqrt{\epsilon+\frac{6.01T^2}{2^{128}}}.
```

Apart from $\epsilon$, these bounds stay below 1 up to $2^{127.4}$ classical and $2^{62.7}$ quantum queries. The reduction behind $\epsilon$ is loose, because the inverter guesses which key will be attacked and simulates all $q$ signatures. We take the one-way function at the 128-bit level that FAEST's authors give it, and count bits up to the point where the bound reaches 1. The classical theorem then guarantees 125 to 126 bits for one key and about 96 for $2^{30}$ keys, in total time, the simulation included. It is vacuous once $Uq$ passes about $2^{118}$, which for $2^{30}$ keys is $2^{88}$ signatures.

The quantum reduction loses much more. If the inverter is charged for reading its tables in superposition, we estimate that the theorem guarantees about 27 bits for one key with $2^{64}$ signatures, where Grover search for the key takes about $2^{64}$ steps. That gap is a loss in our proof. From about $2^{27}$ such keys on, the bound is vacuous. Section H works through the figures.

## What it costs

The table compares the line signature with two others from these notes that a wallet proof can verify. The [preimage-proof signature](one-call-device-signatures.md) proves knowledge of a preimage of one compression, and the [ladder hypertree](ladder-hypertree-signatures.md) stacks trees of one-time keys, as SLH-DSA does. The payment has two inputs and two outputs, and its circuit makes 485 hash calls besides those for signatures. Our circuit uses a variant of the verifier that spends six more hash calls, 174 in all, to save field arithmetic.

| | Line signature | Preimage-proof signature | Ladder hypertree, shared roots |
|-|-|-|-|
| Hash calls per signer | 174 | 258 | 630 |
| Wallet proof, with one signer; with two | 71; 75 kB | 74; 76 kB | 79; 87 kB |
| Hash calls to verify that proof | 1,211; 1,276 | 1,252; 1,306 | 1,348; 1,490 |
| Proving time | 0.15; 0.15 s | 0.17; 0.20 s | 0.20; 0.23 s |
| Sent by the device | 11 kB | 16 kB | 38 kB |
| Device cycles, computing twice to catch faults | 72 million | 61 million | 249–295 million |
| Device RAM | 18.9 kB | 19.5 kB | 8.8 kB |

Wallet-proof figures were measured on a single server core, and device figures on an emulated Cortex-M4. For the hypertree, the device figures refer to its main set, which needs 640 calls. Details are in Section J, and the programs are in [the code folder](../../code/signing/aes-line-signatures/).

Most of the saving is gone by the time that another circuit verifies the wallet proof. Against the preimage-proof signature, a third fewer hash calls per signer becomes a gain of 2–3% there, and the device works longer. The saving also depends on a 128-bit key, against that scheme's 256 bits. With Rijndael-256 in place of AES-128, we [count](../../code/signing/aes-line-signatures/counts.py) 292 to 300 hash calls.

Two other limits matter. A circuit that verifies the signature evaluates the real compression function, so in that use our theorems are only evidence, and extracting a witness from the wallet proof is a further assumption (Section J). And our signer does not withstand faults. In the model of Section I, a fault in one phase of signing releases only a function of the honest signature and of values that the attacker in our security game already knows, barring a second preimage. But whether the device aborts can depend on a key bit, and in an emulator, 128 precisely placed faults recover the key from our own signer.

## Related work

The closest work is by Feneuil and Rivain. They [brought threshold secret sharing to MPC-in-the-head](https://eprint.iacr.org/2022/1407), so that a verifier opens only a few leaves of a Merkle tree, and developed this into [Threshold Computation in the Head](https://eprint.iacr.org/2023/1573), whose commitments enforce a degree as our test for lines does. There they also observe that merging pays for the degree only once, and that lines committed in Merkle trees could be merged too, for a fast verifier. That is the route we take. Their [SmallWood](https://eprint.iacr.org/2025/1085) argument builds on those commitments, with salted trees, and [CAPSS](https://eprint.iacr.org/2025/061) turns it into signatures meant to be verified in a circuit, from arithmetization-oriented permutations.

Testing a secret at one point of a line, as in our small case, is the line-point zero knowledge of [Dittmer, Ishai and Ostrovsky](https://eprint.iacr.org/2020/1446), which [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076) develop in QuickSilver. [Baum et al.](https://eprint.iacr.org/2023/996) merge lines with a common slope and apply that test in VOLE-in-the-head, on which FAEST is built. They adapt the correlation and its consistency check from [Roy](https://eprint.iacr.org/2022/192)'s SoftSpokenOT, with a linear universal hash chosen in a round before the point is revealed. Our test for lines does the same, and must also test the leaves, which a tree of seeds puts on a line by construction. [Bouillaguet et al.](https://eprint.iacr.org/2025/895) set this framework beside Feneuil and Rivain's, and generalize the merge. [Dobraunig et al.](https://eprint.iacr.org/2021/692) use AES in Even–Mansour form for signatures, which spares the proof the key schedule. FAEST's designers [add grinding](https://eprint.iacr.org/2024/490) and [use conjugates to check S-boxes](https://eprint.iacr.org/2026/164), and we do both. FAEST's 128-bit sets take 3,466 to 5,170 bytes in [version 3](https://faest.info/faest-spec-v3.0.pdf), about a third to a half of ours. [Note 000006](../../../000006-faest/README.md#how-faest-signs) describes FAEST version 3, and reduces classical forgery to inverting its public key, the assumption that we make here. For FAEST-EM it also assumes that the trees of seeds hide under many keys and that their leaves bind, where we have a random oracle.

## A. Primitives and security game

**Fields.** We use three nested fields, and addition is XOR in all of them. $`F=\mathbb{F}_{256}`$ is the AES field, whose elements are *bytes*. The elements of $`K=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$ are 64-bit *words*. The field $E=K[z]/(z^2+z+X^{61})$ has $2^{128}$ elements, each a pair of words. The embedding $\iota:F\to K$ sends the AES generator to the word 0x033ce8beddc8a656, and we identify $F$ with its image. The script [fields.py](../../code/signing/aes-line-signatures/fields.py) checks the embedding and that both moduli are irreducible, and [Lean](../../lean/signing/aes-line-signatures/ConcreteFields.lean) proves it.

Since $X$ generates $K$, the elements $\beta_j=X^{j\bmod 8}z^{\lfloor j/8\rfloor}$, $`j<16`$, are an $F$-basis of $E$. So *packing* sixteen bytes, $(y_j)\mapsto\sum_j\beta_jy_j$, is an $F$-linear bijection $F^{16}\to E$.

**The hash.** A hash call is one BLAKE3 compression $`h_{\mathsf{a}}:K^{12}\to K^4`$, with length 64 and flags 27. Words 0 to 3 fill the chaining value, which we call the *key slot*, and words 4 to 11 fill the message block. The counter holds an *address* $\mathsf{a}=(\tau,e,i,f)$, which keeps the scheme's uses of $h$ apart. It is encoded injectively as $13\cdot 2^{54}+\tau 2^{50}+e2^{46}+i2^{38}+set\cdot 2^{36}+f$, with $`\tau,e<16`$, $`i<256`$, $`set<4`$ and $`f<2^{36}`$. The number $set$ names a parameter set, and is 0 here. A *point* of $h$ is an address together with twelve words.

Longer inputs are hashed in a *chain*. The chain $`\mathrm{ch}_{\tau}^f(\mathsf{state};w)`$ cuts the words $w$ into groups of eight, pads the last with zeros, and for $i=0,1,\ldots$ updates its *state* by $`\mathsf{state}\gets h_{(\tau,15,i,f)}(\mathsf{state};\text{group }i)`$. We omit $f$ when it is 0.

In Sections D to G, $h$ is a uniformly random function, which the proofs may program and whose key slot the attacker may choose. This is an assumption that goes beyond what BLAKE3's designers claim, as [the page on hash modes](../systems/hash-modes.md) explains.

**The one-way function.** In Even–Mansour form, the AES key is a public value $pid$, and the secret is the plaintext $\xi$. For uniform $pid,\xi\in F^{16}$ let $`\eta=\mathrm{AES}_{pid}(\xi)+\xi`$. Then $\mathrm{Adv}^{\mathrm{ow}}(\mathcal{B})$ is the probability that $\mathcal{B}(pid,\eta)$ outputs any $\xi'$ with $`\mathrm{AES}_{pid}(\xi')+\xi'=\eta`$. This is the function of [FAEST-EM-128](https://eprint.iacr.org/2024/490).

The check $st=1$ cannot handle an S-box whose input is zero. So we use only *zero-free* pairs $(pid,\xi)$, those for which all 160 S-box inputs of the encryption are nonzero. The restriction comes from BBQ, by [Delpech de Saint Guilhem et al.](https://eprint.iacr.org/2019/781). Banquet, by [Baum et al.](https://eprint.iacr.org/2021/068), puts the inverses into the witness and checks $st=1$, and reduces inversion on the restricted keys to inversion on all keys, as Lemma 12 does. Let $p$ be the fraction of pairs that are zero-free.

**Lemma 1 (zero-free pairs are common).** $p\ge 0.39$.

*Proof.* For fixed $pid$, each of the ten round states is a bijection of $\xi$, hence uniform. It contains a zero byte with probability $`1-(255/256)^{16}<0.0608`$. Take a union bound. ∎

Independent bytes would give $0.535$, and 4,000 samples in the same script give $0.531$.

**Identifiers.** One seed may meet several networks, parameter sets and versions of the firmware. Two public constants in $K^4$ keep these apart, and we assume that each is distinct for distinct inputs.

The *parameter identifier* $gid$ is the hash call at address $(10,15,0,0)$ on a constant that names the network, a format number, the set, the number of trees, the grinding widths, a key type and a zero word. A change to anything that is not among these inputs (digest width, arity, cipher, fields or layout) must change the format number or the set.

The *build identifier* $bid$ is a hash of the scheme's specification, the parameters and the firmware. The firmware must be deterministic, call nothing outside the hashed range and read no uninitialized memory.

A *key* is a pair (seed, $gid$), and a *signer* is a triple (seed, $gid,bid$). Section B derives from each key its *key data* $\kappa$, an encoding of $(pid,\eta)$, and its *public key* $`ak=\mathrm{ch}_0(gid;\kappa)`$.

**The game $\mathrm{EUF}(U,q,q_1)$.** There are at most $U$ signers. Seeds are independent and uniform in $K^4$, and signers may share a seed or a key. The attacker $\mathcal{A}$ gets $(gid,bid,\kappa,ak)$ for every signer, queries $h$, and makes classical calls of two kinds.

- $\mathrm{Sign}(\text{signer},m,\rho)$ signs the message $m\in K^4$ with the device's optional random input $\rho\in K^4$, both of the attacker's choice. At most $q$ calls are distinct, and at most $q_1$ of those are under one value $ak$. Repeats are free.
- $\mathrm{Other}(\text{seed},\mathsf{a},w)$ returns $`h_{\mathsf{a}}(\text{seed};w)`$ for $e=15$, $`\tau\in\{6,7\}`$, any $`set<4`$ and any eight words $w$. It refuses the points that a signer with that seed uses, which are those of set 0 with $\tau=6$ and its $gid$, or with $\tau=7$ and its $(ak,bid)$.

The attacker outputs $(gid',\kappa',m,\sigma)$, together with hints if it chooses the folded verifier of Section B. It wins if $`\mathrm{ch}_0(gid';\kappa')`$ is an honest $ak$, the verifier accepts, and $m$ was never sent to Sign under that $ak$. The verifier has the fixed parameters of Section B, and its final run counts among the queries. This is ordinary rather than strong unforgeability. The signers and their constants are fixed before the game. Corruption is static: no call opens a seed, and the attacker makes the seeds of corrupt signers itself.

Adaptive corruption follows at a price. Let the attacker open seeds during the game, and win only under a key whose seed is unopened. For each seed, reduce to the game with that seed's signers alone. The reduction draws the other seeds, answers their calls with its own queries, and stops if its seed is opened. Until then the simulation is perfect, so the advantage is at most the sum of these games' bounds. The factors in their key terms (Section H) still add up to $U/p$. But the oracle terms are now paid once per seed, and the queries include about $2^{15}$ for each signature under another seed, and one for each call of Other there. In the model of Section H, we [compute](../../code/signing/aes-line-signatures/key_terms.py) that $2^{30}$ seeds with one key each keep 96.2 classical bits in place of 96.6, and the bound is vacuous from about $2^{81}$ signatures in place of $2^{88}$. The quantum bound counts those queries in $T$, so for $2^{30}$ keys it is vacuous from about $2^{17}$ signatures, even if table reads are free.

Signing is a function of the seed and the input, so a device that is replayed, reset, restored or cloned is the same oracle. Other hands over the secrets that the same seed yields under every other parameter set, network or key type, which we can afford because key generation takes $gid$. A seed belongs to one account and is used at no other address. Deriving it from a master seed adds one PRF term.

In the game, every build runs Sign as in Section B. The same proof covers a build that tries the grinding counters in another fixed order, or reads its random blocks through another fixed injection, provided that its $bid$ differs, because Step 1 of Section E then gives it independent randomness. It covers no other deviations. The proviso matters. Suppose that two builds of our signer share a $bid$, try the counters in different orders, and sign one message with $\rho=0$. They can then open the same lines at two points, which reveals the key.

## B. Construction

### AES as equations of degree 16

Let $`rk_0,\ldots,rk_{10}`$ be the round keys of $pid$. The S-box is $y\mapsto\mathcal{L}(y^{-1})+\mathtt{63}$, with $\mathcal{L}$ linear over $`\mathbb{F}_2`$. As a polynomial over $F$, $\mathcal{L}$ has degree 128, and the soundness error grows with the degree. We bring it down to 16 by applying a well-chosen bijection $\mathcal{N}$ to both sides of each round's equation. Put

```math
\mathcal{N}(y)=\sum_{i<5}N_iy^{2^i},\quad N=(\mathtt{35},\mathtt{8e},\mathtt{0e},\mathtt{01},\mathtt{01}),\qquad\mathcal{M}(y)=\sum_{i<5}M_iy^{2^i},\quad M=(\mathtt{cd},\mathtt{70},\mathtt{4b},\mathtt{0a},\mathtt{cc}).
```

A check of all 256 bytes, in the same script and [in Lean](../../lean/signing/aes-line-signatures/AesEmRelation.lean) (`N_bij`, `NL_eq_M`), shows that $\mathcal{N}$ is a bijection and that $\mathcal{N}\circ\mathcal{L}=\mathcal{M}$.

Let $\mathrm{sr}(j)=j+4(j\bmod 4)\bmod 16$ be the index map of ShiftRows, and $\mathrm{imc}$ the $F$-linear inverse of MixColumns. The constant of round $r$ is $`k^r=\mathrm{imc}(rk_{r+1})+\mathtt{63}`$ for $`r<9`$, and $`k^9=rk_0+rk_{10}+\eta+\mathtt{63}`$, with $\mathtt{63}$ added to every byte. The key data are $\kappa=(\kappa^0,\ldots,\kappa^9)$ with $\kappa^r=\sum_j\beta_j\mathcal{N}(k_j^r)$. They take 20 words and determine $(pid,\eta)$.

A *witness* is $`W=(s^r,t^r)_{r<10}\in F^{320}`$, where $s^r$ is meant to hold the sixteen S-box inputs of round $r$ and $t^r$ their inverses. Put $\bar{s}^r=\mathrm{imc}(s^{r+1})$ for $`r<9`$, and $\bar{s}^9=s^0$. Each round has two packed constraints, one for its linear layer and one for its inversions:

```math
C_r=\kappa^r+\sum_j\beta_j\big(\mathcal{N}(\bar{s}_j^r)+\mathcal{M}(t_{\mathrm{sr}(j)}^r)\big),\qquad C_{10+r}=\sum_j\beta_j\,(s_j^rt_j^r+1).
```

$W$ is *valid* for $\kappa$ if $`C_0=\ldots=C_{19}=0`$.

**Lemma 2 (valid witnesses are preimages).** For honest $\kappa$, $W$ is valid exactly if $s^0,\ldots,s^9$ are the S-box inputs of a zero-free pair $(pid,\xi')$ with image $\eta$, and $t_j^r=1/s_j^r$. A valid $W$ can be computed from its state $s^1$ and $\kappa$ at the cost of one encryption.

*Proof.* Packing is injective, so validity means $s_j^rt_j^r=1$ and $`\mathcal{N}(\bar{s}_j^r+k_j^r)=\mathcal{N}(\mathcal{L}(t_{\mathrm{sr}(j)}^r))`$, that is, $`\bar{s}_j^r=k_j^r+\mathcal{L}(t_{\mathrm{sr}(j)}^r)`$. For $`r<9`$, apply MixColumns to get the AES round from $s^r$ to $s^{r+1}$. For $r=9$, put $\xi'=s^0+rk_0$, and the equation says that the last round outputs $\eta+\xi'$. The equations for $r=1,\ldots,9$ give $s^2,\ldots,s^9,s^0$ from $s^1$, and the one for $r=0$ is then tested. ∎

### Leaves and trees

A leaf holds a *content* $v\in K^{52}$, which has room for a witness, a pad $\mu=(\mu_0,\mu_1)\in E^2$ for the test for lines, and masks $u_0,\ldots,u_3\in E$ for the announced coefficients. It is laid out in five groups, starting at words 0, 12, 22, 32 and 42. Group $g$ holds the packed states $t^{2g},s^{2g+1},t^{2g+1},s^{2g+2\bmod 10}$, followed by $\mu$ if $g=0$ and by $`u_{g-1}`$ otherwise. So every content unpacks $F$-linearly to some $(W,\mu,u_0,\ldots,u_3)$. A *salted content* is a content followed by three words of salt.

For hashing, a content is cut into six *blocks*. Block $l\le 5$ is words $9l,\ldots,9l+8$, so that block 5 has seven words and two zeros. Block 0 contains $s^1$, and so by Lemma 2 the first block of an honest slope already determines the secret. Section D relies on this.

A *position* is $\mathsf{p}=(e,x)$, meaning leaf $x\in F$ of tree $`e<15`$, with $x$ read as an integer where needed. The *label* of a hash call is its first three output words, 192 bits. The path from a position has ten hash calls, at *levels* 0 to 9. The first six hash the leaf: level 0 takes the salt and block 0, and level $l=1,\ldots,5$ takes the label of level $l-1$ and block $l$. A node at level $l\ge 6$ takes the labels of its four children in order, and the label at level 9 is the tree's *root*.

Each signature has a 36-bit *address salt* $f$. The hash call at level $l$ above $\mathsf{p}$ has the address $`\mathsf{a}_l(\mathsf{p},f)`$, which is $(l,e,x,f)$ for $l\le 5$ and $(15,e,\lfloor(256+x)/4^{l-5}\rfloor,f)$ for $6\le l\le 9$.

### The two checks

The test for lines uses two $F$-linear hash functions, chosen by $g_0,g_1\in E$ and $\gamma\in K^3$. The first takes a content to four words, and the second takes four words to three. With $`Y_1,\ldots,Y_{24}\in E`$ the word pairs of $v$ other than $\mu$, in order,

```math
G(v)=\Big(\mu_i+\sum_{k=1}^{24}g_i^kY_k\Big)_{i=0,1}\in K^4,\qquad G'(w)=(w_i+\gamma_iw_3)_{i<3}\in K^3.
```

The check of AES works on the *merge* $[v]$ of fifteen contents $`v_0,\ldots,v_{14}`$. Let the coordinate $y$ be either one byte of the witness or a whole mask $u_i\in E$. For each such $y$, the merge has the entry $`[y]=\sum_e\beta_e\,y(v_e)\in E`$. The check imitates the small case. It combines the twenty constraints with powers of a challenge $\alpha$, evaluates them on the merged entries, and fills every term out to degree 16 with powers of $\Delta$, which plays the part of $x$.

Precisely, let $\mathbf{q}$ be a vector with such entries, again written $[y]$, with $[\bar{s}^r]$ formed from them as $\bar{s}^r$ is from $W$. For $\alpha,\Delta\in E$, let $Z(\mathbf{q},\Delta)$ be the sum of three parts, for the linear layers, the inversions and the masks:

```math
\sum_{r<10}\alpha^r\Big(\kappa^r\Delta^{16}+\sum_{i<5}\Delta^{16-2^i}\sum_j\beta_j\big(N_i[\bar{s}_j^r]^{2^i}+M_i[t_{\mathrm{sr}(j)}^r]^{2^i}\big)\Big),
```

```math
\sum_{r<10}\alpha^{10+r}\Delta^{14}\sum_j\beta_j\big([s_j^r][t_j^r]+\Delta^2\big)\qquad\text{and}\qquad\sum_{i<4}[u_i]^{2^i}\Delta^{16-2^{i+1}}.
```

Along a line, $Z$ is a polynomial in $\Delta$ whose leading coefficient is the combined constraint on the slope. Because squaring is additive, only five of the sixteen lower coefficients can be nonzero.

**Lemma 3 (lines).** Let $`\Theta,r_0,\ldots,r_{14}`$ be contents, with $\Theta$ unpacking to $(W,\mu,u)$.

(a) If $v_e=r_e+x_e\Theta$, then $[v]=[r]+\Delta\Theta$ entrywise, with $\Delta=\Delta(x)=\sum_e\beta_ex_e$. The map $x\mapsto\Delta(x)$ is injective.

(b) As polynomials in $\Delta$,

```math
Z([r]+\Delta\Theta,\Delta)=\Delta^{16}\sum_{k<20}\alpha^kC_k(W)+\sum_{i<5}A_i\Delta^{16-2^i},\qquad A_i=u_i^{2^i}+[u_{i-1}]_r^{2^{i-1}}+\varphi_i.
```

Here $`[\cdot]_r`$ is an entry of $[r]$. The first term of $A_i$ is absent for $i=4$ and the second for $i=0$, and $\varphi_i$ depends only on $\alpha$, $W$ and the entries of $[r]$ for witness bytes.

*Proof.* (a) Each coordinate $y$ is $F$-linear, so $`\sum_e\beta_ey(v_e)=[y]_r+\Delta\,y(\Theta)`$. The $\beta_e$ are independent over $F$.

(b) Squaring is additive, so $`\Delta^{16-2^i}([y]_r+\Delta y)^{2^i}=\Delta^{16-2^i}[y]_r^{2^i}+\Delta^{16}y^{2^i}`$. An inversion gives $`\Delta^{16}(st+1)+\Delta^{15}([s]_rt+[t]_rs)+\Delta^{14}[s]_r[t]_r`$. A mask gives $`[u_i]_r^{2^i}\Delta^{16-2^{i+1}}+u_i^{2^i}\Delta^{16-2^i}`$. Collect the powers of $\Delta$. ∎

### Signing and verifying

**Gen**(seed, $gid$). Take the least $`n<2^{36}`$ for which $`(pid,\xi)=h_{(6,15,0,n)}(\text{seed};gid,0^4)`$ is zero-free. This fixes $\kappa$ and a valid $W$. Put $`ak=\mathrm{ch}_0(gid;\kappa)`$.

**Sign**(seed, $gid,bid,m,\rho$). Rerun Gen, and derive the *signing randomness* as follows. The *randomness key* is $`kc=h_{(7,15,0,0)}(\text{seed};ak,bid)`$, and *random block* $n$ is $`h_{(8,15,0,n)}(kc;m,\rho)`$. For $i\le 15$, string $i$ is the 56 words of random blocks $16i,\ldots,16i+13$. String 0 gives the slope $\Theta$, a salted content whose witness words are overwritten by $W$ and whose salt is called $\zeta$. It also gives the address salt $f$, as 36 bits of word 55. String $e+1$ gives the intercept $r_e$, another salted content. Then:

1. *Commit.* Build tree $e$ on the salted contents $r_e+x\Theta$, $x\in F$. Put $`ch_1=\mathrm{ch}_1^f(ak;m,\text{roots})=(g_0,g_1)`$.
2. *Hash the slope.* Put $R=G(\Theta)$. Take the least word $n_2$ for which $`ch_2=\mathrm{ch}_2(ch_1;R,n_2)`$ is *good*, meaning that the six low bits of word 3 are zero and that words 0 and 1 form a nonzero $\psi\in E$. Put $\alpha=\psi^{16}$, and let $\gamma$ be words 0 to 2.
3. *Hash the intercepts and announce the coefficients.* Put $P_e=G'(G(r_e))$, and take $A_0,\ldots,A_4$ from Lemma 3. Take the least word $n_3$ for which $`ch_3=\mathrm{ch}_3(ch_2;P,A,n_3)`$ is good, meaning that its first 15 bytes $x=(x_e)$ are not all zero and the next 12 bits are zero.
4. *Open.* Output $`\sigma=(v_e=r_e+x_e\Theta,\ \text{sibling labels},\ R,\ A_0,\ldots,A_3,\ n_2,\ n_3,\ x,\ f)`$, which has 11,055 bytes. The verifier also needs $\kappa$, another 160 bytes.

The signature leaves out $P$ and $A_4$. The verifier solves the two checks for them, and sees whether they hash to the right $x$.

**The verifier V** rejects an input of any other shape or width. It recomputes $ak$, the roots, $ch_1$ and $ch_2$. With $\Delta=\Delta(x)$, it puts

```math
P_e=G'(G(v_e)+x_eR),\qquad A_4=Z([v],\Delta)+\sum_{i<4}A_i\Delta^{16-2^i},
```

and computes $ch_3$. It accepts if $ch_2$ and $ch_3$ are good and $ch_3$ gives $x$. By the linearity of $G$ and Lemma 3, it recovers the signer's $P_e$ and $A_4$, so honest signatures are accepted for every $h$. The public key, the fifteen paths and the three challenges take $3+15\cdot 10+7+1+7=168$ hash calls.

### The folded verifier

V makes few hash calls, but it unpacks twenty states into bytes, and in a circuit that is the costly part of its field work. The host can relieve it with a small proof of its own. We interpolate the ten rounds as the values of polynomials at ten points, so that the verifier needs the bytes of only one "round", at a random point. The host computes the *hints* for this from $\sigma$, and neither the signer nor the signature changes. The interpolation is like that of Banquet, by [Baum et al.](https://eprint.iacr.org/2021/068), and the handling of packed words is related to the ring-switching of [Diamond and Posen](https://eprint.iacr.org/2024/504).

First we write $Z$ in terms of five sums over the rounds, using that a sum of $2^i$-th powers is the $2^i$-th power of a sum. Let $\psi_i=\psi^{2^{4-i}}$, so that $\psi_i^{2^i}=\alpha$. On $E^{16}$ define $I_i(y)=\sum_j(\beta_jN_i)^{2^{-i}}y_j$, $J_i=I_i\circ\mathrm{imc}$ and $`L_i(y)=\sum_j(\beta_jM_i)^{2^{-i}}y_{\mathrm{sr}(j)}`$, where the exponent $2^{-i}$ inverts the $2^i$-th power. Put

```math
O_i=\sum_{r\ge 1}\psi_i^rJ_i([s^r])+\psi_i^{10}I_i([s^0])+\sum_r\psi_i^{r+1}L_i([t^r]),\qquad O'=\sum_r\alpha^{10+r}\sum_j\beta_j[s_j^r][t_j^r]+\frac{\Delta}{\alpha}O_0.
```

The five sums are $O'$ and $O=(O_1,\ldots,O_4)$. From claimed values $o'$ and $o$ for them, the verifier can compute

```math
Z'(o',o)=\Delta^{16}\sum_r\alpha^r\Big(\kappa^r+\alpha^{10}\sum_j\beta_j\Big)+\Delta^{14}o'+\sum_{i=1}^4\Delta^{16-2^i}\frac{o_i^{2^i}}{\alpha}+\sum_{i<4}[u_i]^{2^i}\Delta^{16-2^{i+1}}.
```

To check the five claims, we combine them with powers of a challenge $\chi$, and write the result as a weighted sum of ten values of one polynomial $`H_{\chi}^{*}`$. Let $\lambda_r(Y)$ be the Lagrange basis on the bytes $0,\ldots,9$. Put $\mathbf{S}=\sum_r\lambda_r[s^r]$, $\mathbf{T}=\sum_r\lambda_r[t^r]$, $\Lambda_i=\sum_r\lambda_r(\psi_i/\alpha)^r$, and

```math
H_i=(\Lambda_i+\lambda_0)J_i(\mathbf{S})+\psi_i^{10}\lambda_0I_i(\mathbf{S})+\psi_i\Lambda_iL_i(\mathbf{T}),\qquad H_{\chi}^{*}=\alpha^{10}\sum_j\beta_j\mathbf{S}_j\mathbf{T}_j+\frac{\Delta}{\alpha}H_0+\sum_{i=1}^4\chi^iH_i.
```

**The folded verifier V′** takes as hints $o',o_1,\ldots,o_4\in E$, claimed values $`y_1,\ldots,y_{18}\in E`$ of $`H_{\chi}^{*}`$, and a 36-bit nonce $n_4$. It runs V with $Z'(o',o)$ in place of $Z$, and adds two rounds.

- Round 4 computes $`ch_4=\mathrm{ch}_4^{n_4}(ch_3;o)`$, which is good if the five low bits of word 3 are zero. Its words 0 and 1 are $\chi$.
- Round 5 computes $`ch_5=\mathrm{ch}_5(ch_4;y_1,\ldots,y_{18})`$, which is good if the seven low bits of word 3 are zero. The $2^{32}$-th power of its words 0 and 1 is $\omega\in E$.

Put $`y_0=o'+\sum_i\chi^io_i+\sum_{r=1}^9\alpha^ry_r`$, and let $H$ be the polynomial of degree at most 18 with $H(k)=y_k$ at the bytes $k=0,\ldots,18$. V′ accepts if that run of V accepts, $ch_4$ and $ch_5$ are good, and $`H(\omega)=H_{\chi}^{*}(\omega)`$. It makes 174 hash calls.

**Lemma 4 (fold).** Let $\alpha,\Delta\ne 0$.

(a) $Z([v],\Delta)=Z'(O',O)$.

(b) $`\deg H_{\chi}^{*}\le 18`$ and $`\sum_{r<10}\alpha^rH_{\chi}^{*}(r)=O'+\sum_{i\ge 1}\chi^iO_i`$.

(c) If V accepts, the hints $`(O',O,H_{\chi}^{*}(k))`$ satisfy every equation of V′. Some nonce below $2^{20}$ makes both $ch_4$ and $ch_5$ good, except with probability $2^{-200}$ over $h$ at unqueried points.

(d) Given $A_0,\ldots,A_4$ and $o$, exactly one $o'$ solves $`Z'(o',o)=\sum_{i<5}A_i\Delta^{16-2^i}`$. If $Z([v],\Delta)$ differs from this right side, then $`\delta(Y)=o'+O'+\sum_{i\ge 1}Y^i(o_i+O_i)`$ is a nonzero polynomial of degree at most 4. If $\delta(\chi)\ne 0$, then $`H\ne H_{\chi}^{*}`$.

*Proof.* (a) Raising $O_i$ to the power $2^i$ and shifting $r$ gives $`\alpha\sum_r\alpha^r\sum_j\beta_j(N_i[\bar{s}_j^r]^{2^i}+M_i[t_{\mathrm{sr}(j)}^r]^{2^i})`$.

(b) Each term is a product of two polynomials of degree at most 9. At a byte $1\le r\le 9$, $\alpha^rH_i(r)=\psi_i^rJ_i([s^r])+\psi_i^{r+1}L_i([t^r])$. At 0, $\Lambda_i+\lambda_0$ vanishes and $H_i(0)=\psi_i^{10}I_i([s^0])+\psi_iL_i([t^0])$. These add up to $O_i$.

(c) By (b), $`y_0=H_{\chi}^{*}(0)`$, so $`H=H_{\chi}^{*}`$. Among the $2^{20}$ nonces, the probability that some two chains share a state is below $5\cdot 2^{39-256}$. Otherwise the tries succeed independently with probability $2^{-12}$, and all fail with probability at most $`e^{-256}<2^{-369}`$.

(d) $\Delta^{14}\ne 0$ gives uniqueness, and (a) gives $(o',o)\ne(O',O)$. By the definition of $y_0$ and (b), $`\sum_{r<10}\alpha^r(H+H_{\chi}^{*})(r)=\delta(\chi)`$. ∎

V′ evaluates $\mathbf{S}$ and $\mathbf{T}$ at $\omega$ by adding up words first and unpacking afterward. Let $\phi$ be the 256th power on $E$, and $d_j$ the basis of $K$ dual to $X^j$ under the trace to $F$. Byte $j$ of a word $w$ is $`\sum_{i=-3}^4\phi^i(d_jw)`$, and $\lambda_r$ has coefficients in $F$. So

```math
\sum_{r,e}\lambda_r(\omega)\beta_e\,\mathrm{byte}_j(w_{r,e})=\sum_i\phi^i(d_j)\,\phi^i\Big(\sum_{r,e}\lambda_r(\phi^{-i}\omega)\phi^{-i}(\beta_e)w_{r,e}\Big).
```

V′ unpacks in this way for the four words of one round, where V does so for all forty.

## C. Round errors with lists, and zero knowledge

### Soundness against a list

Set the trees aside for now, and suppose that a forger is held to a list of possible leaves, fixed before the first challenge. The list may offer many contents at one position. The two linear hashes thin it to at most one per position, with the survivors in all trees lying on lines of one slope, and from there the argument is that of the small case. So the length of the list matters only in the first two rounds, where $G$ and $G'$ have 256 and 192 bits of output to absorb it.

A *list* $\Lambda$ is a finite set of *elements* $(e,x,v)$, each a position with a content. Two elements $(e,x,v)$ and $(e,x',v')$ of one tree are a *pair*, and if $x\ne x'$ the pair's *slope* is $(v+v')/(x+x')$. Fix an honest $\kappa$. We say that $\mathrm{Ext}(\Lambda)$ holds if the state $s^1$ of some slope extends to a valid witness, so that a preimage can be extracted from the list. Ext reads only the position and block 0 of each element.

A *transcript* of $i\le 5$ rounds consists of $ch_1,\ldots,ch_i$ and the messages between them, which are in turn $(R,n_2)$, $(P,A_0,\ldots,A_4,n_3)$, $(o,n_4)$ and $y$. An element $(e,x,v)$ *passes* if $G'(G(v)+xR)=P_e$. An *opening* is a tuple of passing elements $(e,x_e,v_e)\in\Lambda$, one per tree, at the $x$ given by $ch_3$.

The event $`\mathrm{B}_i`$ says that the forger was lucky in round $i$. It requires $ch_2,\ldots,ch_i$ to be good, and the following.

- $`\mathrm{B}_1`$: $G$ vanishes on a nonzero sum of two slopes, or of two contents at one position.
- $`\mathrm{B}_2`$: (a) $G'$ vanishes on a nonzero value $G(v+v')+(x+x')R$ of a pair, or (b) a slope with an invalid witness has $G=R$ and $\sum_k\alpha^kC_k=0$.
- $`\mathrm{B}_3`$: an opening has $`Z([v],\Delta)=\sum_{i<5}A_i\Delta^{16-2^i}`$.
- $`\mathrm{B}_4`$: an opening has $\delta(\chi)=0$, with $o'$ solved as in Lemma 4(d).
- $`\mathrm{B}_5`$: an opening has $`H(\omega)=H_{\chi}^{*}(\omega)`$, with the same $o'$.

$\mathrm{Bad}(\Lambda,tr)$ holds if $`\mathrm{B}_i`$ holds for some round $i$ of the transcript $tr$. For a fixed list, Bad is a *bad challenge function* in the sense of [Baum et al.](https://eprint.iacr.org/2023/996) (Definition 13), from which they define round-by-round knowledge soundness. Both Bad and Ext are monotone: they stay true when $\Lambda$ grows. If V accepts with its leaves in $\Lambda$, then $`\mathrm{B}_3`$ holds, and if V′ does, then $`\mathrm{B}_5`$ holds.

**Lemma 5 (round errors).** Let $\Lambda$ have at most $\Pi$ pairs. Suppose that neither $\mathrm{Ext}(\Lambda)$ nor $\mathrm{Bad}(\Lambda,tr)$ holds, for a transcript $tr$ of $i-1$ rounds. For every next message, a uniform $ch_i$ makes $`\mathrm{B}_i`$ true with probability at most $\varepsilon_i$, where

```math
\varepsilon_1=\binom{\Pi+1}{2}\frac{24^2}{2^{256}},\quad\varepsilon_2=\frac{\Pi}{2^{198}}+\frac{19}{2^{134}},\quad\varepsilon_3=\frac{16}{2^{132}},\quad\varepsilon_4=\frac{4}{2^{133}},\quad\varepsilon_5=\frac{18}{2^{135}}.
```

*Proof.* If an earlier challenge is not good, there is nothing to show. The zero bits of a good challenge are independent of the other bits that are read, so they contribute factors $2^{-6}$, $2^{-12}$, $2^{-5}$ and $2^{-7}$ in rounds 2 to 5.

Round 1. There are at most $\binom{\Pi}{2}+\Pi$ sums. If all $Y_k$ of a nonzero sum vanish, $G$ returns $\mu\ne 0$. Otherwise both coordinates of $G$ are nonconstant polynomials of degree at most 24, in the independent $g_0$ and $g_1$.

Round 2. For $w\ne 0$, $G'(w)=0$ forces $w_3\ne 0$ and $\gamma_i=w_i/w_3$, which is one value of $\gamma$ in $2^{192}$. Outside $`\mathrm{B}_1`$, at most one slope has $G=R$. If its witness is invalid, $\sum_kY^kC_k$ is a nonzero polynomial of degree at most 19, and $\alpha$ is uniform.

Round 3. Let $S_e$ be the set of passing elements of tree $e$, which is fixed before $ch_3$. Any two of them have $G'(G(v+v')+(x+x')R)=0$, and so $G(v+v')=(x+x')R$ outside $`\mathrm{B}_2`$(a). Outside $`\mathrm{B}_1`$ this forces $x\ne x'$, and their slope is the unique slope $\Theta$ with $G(\Theta)=R$.

If every $S_e$ has at most one member, then at most one $x$ has an opening. Otherwise $\Theta$ exists. Its witness is invalid because Ext fails, and $\sum_k\alpha^kC_k\ne 0$ outside $`\mathrm{B}_2`$(b). We may assume that no $S_e$ is empty, and put $r_e=v+x\Theta$, which is the same for every member of $S_e$. By Lemma 3, $`\mathrm{B}_3`$ then makes $\Delta(x)$ a root of a fixed polynomial of degree exactly 16. So at most 16 of the $2^{120}$ vectors $x$ qualify.

Rounds 4 and 5. As we just saw, each position has at most one passing element, so there is at most one opening. Good challenges give $\alpha,\Delta\ne 0$, and Lemma 4(d) applies. Outside $`\mathrm{B}_3`$, $\delta$ is nonzero and has at most 4 roots. Outside $`\mathrm{B}_4`$, $`H+H_{\chi}^{*}`$ is nonzero, is fixed before $ch_5$ and has at most 18 roots, and $\omega$ is uniform. ∎

The bound $\varepsilon_3=2^{-128}$ is tight, since a forger can make 16 vectors $x$ pass without knowing the secret.

*Proof sketch.* Commit to lines with an invalid slope. In terms of $y=1/\Delta$, the equation of round 3 sets a nonzero constant equal to an additive polynomial of degree 16, whose five coefficients the forger chooses through $A_0,\ldots,A_4$. Choose them so that the solutions are a coset, without 0, of a 16-element additive subgroup of the bytes. Each solution $y$ is $\Delta(x)^{-1}$ for $x=(1/y,0,\ldots,0)$. ∎

### Zero knowledge

Each algebraic value in a signature has a mask of its own. The intercepts hide the opened leaves, the pad $\mu$ hides $R$, and $u_0,\ldots,u_3$ hide $A_0,\ldots,A_3$.

**Lemma 6 (zero knowledge).** Fix a valid $W$ and any $g_0,g_1,\alpha,\gamma,x$.

(a) The map from $`(\mu,u,\zeta,r_0,\ldots,r_{14})`$ to $`(v_0,\ldots,v_{14},R,A_0,\ldots,A_3,\zeta)`$ is a bijection, and $`(v,R,A_{<4},W)`$ fixes the content part of $\Theta$.

(b) For uniform signing randomness, $`(R,P_0,\ldots,P_{14},A_0,\ldots,A_4)`$ is uniform.

*Proof.* (a) Both sides have 840 words, so it suffices to invert the map. The entries of $[r]=[v]+\Delta\Theta$ for witness bytes follow from $v$ and $W$, and so do all the $\varphi_i$. Then $A_0$ gives $u_0$. Since squaring is a bijection, $A_i$ gives $u_i$ once $`[u_{i-1}]_r=[u_{i-1}]_v+\Delta u_{i-1}`$ is known. Last, $R$ gives $\mu$, and $r_e=v_e+x_e\Theta$.

(b) Fix all the randomness except the following parts, taken in order. $A_4$ is a bijection of the $u_3$ words of $r_0$, as $\beta_0=1$. Each $A_i$ with $`i<4`$ is a bijection of $u_i$, then $R$ of $\mu$, and $P_e$ of the first three $\mu$ words of $r_e$. No value depends on a part listed after its own. ∎

All of this protects a single opening. Two openings of one line at different $x$ give $\Theta$, and with it the secret. That is why the randomness depends on the key, the build, the message and $\rho$, and why Sign takes the least good counters: a second good counter would give a second challenge for the same lines.

## D. List binding

An attacker with $2^{128}$ queries can find about $2^{63}$ collisions among 192-bit labels. Three inputs with one label, though, only begin to appear at about that many queries. Until they do, each of the ten hash calls on a path has at most two versions, so a position has at most $2^{10}$ contents under a given root. Lemma 5 easily absorbs a list of that length. [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) build arguments on this weaker kind of binding, and Kim, Lee and Son use it to shorten signatures from [MPC-in-the-head](https://eprint.iacr.org/2024/1004) and [VOLE-in-the-head](https://eprint.iacr.org/2025/1077).

The difficulty is that Lemma 5 needs the list to be fixed before the challenges. An attacker can write a label into a tree with nothing beneath it, learn the challenges, and only then look for an input with that label. We call a success a *late link*. With many trees waiting at once, late links come about as cheaply as collisions, so we cannot rule them out. Chiesa and Yogev meet a similar obstacle in shortening the digests of succinct arguments, both in [their tight analysis of Micali's construction](https://eprint.iacr.org/2021/188) and in [a subquadratic one](https://eprint.iacr.org/2021/281).

We charge only for the late links that help. A late link can finish a forgery only for an attempt that is one link short of winning, so we count those attempts. Imagine that the data which the link would supply had been in the list all along, as a *wildcard*. For fixed wildcards the list is again fixed in advance, and Lemma 5 says that very few attempts are lucky. Their number has so thin a tail that we can afford a union bound over every possible choice of wildcards. An induction deals with attempts that use two late links, and three are too unlikely to matter. In the end a query has at most $2^{51}$ useful labels to hit, out of $2^{192}$, which makes it a worse bet than trying another challenge.

### The log of queries

An *entry* is a point with an output. *Tree entries* have the addresses of levels 0 to 9, and at level 5 the two zero words. *Chain entries* have $e=15$ and a *class* $(\tau,i)$, which names a step of the challenge chains. In order, the classes are $(1,0),\ldots,(1,6)$, $(2,0)$, $(3,0),\ldots,(3,6)$, $(4,0)$ and $(5,0),\ldots,(5,4)$.

Fix a table $ak\mapsto\kappa$ of honest keys and any set $D_0$ of tree entries, which in Section E will be the paths of honest signatures. At each step $t\le Q$, a point is chosen as a function of the past and gets a uniform output. Adding this entry gives the *log* $D_t$.

A *logged transcript* is a sequence of chain entries in consecutive classes, each output being the next state. It starts in class $(1,0)$ with an honest $ak$ as the state, and has the verifier's padding, a single $f$ in round 1, and $f=0$ in rounds 2, 3 and 5. Bad reads its complete rounds. A *commitment* $\mathsf{r}$ is a logged transcript that ends in class $(1,6)$, so that its inputs fix $\kappa$, $m$, $f$ and fifteen roots. Commitments are the attempts that we count.

Two events stop the analysis.

- **Long:** the output of a chain entry equals the output of an older entry of its class, or the state of an older entry of the next class, whatever their $f$.
- **Triple:** three tree entries share an address and a label.

Each older entry offers one value to hit, so $\Pr[\mathrm{Long}]\le\binom{Q}{2}/2^{256}$. Without Long, a chain entry has at most one predecessor, which is older. A new entry therefore creates at most one logged transcript, and that transcript ends at it.

### Descents and wildcards

We read a commitment's list out of the log by following labels down from its roots. In an input at level $l\ge 1$, the *slot* for a position $\mathsf{p}$ is the three words that hold the label of level $l-1$ on the path from $\mathsf{p}$. Entries $z_l,\ldots,z_i$ at addresses $`\mathsf{a}_l(\mathsf{p},f),\ldots,\mathsf{a}_i(\mathsf{p},f)`$ are *linked* if the label of each is in the slot of the entry above it. A *descent* of $\mathsf{r}$ to level $i$ is a linked sequence $z_9,\ldots,z_i$ that has the commitment's $f$, and its root for that tree as the first label.

For $`\mathsf{a}=\mathsf{a}_l(\mathsf{p},f)`$, the set $`\mathrm{Reach}_t(\mathsf{r},\mathsf{a})`$ holds the labels that $\mathsf{r}$ expects at that address. If $l=9$, this is the root. Otherwise it is the slots for $\mathsf{p}$ in the last entries of the descents in $D_t$ to level $l+1$, and it depends on $\mathsf{p}$ only through $\mathsf{a}$. Without Triple, a position has at most $2^{10-i}$ descents to level $i$, so Reach has at most $2^{9-l}$ values. A new tree entry *attaches* to $\mathsf{r}$, making a late link, if its label is in $`\mathrm{Reach}_{t-1}`$. This has probability at most $2^{9-l-192}\le\pi=2^{-183}$.

A *wildcard* is a position together with blocks $0,\ldots,j$ of a content. It is *full* if $j=5$, and *partial* if $`j<5`$. Partial wildcards stand for late links among the hash calls of a single leaf. There are fewer than $2^{3471}-1$ wildcards. A set $V$ of them has *size* $c=(a,b)$ if it has at most $a$ full and $b$ partial members, so at most $2^{3471(a+b)}$ sets have that size.

The list $\Lambda_t(\mathsf{r},V)$ holds the contents of the descents to level 0 in $D_t$, the full wildcards, and each partial wildcard completed by the blocks of a descent to level $j+1$ at its position. It grows with $t$ and $V$, and without Triple it has at most $2^{18}+a+2^9b$ elements per tree. Let $\varepsilon(c)=\max_i\varepsilon_i$ at $\Pi=15\binom{2^{18}+a+2^9b}{2}$. With no wildcards, $`\Pi<2^{39}`$ and $\varepsilon(0,0)=2^{-128}$.

A commitment is *$`V`$-lost* at time $t$ if $\Lambda_t(\mathsf{r},V)$ is Bad for some logged transcript that extends it, and is not Ext. The loss is ours: a logged forgery from which we cannot extract a preimage has an $\emptyset$-lost commitment. The next lemma trades a late link for a few more wildcards.

**Lemma 7 (undoing a link).** Let $z$ be the input of a new tree entry of level $l$, added at step $t$. Let $V$ have size $c=(a,b)$, and let $`D_{t-1}`$ have no Triple. There is a set $\Omega$ of wildcards, fixed before the output and the same for all commitments, such that $V\cup\Omega$ has size

```math
\mathrm{nx}_l(c)=\begin{cases}(a+4^{l-5}2^l+2^{l-1}b,\ b)&\text{if }l\ge 5,\\(a,\ b+2^l+\lfloor 2^{l-1}\rfloor b)&\text{if }l<5.\end{cases}
```

If a commitment is $V$-lost at time $t$ and not at $t-1$, then $z$ attaches to it, and it is $(V\cup\Omega)$-lost at $t-1$.

*Proof.* $\Omega$ collects the data beneath $z$. Put $l'=\min(l,5)$, and take each position under the address of $z$ and each linked sequence $z=z_l,\ldots,z_i$ whose lower entries are in $`D_{t-1}`$. If $i=0$, put into $\Omega$ the wildcard whose blocks $0,\ldots,l'$ are read from the sequence. If $1\le i\le l'$, put in each wildcard whose blocks $0,\ldots,l'$ are read first from a partial wildcard of $V$ at that position with $j=i-1$, and then from the sequence. There are at most $4^{\max(l-5,0)}2^l$ of the first kind, and at most $2^{l-1}$ of the second per partial wildcard.

A descent meets each level once. So in a descent that contains $z$, the part above $z$ lies in $`D_{t-1}`$, and $z$ attaches. If $z$ does not attach, the commitment's list and transcripts are unchanged.

Suppose that it attaches. A new element uses a descent through $z$. Its blocks up to $l'$ are a member of $\Omega$, which is full if $l\ge 5$ and is otherwise completed by the part above $z$. So $`\Lambda_t(V)\subseteq\Lambda_{t-1}(V\cup\Omega)`$, and Bad passes to the larger list.

It remains to see that the larger list is not Ext. The sequence behind a member of $\Omega$, joined to a descent above $z$, is a descent in $D_t$. It yields an element of $\Lambda_t(V)$ with the same position and block 0, and Ext reads nothing else. So Ext of $`\Lambda_{t-1}(V\cup\Omega)`$ would imply Ext of $\Lambda_t(V)$. ∎

### Counting lost commitments

**Lemma 8 (tail).** Let $0\le J_t\le\Gamma$ and $\mathbb{E}[J_t\mid\text{past}]\le\theta\Gamma$ for $t\le Q$, and let $3\cdot 2^dQ\theta\le s$ with $d\ge 0$. Then $\Pr[\sum_tJ_t>s\Gamma]\le 2^{-ds}$.

*Proof.* Let $\Gamma>0$ and $y=3\cdot 2^d$. Convexity gives $\mathbb{E}[y^{J_t/\Gamma}\mid\text{past}]\le 1+\theta(y-1)\le e^{\theta y}$. By Markov's inequality, the probability is at most $e^{Q\theta y}y^{-s}\le(e/y)^s$. ∎

**Theorem 9 (list binding).** For $Q\le 2^{128}$ classical queries and every $D_0$, the probability that some commitment is $\emptyset$-lost at time $Q$, and that neither Long nor Triple occurs, is at most

```math
\frac{Q}{2^{128}}+\frac{\binom{Q}{4}}{2^{549}}+\frac{90}{2^{200}}.
```

*Proof.* Stop before the first Long or Triple. Let $\nu^j(V)$ count the commitments that, at some time so far, were $V$-lost with fewer than $j$ attachments. We will bound it by a threshold $\Gamma_j$. For $c=(a,b)$ put $n=3471(a+b)+200$, so that a failure probability of $2^{-n}$ pays for a union bound over all sets of size $c$. Put

```math
s_0(c)=\max\big(\lfloor n/8\rfloor+1,\ 768(\lfloor 2^{128}\varepsilon(c)\rfloor+1)\big),\qquad s_1(c)=\lfloor n/56\rfloor+6,
```

```math
\Gamma_0=0,\qquad\Gamma_{j+1}(c)=s_0(c)+s_1(c)\big(\Gamma_j(\mathrm{nx}_4c)+\Gamma_j(\mathrm{nx}_9c)\big).
```

*Claim.* $\nu^j(V)\le\Gamma_j(c)$ at all times and for all $V$ of size $c$, except with probability $\phi_j2^{-200}$, where $\phi_0=0$ and $`\phi_{j+1}=3+2\phi_j`$.

For $j=0$ nothing is counted. For $j+1$, stop also when the claim for $j$ fails at $`\mathrm{nx}_4c`$ or $`\mathrm{nx}_9c`$, which costs $2\phi_j2^{-200}$, and fix $V$. A commitment is newly counted only when it becomes $V$-lost, which happens at a step of one of two kinds.

A step that adds a chain entry changes no list. It adds at most one transcript, through one commitment, whose list is fixed before the output. If that list is Ext, the commitment is not lost. Otherwise a commitment that is not yet lost has a shorter transcript that is not Bad, and by Lemma 5 the step loses it with probability at most $\varepsilon(c)$. By Lemma 8 with $\Gamma=1$ and $d=8$, these steps add at most $s_0$ to the count, except with probability $2^{-n}$.

At a step that adds a tree entry, Lemma 7 shows that the newly counted commitments are among those already counted in $\nu^j(V\cup\Omega)$. The set $V\cup\Omega$ has size $`\mathrm{nx}_4c`$ if $`l<5`$ and $`\mathrm{nx}_9c`$ otherwise, since $`\mathrm{nx}_l`$ grows with $l$ in each range. So the number of candidates is at most $\Gamma$, the value of $\Gamma_j$ at that size, and the entry attaches to each with probability at most $\pi$. As $3\cdot 2^{56}Q\pi\le 6$, Lemma 8 with $d=56$ shows that each of the two ranges of levels adds at most $s_1\Gamma$, except with probability $2^{-n}$. A union bound over these three failures and all sets $V$ gives $3\cdot 2^{-200}$, which proves the claim.

Now stop when the claim for $j=2$ fails at one of the ten sizes $`\mathrm{nx}_l(0,0)`$, which costs $10\phi_22^{-200}=90/2^{200}$. A commitment made at one step gets attachments at three given later steps with probability at most $\pi^3$, and this sums to $\binom{Q}{4}\pi^3$. If no commitment gets three, then a lost one makes $\nu^3(\emptyset)>0$. A step that adds a chain entry is the first to do so with probability at most $2^{-128}$. For a step that adds a tree entry of level $l$, the probability is at most $`2^{9-l}\Gamma_2(\mathrm{nx}_l(0,0))/2^{192}\le 2^{-141}`$. The script [bounds.py](../../code/signing/aes-line-signatures/bounds.py) computes these ten thresholds in exact integers (Section H). ∎

The proof uses only three things about the protocol: the bounds of Lemma 5, that Bad and Ext are monotone, and that Ext reads only positions and blocks 0. So the theorem holds for any public-coin protocol with these properties whose *first* message is these trees. It fails if a challenge comes before them. In outline, let the prover commit that challenge in every leaf, and let the verifier check one leaf. A list fixed in advance is very unlikely to hold the challenge, yet a prover who builds the trees afterward always passes.

## E. From the real game to a key-free game

Sections C and D let us read a preimage out of a forger's queries. To turn this into an inverter, we must answer signing requests without the secret. As usual for Fiat–Shamir, we pick the challenges first, make up an opening that fits them, and program the oracle to agree. What keeps the proof manageable is that the paths of all $q$ signatures can be drawn before the game begins, at *time 0*, without knowing their keys or messages. They become the fixed set $D_0$ of Section D, so signing is never a step in the log.

We get there in three steps, which serve for both theorems. The attacker $\mathcal{A}$ makes $Q$ classical or $T$ sequential quantum queries, the challenger is classical and keeps its history, and $U\le 2^{30}$ and $q\le 2^{94}$. Each step changes the oracle at points that the attacker is unlikely to query, and the next lemma prices such a change. Its quantum half is a form of one-way to hiding, as in the work of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).

**Lemma 10 (switching).** Let two runs have the same attacker, the same challenger and the same randomness $r$, which includes $h$ and everything that the challenger draws. They differ only in how the attacker's queries are answered. In each run, the answer to query $s$ at a point $z$ is a function of $z$, $r$ and the *history*, the classical calls and replies so far. The two functions agree outside a set $S_s$ of points that depends only on $r$ and the history. In the first run, let measuring the input of query $s$ give a point of $S_s$ with probability at most $\theta$, for every $s$. Then the probabilities of an event in the two runs differ by at most $Q\theta$ in the classical case, and their square roots differ by at most $2T\sqrt{\theta}$ in the quantum case. The event may depend on $r$, the history and the attacker's output.

*Proof.* Classically, fix $r$ and the attacker's coins, and suppose that no query of the first run falls in its set. By induction on $s$, the runs have the same history and the same input at query $s$, and so the same answer. They therefore end alike, and a union bound over the queries gives $Q\theta$.

In the quantum case, hold $r$ in a register in the state $\sum_r\sqrt{\Pr[r]}\,\vert r\rangle$, which serves only as a control. Defer the attacker's measurements, and let every classical message be copied, in the computational basis, into a history register that is never written again. Then all that happens between query $s$ and the next, the challenger's work included, is one isometry $V_s$, the same in both runs. Query $s$ is a unitary, $U_s$ in the first run and $U'_s$ in the second, which adds the answer to the response register under the control of $r$, the history and $z$. Let $\Xi_s$ project on the basis states with $z\in S_s$, so that $U_s(1-\Xi_s)=U'_s(1-\Xi_s)$.

Let $\Psi_s$ and $\Psi'_s$ be the states of the two runs before query $s$, with $s=T+1$ for the final states. Then $\Psi_1=\Psi'_1$, and

```math
\Vert\Psi_{s+1}-\Psi'_{s+1}\Vert\le\Vert(U_s-U'_s)\Psi_s\Vert+\Vert U'_s(\Psi_s-\Psi'_s)\Vert\le 2\Vert\Xi_s\Psi_s\Vert+\Vert\Psi_s-\Psi'_s\Vert.
```

The number $\Vert\Xi_s\Psi_s\Vert^2$ is the probability that measuring $r$, the history and the input gives a point of $S_s$. The first two are classical in the run itself, so this is at most $\theta$. Hence the final states are at distance at most $2T\sqrt{\theta}$. The event is a projector, the square root of its probability is the norm of the projected final state, and these norms differ by at most that distance. ∎

We first set aside some coincidences. The challenger raises a *flag* if:

- two seeds, or two values $kc$, are equal;
- two different honest hash calls of the chain $`\mathrm{ch}_0`$ at one address have equal outputs;
- the range of a counter is exhausted; or
- a new signature is about to make a hash call, in its trees or in the chains of rounds 1 to 3, that agrees with one of an earlier signature: in address and block for a leaf, in the whole point for a node, or in the point up to the counter word for a chain.

At a flag the challenger halts, answers later queries with 0 and counts a win, which can only help the attacker.

### Step 1: fresh randomness

The attacker is unlikely to query a seed, so whatever is derived from one might as well be random. Answer the challenger's hash calls with $e=15$ and $`\tau\in\{6,7\}`$ from an independent random table per seed. The real game is the same run, with the attacker's queries at those points also sent to the tables. In the new run the seeds are distinct and otherwise unread, so Lemma 10 applies with $\theta=U/2^{256}$.

Different keys read different cells of the tables, so their pairs $(pid,\xi)$ are independent and uniform among the zero-free pairs, and Other is independent of them. Without a flag, equal $ak$ means equal $(gid,\kappa)$, so different signers also read different cells, and their $kc$ are uniform. Repeat the argument for $\tau=8$, with the $kc$ in place of the seeds. Now the $k$-th distinct call of Sign uses fresh signing randomness, which we draw at time 0, and repeated calls are answered from the history.

### Step 2: programming

Next we let the signer choose the outputs of its own hash calls. The attacker can notice only by querying one of their points before the signature is issued, and every such point has at least 292 random bits. Against a quantum attacker this is *adaptive reprogramming*, which [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) bound tightly, and which [Jaeger](https://eprint.iacr.org/2024/797) derives from one-way to hiding. We too derive it that way, one layer of hash calls at a time, since each layer's inputs depend on earlier outputs.

There are 25 *layers*: levels 0 to 9, and then the 15 classes of rounds 1 to 3. In classes $(2,0)$ and $(3,6)$, the points for all $2^{64}$ counter values belong to the signature. In game $`\mathsf{G}_i`$, each signature's outputs in the first $i$ layers are uniform values drawn at time 0, and a query at such a point of an issued signature gets the stored value. So $`\mathsf{G}_0`$ is the game of Step 1.

To pass from $`\mathsf{G}_{i-1}`$ to $`\mathsf{G}_i`$, let $Z_k$ be the set of points of signature $k$ in layer $i$, and let $c_k$ be its signing randomness together with its outputs in earlier layers. We do not yet know what it will sign, so let $`\hat{Z}_k`$ be the union of $Z_k$ over all keys and messages, a function of $c_k$ and the keys. A given point lies in $`\hat{Z}_k`$ with probability at most $`\hat{p}_i`$:

| Layer | What is random in the point | $`\hat{p}_i`$ |
|-|-|-|
| Levels 0 to 5 | $f$, a salt or label, and at least seven words of $r_e$ | $U2^{-676}$ |
| Levels 6 to 9 | $f$ and four labels | $2^{-804}$ |
| Class $(1,0)$ | $f$ and four words of the roots | $2^{-292}$ |
| The rest of round 1 | $f$, the state and at least one word of the roots | $2^{-356}$ |
| Round 2 | the state and, by Lemma 6(b), four words | $U2^{-512}$ |
| Round 3 | at least 249 bits of the state and, likewise, at least seven words | $U2^{-512}$ |

Call a point *pending* if it lies in $`\hat{Z}_k`$ for a signature that is not yet issued, and let $`\mathsf{G}'_{i-1}`$ and $`\mathsf{G}'_i`$ be the two games changed to answer 0 at pending points. Neither $`\mathsf{G}_{i-1}`$ nor $`\mathsf{G}_i`$ reads $c_k$ before signature $k$ is requested, so both changes have $`\theta=q\hat{p}_i`$.

The two primed games have the same distribution. To see this, fix all $c_k$, and hold each value $h(z)$ of layer $i$, and each stored output, in a register in uniform superposition. Let $\mathcal{W}$, controlled by the history, swap $h(z)$ with the stored output of $z$ at all points $z$ of issued signatures. Without a flag, these points are distinct. Then the state of $`\mathsf{G}'_{i-1}`$ is always $\mathcal{W}$ applied to that of $`\mathsf{G}'_i`$. Indeed, queries and reads correspond under $\mathcal{W}$. And the swaps that are added with signature $k$ leave the state unchanged, because $Z_k$ was pending, so that $`\mathsf{G}'_i`$ has not touched their registers.

Summed over the layers, the losses are at most $`2.01\,qQ/2^{292}`$, or $`4.1\,T\sqrt{q/2^{292}}`$ in the quantum case.

### Step 3: hiding the unopened leaves

In $`\mathsf{G}_{25}`$ all challenges are stored values, independent of the signing randomness. So by Lemma 6(a) we may draw $`(v,R,A_{<4},\zeta,f)`$ at time 0, and compute the signing randomness from them once the key is named. The secret now matters only through the unopened leaves, and their salts put them out of the attacker's reach.

A signature's *open* points are those of its 150 hash calls on the opened paths and of its chains, and its other points are *hidden*. Its *shown* labels are those on the paths and their siblings. Game $`\mathsf{G}_{26}`$ answers queries at hidden points from $h$. Game $`\mathsf{G}^{*}`$ also ignores flags between signatures, and lets the earliest signature answer at a shared point. The two agree until such a flag. So a win in $`\mathsf{G}_{26}`$ is no more likely than a flag or a win in $`\mathsf{G}^{*}`$. For the switch from $`\mathsf{G}_{25}`$, let $`\mathsf{G}_{26}`$ be the first run of Lemma 10. Both games answer 0 after a flag, so the set is empty from then on, and $\theta$ is at most the probability that a query in $`\mathsf{G}^{*}`$ is a hidden point, with no flag on a leaf so far.

To bound it, fix the keys and all the values drawn, except the salt slopes $\zeta$ and the unshown labels, which $`\mathsf{G}^{*}`$ never reads. By Lemma 6(a) this fixes every block of every leaf, and so it decides the flags on leaves. Without such a flag, a point for the leaf $(e,x')$ agrees in $f$ and block with at most one issued signature. To be a hidden point of that signature, it needs $x'\ne x_e$, and its first three words must equal either the opened salt plus $(x'+x_e)\zeta$ or an unshown label of a level below 5. This has probability $2^{-192}$. A node off the path has four unshown children, so a point for a node is hidden with probability at most $q2^{-768}$. A point is of one kind or the other, so $\theta=2^{-192}$.

### The key-free game

$`\mathsf{G}^{*}`$ reads no secret. It assembles a signature from values drawn at time 0, and computes $P_e$ and $A_4$ as V does. The key and the message enter only $A_4$ and the input of class $(1,0)$. So the $150q$ path entries, which are our $D_0$, exist at time 0 and are independent of $h$, as are the shown labels and chain states of all $q$ signatures. We make the hash calls for $gid$, and the $3U$ honest ones of $`\mathrm{ch}_0`$, at time 0 as well. A point that is queried before its signature is issued simply has two entries.

The address salt spreads the signatures out, so that only a small share of them use any one address in the trees. Put $M=2q/2^{36}+256$, and let **Fail** be the event of a flag, of more than $M$ signatures with one $f$, or of a Triple in $D_0$. In $`\mathsf{G}^{*}`$ its parts have these bounds.

- Flags on seeds, randomness keys and $`\mathrm{ch}_0`$ cost $5\binom{U}{2}/2^{256}$, and exhausted counters cost less than $2^{-300}$.
- A flag in class $(1,0)$ needs equal $ak$, and costs $qq_1/2^{293}$. Other chain and node inputs cost $q^2/2^{356}$, and blocks of leaves cost $`\binom{q}{2}\,23040/2^{484}<q^2/2^{470}`$.
- The number $X$ of signatures with a given $f$ has $\mathbb{E}[2^X]\le e^{q/2^{36}}$, so some $f$ has more than $M$ with probability at most $2^{36-256}$.
- Otherwise at most $75qM^2$ triples of entries share an address. Labels are independent of addresses, so a Triple costs $`75qM^2/2^{384}<2^{-165.7}`$.

Even with the terms $90/2^{200}$ and $348/2^{256}$ that the two theorems will add, the sum is below the *constant term*

```math
fl=\frac{qq_1}{2^{293}}+\frac{3U^2}{2^{256}}+2^{-164},
```

which is under $2^{-134.9}$ for $q_1\le 2^{64}$.

A forger may borrow paths from honest signatures, which is why descents may use $D_0$. But it can hardly borrow their challenges, since its chain starts from a new message. Call an entry *fresh* if $h$ answered it, at a point other than the honest hash calls of $`\mathrm{ch}_0`$. Let **Cross** be the event that a fresh chain output equals the state of one of the $q$ signatures in the next class, or that a fresh output of $`\mathrm{ch}_0`$ equals an honest output at its address.

**Lemma 11 (a forgery is logged).** In a win of $`\mathsf{G}^{*}`$ without Fail and Cross, the verifier's hash calls for the challenges form a logged transcript of fresh entries. The list $\Lambda(\mathsf{r},\emptyset)$ of its commitment, read in $D_0$ and the fresh entries, is Bad for that transcript.

*Proof.* If $(gid',\kappa')$ were not the honest pair, then the last hash call of $`\mathrm{ch}_0`$ that differs from the honest one would have the honest output, which is a flag or Cross. The point of class $(1,0)$ holds $ak$ and an unsigned $m$, so its entry is fresh. If the chain ever reached an open point, then at the first one a fresh output would equal a signature's state, which is Cross. The entries on the paths are fresh or in $D_0$, and they form descents. So $`\mathrm{B}_3`$ or $`\mathrm{B}_5`$ holds. ∎

**Lemma 12 (key term).** The probability that a simulator of $`\mathsf{G}^{*}`$ outputs a valid witness for the forged key is at most $`(U/p)\,\mathrm{Adv}^{\mathrm{ow}}(\mathcal{B})`$, for an inverter $\mathcal{B}$ of the same cost.

*Proof.* $\mathcal{B}$ uses its instance $(pid,\eta)$ for a uniformly chosen key. With probability $p$ the instance comes from a zero-free pair. It then has the distribution that Gen gives, and the choice of key is independent of the run. Lemma 2 turns the witness into a preimage. ∎

## F. Classical security

Barring Fail and Cross, a forgery in the key-free game has a Bad list, and by Theorem 9 the attacker is unlikely to reach a Bad list that yields no witness. It remains to add up the errors.

**Theorem 13 (classical unforgeability).** For $Q\le 2^{128}$, $U\le 2^{30}$ and $q\le 2^{94}$, an attacker with $Q$ classical queries wins $\mathrm{EUF}(U,q,q_1)$ with probability

```math
\mathrm{Adv}^{\mathrm{euf}}\le\frac{U}{p}\mathrm{Adv}^{\mathrm{ow}}(\mathcal{B})+\frac{Q}{2^{128}}+\frac{\binom{Q}{2}}{2^{256}}+\frac{\binom{Q}{3}}{2^{384}}+\frac{(3U+q)Q}{2^{256}}+\frac{Q}{2^{169}}+fl.
```

The inverter $\mathcal{B}$ runs $\mathcal{A}$ once and makes $U$ keys. For each of the $q$ signatures it draws about $2^8$ values and does the field work of one verification. At the end it scans its log and makes at most $2^{39}$ encryptions.

*Proof.* Steps 1 to 3 cost $Q(2U/2^{256}+2.01q/2^{292}+2^{-192})$. In $`\mathsf{G}^{*}`$, given everything drawn at time 0, the fresh entries form the log of Section D. Cross costs $(q+U)Q/2^{256}$.

Outside Fail, a Triple has at least one fresh entry. With three, it costs $\binom{Q}{3}/2^{384}$. With two, the first hits one of at most $M$ labels of $D_0$ at its address and the second repeats it, which costs $\binom{Q}{2}M/2^{384}$. With one, that entry hits the label of a colliding pair in $D_0$. We expect at most $75qM/2^{192}$ such pairs, so this costs $75qMQ/2^{384}$.

Outside these events, Long and the event of Theorem 9, the forgery's commitment is not lost. Its list is Bad by Lemma 11, so it must be Ext. $\mathcal{B}$ writes out the list and tests every pair. To keep its simulation short, it draws $n_2$ and $n_3$ directly from their distribution, and the entries for other counter values on demand. Finally, $\binom{Q}{4}/2^{549}\le Q/2^{169.5}$, and with the terms below $Q/2^{191}$ this sums to less than $Q/2^{169}$. ∎

The last two linear terms are together below $Q/2^{161}$, which gives the short form at the top of this page.

## G. Quantum security

In one respect the quantum case is easier. Grover search finds a lucky challenge in about $2^{64}$ queries, so we only need a bound up to there. And a collision among 192-bit labels also takes about $2^{64}$ quantum queries, the cube root of $2^{192}$, by the algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002), which is optimal. So we can afford to charge for every collision that the attacker finds and every late link, and we have no need of wildcards or Theorem 9.

What we lack is a log, since queries in superposition cannot be written down. The *compressed oracle* of [Zhandry](https://eprint.iacr.org/2018/276) supplies one, by simulating the random function exactly with a superposition of small databases. [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) show how to reason about it by classical counting: if one new entry rarely changes a property of the database, then the property is hard to bring about. Lemma 14 is a bound of that kind. It is a form of the lifting lemma of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), who apply theirs to succinct arguments with round-by-round soundness, and its first part is Lemma K4c of [our toolkit](../quantum-proofs/quantum-oracle-kit.md). [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) state a variant of Chung et al.'s bound, with 10 in place of our 6 (Theorem 2.4), and prove the second part (Lemma 2.6). They use both to extract from the database for protocols with one challenge that commit by a Merkle tree (Theorem 5.2). For FAEST itself, [Baum et al.](https://eprint.iacr.org/2026/164) analyze version 2 against quantum queries, and [note 000006](../../../000006-faest/README.md#quantum-bounds) version 3.

Fix everything drawn at time 0. Each remaining point has a cell with basis $`\mathcal{Y}\cup\{\bot\}`$, where $\mathcal{Y}=K^4$, which starts in the uniform superposition $\varphi$ over $\mathcal{Y}$. Let $\mathsf{d}=\varphi-\bot$, and conjugate every cell by the reflection $`S=1-\mathsf{d}\mathsf{d}^{*}`$, which swaps $\varphi$ and $\bot$. An untouched cell now reads $\bot$, so the basis states are *databases*, sets of entries, and they have fewer than $s$ entries before query $s$. In the Fourier basis of the response, a query acts on its cell by $\mathcal{U}=SOS$, where $O$ multiplies by a character on $\mathcal{Y}$ and by 1 on $\bot$.

**Lemma 14 (reaching a set of databases).** Let $\mathcal{X}$ be a set of databases that does not contain the empty one. Suppose that for every database $D$ with fewer than $T$ entries and every point $z$ outside it, the set $L$ of outputs $y$ for which exactly one of $D$ and $D+(z,y)$ is in $\mathcal{X}$ has density at most $\vartheta$. Then the final database, when measured, is in $\mathcal{X}$ with probability at most $6T^2\vartheta$. Moreover, given all classical registers, it contains $n$ entries that were recorded from classical queries, except with probability $2n/2^{256}$.

*Proof.* Write $L$ also for the projector on that set. A trivial character gives $\mathcal{U}=1$. Otherwise $`\mathsf{d}^{*}O\mathsf{d}=1`$, so $`\mathcal{U}=O-\mathsf{d}\mathsf{d}^{*}O-O\mathsf{d}\mathsf{d}^{*}+\mathsf{d}\mathsf{d}^{*}`$. Since $LO(1-L)=0$,

```math
L\mathcal{U}(1-L)=-(L\varphi\,b^{*}+LO\varphi\,\mathsf{d}^{*})(1-L),\qquad b=O^{*}\varphi-\varphi.
```

The matrix with columns $L\varphi$ and $LO\varphi$ has squared norm at most $2\vartheta$. The Gram matrix of $b$ and $\mathsf{d}$ has 2 on the diagonal and $-1$ off it, so its norm is 3. Hence $\Vert L\mathcal{U}(1-L)\Vert^2\le 6\vartheta$. The same holds for $(1-L)\mathcal{U}L$, which is the adjoint of this expression for $`O^{*}`$.

With the input, the character and the other cells fixed, the projector on $\mathcal{X}$ acts on the cell as $L$ or $1-L$. So a query raises the norm of the part in $\mathcal{X}$ by at most $\sqrt{6\vartheta}$, and other steps do not touch the cells. For the last claim, a recorded cell holds exactly $y$ before conjugation, in product with the rest, and $`y^{*}Sy=1-2^{-256}`$. ∎

**Theorem 15 (quantum unforgeability).** For $T\le 2^{63}$, $U\le 2^{30}$ and $q\le 2^{94}$, an attacker with $T$ quantum queries wins $\mathrm{EUF}(U,q,q_1)$ with a probability that satisfies

```math
\sqrt{\mathrm{Adv}^{\mathrm{euf}}}\le\frac{2.6\,T}{2^{96}}+\sqrt{\frac{U}{p}\mathrm{Adv}^{\mathrm{ow}}(\mathcal{B})+\frac{6.01\,T^2}{2^{128}}+fl}.
```

The inverter $\mathcal{B}$ does the work of the one in Theorem 13, with the measured database as its log. In addition, each query costs it one pass over a database of $T$ cells, and one read in superposition from a table of about $2^8q$ entries.

*Proof.* Steps 1 to 3 cost $T(4\sqrt{U/2^{256}}+4.1\sqrt{q/2^{292}}+2/2^{96})\le 2.6T/2^{96}$. In $`\mathsf{G}^{*}`$, fix data at time 0 with at most $M$ signatures per $f$, no Triple in $D_0$ and no flag on $`\mathrm{ch}_0`$. Queries at open points are answered from the history, and leave the cells alone.

Say that a database $D$ has **Col** if two of its tree entries share an address and a label, or one of its tree entries has a label that one of the $q$ signatures shows at that address, or two of its chain entries of one class have equal outputs. Let $\mathcal{X}$ hold the databases with Cross, Col or an $\emptyset$-lost commitment, where transcripts are read in $D$ and descents in $D\cup D_0$. Without Col, predecessors are unique, and each tree entry of $D$ is alone with its address and label. So $D\cup D_0$ has no Triple, and lists have at most $2^{18}$ elements per tree.

We bound $\vartheta$ for each kind of new point. Cross and Col persist as $D$ grows, so let $D$ have neither.

- *A point of a tree, at address $\mathsf{a}$.* Exclude the labels of entries of $D$ at $\mathsf{a}$, the slots for $\mathsf{a}$ in entries of $D$ at the parent address, the roots that commitments expect if $\mathsf{a}$ has level 9, and the shown labels. Each entry of $D$ gives at most one value, so the density is at most $`(T+M)/2^{192}<2^{-128}`$. Any other label makes no Col and does not attach, since the slots in $D_0$ are shown labels. So it changes nothing.
- *A point of a chain.* A lost commitment stays lost. If there is none, exclude the outputs of the point's class, the states of the next class in $D$, and the signatures' states. Any other output creates at most one transcript, and Lemma 5 applies. The density is at most $2^{-128}+(T+q)/2^{256}$.
- *A point of $`\mathrm{ch}_0`$* gives density $U/2^{256}$, and other points change nothing.

So $6\vartheta\le 6.01/2^{128}$. Now take a win without Fail, in which the measured database lies outside $\mathcal{X}$ and contains the verifier's fresh entries, of which there are at most 174. The commitment is not lost, and its list is Bad by Lemma 11. So Ext holds, and $\mathcal{B}$ extracts as before. It simulates $h$ and the entries for the counter values by compressed cells, which is exact. Apply Lemmas 14 and 12. ∎

Between the two theorems lies an attacker that neither covers: one with more than $2^{63}$ queries, of which some are quantum. That is the natural case when the depth of a quantum computation is limited and many machines run in parallel.

## H. Parameters

### Rounds, links and oracle terms

The third round sets the security level. Fifteen trees give 120 bits, the degree costs 4, and grinding adds 12. There is no room for a sixteenth tree, since $e=15$ addresses the chains. At $\Pi=15\binom{2^{18}}{2}\approx 2^{38.9}$, the other errors of Lemma 5 are smaller:

| Round | 1 | 2 | 3 | 4 | 5 |
|-|-|-|-|-|-|
| $\varepsilon_i$ | $2^{-170}$ | $2^{-129.75}$ | $2^{-128}$ | $2^{-131}$ | $2^{-130.8}$ |

For Theorem 9, there are at most $`3840\cdot 6\cdot 2^{3456}<2^{3470.5}`$ wildcards, and every size that the induction reaches has $\varepsilon(c)=2^{-128}$. The number of useful labels at level $l$, which is at most $`2^{9-l}\Gamma_2(\mathrm{nx}_l(0,0))`$, is below $2^{41}$ at levels 0 to 5, and the bound rises to $2^{50.3}$ at the root. Anything up to $2^{64}$ would do.

The *oracle terms* of a theorem are all but its *key term*, $`(U/p)\,\mathrm{Adv}^{\mathrm{ow}}`$. With $q_1\le 2^{64}$, those of Theorem 13 come to 0.93 at $Q=2^{127.4}$, and those of Theorem 15 reach 1 at $T=2^{62.71}$. They barely depend on the number of signatures, up to the $2^{94}$ that the theorems allow, and no party counts signatures. These figures and the next come from [bounds.py](../../code/signing/aes-line-signatures/bounds.py) and [key_terms.py](../../code/signing/aes-line-signatures/key_terms.py).

### The key term

The key term is where the proof is loose. To evaluate it, we give a classical inverter the advantage $t/2^{128}$ in time $t$. We give a quantum inverter the advantage of Grover search, which we estimate as gates times depth over $2^{128}$, with unit constants. The table shows $\log_2$ of the time $t$, or of the queries $T$, at which the key term reaches 1, for $p=0.39$.

| Bits that our reduction guarantees | One key | $2^{30}$ keys | Generic search for one key |
|-|-|-|-|
| Classical | 126.6 | 96.6 | 128 |
| Quantum, table reads free | 42 | 32 | 64 |
| Quantum, table reads charged, $2^{64}$ signatures per key | 27 | vacuous | 64 |

Classically we lose the factor $U/p$. Taking $p=0.535$ adds half a bit, and taking the advantage as $2t/2^{128}$ costs one. Over these four readings, $2^{30}$ keys keep 95.6 to 97.1 bits, and one key keeps 125.4 to 126.4 once the oracle terms are included.

The reading $2t/2^{128}$ is the safer one, and makes the first row 125.6 and 95.6. $\mathrm{Adv}^{\mathrm{ow}}$ counts any preimage, and under an ideal cipher $\eta$ has one more on average, so plain search already succeeds with probability about $2t/2^{128}$ for small $t$. [Dobraunig et al.](https://eprint.iacr.org/2021/692) (Theorem 1) state that bound for an ideal permutation.

The time $t=Q+2^8q$ includes the simulated signatures. For one key with $2^{64}$ of them that adds a harmless $2^{72}$. But for $2^{30}$ keys the term exceeds 1 once $q$ passes about $2^{88}$, or a few bits earlier if field work is charged.

The quantum inverter is much slower than the forger that it runs. It keeps a database of $T$ cells of 17 words in quantum memory. Its passes over the database take $T^2$ gates in all, at a depth of about $T$, so the key term grows as $T^3$. If a read in superposition costs a gate for each entry of the table, then every query takes another $2^8q$ gates, which gives the last row. With $2^{64}$ signatures per key, each doubling of the keys costs that row one bit, so it is vacuous from about $2^{27}$ keys.

Both quantum rows leave out the classical simulation of the signatures. If it is charged as in the first row, at $2^8q/2^{128}$, the entry of 32 bits holds only for $q$ below about $2^{88}$. If the signing calls come one after another and count as depth, then $2^{64}$ of them bring gates times depth to $2^{136}$, and both rows are vacuous even for one key.

FAEST's quantum proof meets the same charge for table reads. For one 128-bit key and $2^{64}$ signatures, the bounds of [note 000006](../../../000006-faest/README.md#quantum-bounds) stay below 1/2 up to $2^{50}$ queries at best, when table reads and prover runs are free, and give nothing when the reads are charged, beside our 42 and 27 bits. They assume that the public key is pseudorandom, where we assume that it is one-way. For an ideal cipher, [its proof paper](../../../000006-faest/faest-v3-security/paper.pdf) bounds classical inversion of this function in $t$ queries by about $7t/(3\cdot2^{128})$ over FAEST's keys, which is close to the reading $2t/2^{128}$ above.

The factor $U$ may be an artifact. Each key has its own $pid$, so an encryption that tests a guess for one key should be of no use against another. [Dobraunig et al.](https://eprint.iacr.org/2021/692) give each user a permutation for this reason, and show that a shared one loses a factor of the number of users. Our bounds take no gain from this, although $\mathcal{B}$ itself evaluates AES only about $U/p+2^{39}$ times. We conjecture that with AES as an ideal cipher whose queries are counted, the factor $U$ goes, and many keys keep about the classical level of one. The theorems are also generous in giving $\kappa$ to everyone. In the use of Section J, only the host, the prover and any co-signers see it.

### Other parameter sets

With its 128-bit key and 192-bit labels, our set meets neither of the [profiles](../../conventions.md#security-bounds) that these notes commonly use. P1 asks for 256-bit keys and digests, and P2 for a round error of $2^{-256}$. Here are the costs of longer labels and of a longer key, for which we have not proved unforgeability.

| | Our set | Ternary trees, 256-bit labels | Rijndael-256 |
|-|-|-|-|
| Hash calls of V; of V′ | 168; 174 | 199; 205 | 292; 300 |
| Signature | 11,055 bytes | 11,535 bytes | 19.7 kB |
| Hash calls to verify the wallet proof, with one signer; with two | 1,211; 1,276 | 1,230; 1,281 | 1,255; 1,344 |
| Device cycles | 72 million | 88 million | about 154 million |
| Device RAM | 18.9 kB | 19.7 kB | about 32 kB |

We [count](../../code/signing/aes-line-signatures/counts.py) the first two rows. The ternary set, which needs no lists, is measured with the programs of Section J. Thus the short labels, together with all of Section D, save 31 hash calls per signer. In verifying the wallet proof they save only 19 or 5, under 2% of that work.

The last column uses Rijndael-256 in the same Even–Mansour form, with 448 S-boxes. Its wallet proof is measured with [a stand-in](../../code/signing/aes-line-signatures/payment/run.sh) for the verifier, which has 300 hash calls and twice our field work. Its device figures come from [a model](../../code/signing/aes-proof-signature-flat-design/counts/line_signature.py) that gives 71 million cycles for our set. The longer key does not improve the oracle terms, but it leaves room for the loose reduction. Even with $2^{30}$ keys, $2^{94}$ signatures and table reads charged, [the estimate above](../../code/signing/aes-line-signatures/bounds.py) gives 60.7 bits for the quantum key term, at $p=(255/256)^{448}$.

## I. Faults

A signer that opens the same lines at two points gives away its key, and a glitch in the hardware can make ours do just that. Flip one bit of a leaf while the trees are built. The root changes, and the challenges with it. Unless that leaf is opened, the result is a valid signature, so verifying after signing does not help. A clean replay, with the same $m$ and $\rho$, then opens the same lines elsewhere. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study faults of this kind in Fiat–Shamir signatures.

The usual remedy is to sign twice and compare, but for our signer even that leaks. After the trees are built, flip a well-chosen bit of $r_0$. This changes $A_0$ and $A_1$ by a function of one witness byte, and with them the number of tries in the search for $n_3$. The session aborts. But if $\rho$ is zero or repeated, an attacker who holds the clean signature can compute that number for each of the 256 values of the byte, and compare it with the running time. On an emulated Cortex-M4, [the single fault above](../../code/signing/aes-line-signatures/device/faults_run.out) gave the key in all ten trials, and sixteen timed faults in all three.

### What the device releases

So our [*device signer*](../../code/signing/aes-line-signatures/device/signer.c), written for the Cortex-M4, compares its two passes before every search for $n_2$ or $n_3$. It keeps two records $\Sigma_1,\Sigma_2$ of $(f,ch_1,R,n_2,A,pre,n_3,x,ch_3)$, where $pre$ is the input of the last hash call of $`\mathrm{ch}_3`$, without $n_3$. It signs in five phases, of which the first three each start from the seed and wipe whatever is not kept.

1. Read and keep $\rho$. Build the trees, keep the roots, and write $f,ch_1,R$ to $\Sigma_1$.
2. Do the same into $\Sigma_2$, caching the labels of level 7. Abort unless the roots and the records agree. Continue $\Sigma_2$ up to $pre$.
3. Recompute $R$ from $\Sigma_1$ and compare. Continue $\Sigma_1$ up to $pre$, compare again, and complete $\Sigma_1$. Stage the leaves and siblings at its $x$ for output, from 16 leaves per tree and the cache. Wipe everything but the records, the roots, the staged paths and $m$, and lock the seed.
4. Complete $\Sigma_2$. Abort unless $\Sigma_1=\Sigma_2$ and, for every $e$, the staged path hashes to the kept root at the addresses $`\mathsf{a}_l((e,x_e),f)`$, with $x$ and $f$ read from the records.
5. Send the staged paths and the other parts of the signature from the records, and wipe.

**The fault model.** One phase is replaced by an arbitrary program on the memory that it can reach. The code, the seed, the inputs $m,\rho,gid,bid$ with their kept copies, and the user's approval are intact. Phases 1 to 3 can neither send output nor skip a later phase. Phase 2 cannot change $\Sigma_1$, phase 3 cannot change $\Sigma_2$, and neither can change the roots. A wipe clears all other memory that phases 4 and 5 reach, including whatever a fault left in an earlier session.

**Proposition 16 (released bytes).** Fix any function $h$, and let $\sigma$ be the honest signature. A fault in phase 1 releases nothing or $\sigma$. A fault in phase 2 or 3 releases nothing, $\sigma$, or bytes that determine a second input with the address and label of a hash call on a path of $\sigma$. A fault in phase 4 or 5 releases a function of $(\sigma,m,\rho,\kappa,gid,bid)$.

*Proof.* After a fault in phase 1, the honest phase 2 continues only if all kept values are honest, and the rest is an honest run. With a fault in phase 2, phases 1 and 3 compute $\Sigma_1$ honestly, and with a fault in phase 3, phases 2 and 4 compute $\Sigma_2$ honestly. In both cases the roots are honest, and so are the records of anything released. Phase 4 then hashes the staged paths at the honest addresses, and every staged word enters one of these calls. So if a staged path differs from the honest one, its topmost differing hash call has the honest address and label. In phases 4 and 5, all reachable memory other than the inputs can be computed from $\sigma$ by running V. ∎

The proposition puts no bound on the probability of that second preimage. Its model also relies on memory protection to enforce the locks, the output rule, the full wipe and the intact inputs, and the device signer has no such protection. To take one case, a single flipped bit in a copy of the key type shared by both passes would sign $m$ under the key of another type. Among [3,000 single faults](../../code/signing/aes-line-signatures/device/faults_run.out) at random sites in the emulator, 2,050 released nothing, 947 released the honest signature, and one in phase 4 released other bytes with no secret word, which the proposition allows. The remaining two fall outside the model: a fault in phase 1 released other bytes, and a fault in phase 5 sent secret words. The timed faults above, placed in phase 2 or 3, released nothing, and their runs all took the same time.

### What an abort reveals

Proposition 16 is about the bytes that leave the device. Whether any leave at all is one more bit, and on our signer that bit gives away the key. To avoid branching on a secret bit, the device signer loads a word from a public table and masks it with that bit. Flip a bit of the word during one such load, in phase 2 or 3. If the secret bit is 0, the fault vanishes, and if it is 1, the session aborts. This is a *safe-error attack*, due to [Yen and Joye](https://doi.org/10.1109/12.869328), and a relative of the ineffective faults that [Dobraunig et al.](https://eprint.iacr.org/2018/071) exploit against symmetric ciphers. Even with fresh $m$ and $\rho$, 128 approved sessions give $s^1$, and so the key by Lemma 2. With the faults precisely placed in the emulator, this [succeeded](../../code/signing/aes-line-signatures/device/faults_run.out) in all ten trials.

Other faults leak as well. The same fault in every pass escapes the comparison and reveals the key. If it hits the index of a random block, it does so from one valid signature, even with fresh $\rho$, and this too succeeded in all ten trials. Stuck bits, skipped instructions, faults inside the S-box inversion and the number of tries in Gen can also leak through the abort or the running time.

Part of this is unavoidable on a device that stores only its seed. Aranha, Orlandi, Takahashi and Zaverucha recall an impossibility result of [Gennaro et al.](https://doi.org/10.1007/978-3-540-24638-1_15): faults that set bits of the key itself reveal it, unless faulty sessions are bounded or the key is updated. Either remedy needs state. It is open whether the leakage can be bounded for a narrower class, such as additive faults on whole words in one pass, with the masked loads and the other faults above excluded, and whether such a bound would need a $\rho$ that never repeats.

Power analysis is open too. Every unopened leaf is a public vector plus a multiple of $\Theta$, and our signer does not split its secrets into random shares. Nor do we know whether such masking would stop the safe-error attack. There is good work to start from: [Aranha et al.](https://eprint.iacr.org/2025/1261) give a compact, constant-time FAEST for microcontrollers, [Jendral and Dubrova](https://eprint.iacr.org/2025/378) study side channels and faults in a masked FAEST, and [Feneuil, Rivain and Warmé-Janville](https://eprint.iacr.org/2025/520) make Threshold Computation in the Head cheaper to mask.

## J. Use inside a proof, and costs

### What the device signs

In Tachyon a coin is a *note*, and its *nullifier*, the value that marks it as spent, changes from one *epoch*, or period of the chain, to the next ([Chapter 5](../../05-sets.md)). So a host may have to make its proof again, with new nullifiers and a newer *anchor* (the state of the ledger that the proof refers to). Until the transaction expires, it should not need a second approval for that. The device therefore signs neither, and instead signs a hiding commitment to the notes that it agrees to spend.

Each note commits to a *policy*, which lists the tuples of public keys that may spend it together. The keys are tagged with their scheme and key type, and each tuple is padded by repetition to a fixed length. What the note holds is the root $pol$ of a hash tree of fixed depth over this list.

A transaction has numbered *parts*, with one proof each. Every part has a hidden list $\mathcal{C}$, which consists of a fresh 256-bit salt, the commitments of the spent notes, a range $rg$ of part numbers and a cap on the fee. Its *list commitment* $\mathrm{Pin}(\mathcal{C})$ has 32 bytes. The *effecting data* $tx$ hold an expiry height and, for each part, the commitments to the new notes, the memo and the list commitment. They omit the nullifiers, the anchor and the one-byte fee level. So authorization leaves 33 bytes per part on chain, the list commitment and the fee level.

The device signs $m=\mathrm{Msg}(\mathrm{Sighash}(tx),rg)$, where Msg and Sighash are hash functions. The statement of part $i$ holds $\mathrm{Sighash}(tx)$, $i$ and a list commitment. The circuit sees only the hash of $tx$, so consensus forms the statement, and takes the list commitment from the entry of $tx$ for part $i$. The witness opens that commitment to the notes spent and a range $rg$ that contains $i$, opens the notes to a single $pol$, and opens $pol$ to a tuple. For each key $ak$ of the tuple it holds $(\kappa,\sigma)$ and hints, such that $`\mathrm{ch}_0(gid;\kappa)=ak`$ and the verifier accepts on $m$, with $gid$ a constant of the circuit for each key type.

### A bound on theft

The attacker plays EUF, with Sign replaced by an oracle that takes a signer, $tx$, $rg$, the lists $`(\mathcal{C}_i)_{i\in rg}`$ and $\rho$. The oracle checks that $tx$ holds $`\mathrm{Pin}(\mathcal{C}_i)`$ for each of these parts, records each $`(tx,i,\mathcal{C}_i)`$ as *approved* under the signer's $ak$, and signs $m$. The attacker registers notes with their policies and openings, and outputs $`tx^{*}`$ with a proof for a part $`i^{*}`$, which is *accepted* if it verifies against the statement formed from $`tx^{*}`$ and $`i^{*}`$. An extractor then outputs a witness, without further signing. *Theft* is an accepted proof whose witness is invalid, or whose list $`\mathcal{C}^{*}`$ spends a registered note although every tuple of the note's policy has an honest key that did not approve $`(tx^{*},i^{*},\mathcal{C}^{*})`$. An honest key is a signer's $ak$, tagged as a line signature.

**Proposition 17 (theft).** For every fixed $h$,

```math
\Pr[\mathrm{theft}]\le\mathrm{Adv}^{\mathrm{ext}}+\mathrm{Adv}^{\mathrm{cr}}+\mathrm{Adv}^{\mathrm{euf}}.
```

The first term is the probability of an accepted proof with an invalid witness. The other two are the advantages of algorithms that run the attacker and the extractor once. One outputs a collision in the note commitment, the policy tree, $\mathrm{Pin}$, $\mathrm{Msg}$ or $\mathrm{Sighash}$, and the other a forgery in EUF.

*Proof.* Both algorithms answer the oracle's calls by one call of Sign each, and keep the requests. Take a theft with a valid witness, which opens the statement's list commitment to $`\mathcal{C}^{*}`$ with range $`rg^{*}`$. It opens the registered note to some $pol$, and $pol$ to a tuple. If $pol$ is not the registered root, the note commitment collides, and if the tuple is not in the registered policy, the policy tree does. Otherwise the tuple has an honest $ak$ that did not approve $`(tx^{*},i^{*},\mathcal{C}^{*})`$, and the witness holds $(\kappa,\sigma)$ and hints that the verifier accepts under $ak$ on $`m^{*}=\mathrm{Msg}(\mathrm{Sighash}(tx^{*}),rg^{*})`$.

If $`m^{*}`$ was never signed under $ak$, this is a forgery. Otherwise $`m^{*}`$ belongs to a request for some $(tx,rg)$. If this is not $`(tx^{*},rg^{*})`$, then $\mathrm{Msg}$ or $\mathrm{Sighash}$ collides. If it is, then $`i^{*}\in rg`$, so the request's list for part $`i^{*}`$ was approved under $ak$ and differs from $`\mathcal{C}^{*}`$. Both lists open the commitment that $`tx^{*}`$ holds for that part, so $\mathrm{Pin}$ collides. ∎

That the first and last terms are small is an assumption. The extractor must work against an attacker with a signing oracle, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that this does not follow from ordinary extraction. Also, the circuit evaluates $h$, so $\mathrm{Adv}^{\mathrm{euf}}$ concerns the concrete scheme, for which Theorems 13 and 15 are evidence. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir through relations that compute the challenge hash. The AES relation inside our signature is fixed, is committed before the first challenge and never calls $h$. Still, the [ladder hypertree](ladder-hypertree-signatures.md) has a proof from properties of fixed functions (its Theorem 7), and we have none for line signatures.

The proposition covers neither fees nor replay. The fee level is in neither $tx$ nor the statement, so a proof with the honest $\sigma$ at any level is not theft. We learn only that the opened cap is the approved one. What ties the level to the cap is the [fee ladder](../recursion/subset-closed-stamps.md), which lets the fee rise to the cap without a new signature. There $\mathrm{Pin}(\mathcal{C})$ is the end of a hash chain that starts from a hash of $\mathcal{C}$ and has as many steps as the cap. At level $j$, the 32 bytes on chain are the link $j$ steps above the end, and consensus hashes them down to the list commitment. The fee at a level is a multiple of a public base, so $tx$ must hold the base too. That page also hashes the base into the start of the chain, which guards against a repeated salt. As for replay, the new notes are signed before the nullifiers exist. So we assume that consensus keeps outputs unique, and that it rejects a part without spends that is replayed before its expiry.

### What a wallet gives up

Compared with curve signatures, the wallet loses several things.

- Signing must come before proving, where Tachyon allows [either order](../../goals.md#r6).
- One proof serves one policy, so two owners need two linked proofs and two list commitments.
- A proof that is made again from one $\sigma$ keeps its list commitment and outputs, so whoever sees both broadcasts links the old nullifiers to the new.
- If proving is delegated, the prover sees $\kappa$, so it links the account's payments, and it keeps a transferable signature.
- A transaction without spends reveals that it has none, unless the host has a key of its own and makes one pass of signing.

Privacy on chain comes from the wallet proof and the salt in $\mathcal{C}$. Unlike $\rho$, that salt must be unpredictable and must never repeat, and we leave its generator unspecified. If the salt can be guessed, a note's sender who can guess the rest of $\mathcal{C}$ tests the list commitment and sees the spend. A repeated $\mathcal{C}$ links two attempts even when they are signed separately. The number of parts is public, so unless it is fixed, it shows when a payment spends under two policies or two values of $gid$. The second case can arise when a parameter in $gid$ is changed, since that changes every key.

With a one-key policy, the seed gives $\kappa$ again, and a lost $\sigma$ can be signed again. So we expect, without a proof, that [losing, rolling back or cloning the wallet's or the host's state](../../goals.md#r39) harms neither funds nor privacy. This supposes no faults, an exact build identifier, salts as above and unique outputs. It also supposes one parameter set, one verifier, a fixed number of parts and a padded number of signers. A shared policy needs a backup of the co-signers' keys.

### The circuit

[Our program](../../code/signing/aes-line-signatures/payment) proves a payment with two inputs and two outputs, on real signatures. Its circuit makes 485 hash calls besides those for signatures, and includes the hash chain for the fee. The prover is that of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), at a round error of $2^{-132}$. The times are for one core of a Xeon 8375C, and vary by up to a tenth from run to run.

| Verifier | Signers | Hash calls in the circuit | Proof, kB | Hash calls to verify the proof | Proving, s |
|-|-|-|-|-|-|
| V′ | 1 | 659 | 71 | 1,211 | 0.15 |
| V′ | 2 | 833 | 75 | 1,276 | 0.15 |
| V | 1 | 653 | 72 | 1,210 | 0.15 |
| V | 2 | 821 | 77 | 1,302 | 0.22 |
| Preimage-proof signature | 1 | 743 | 74 | 1,252 | 0.17 |
| Preimage-proof signature | 2 | 1,001 | 76 | 1,306 | 0.20 |
| Ladder hypertree | 1 | 1,115 | 79 | 1,348 | 0.20 |
| Ladder hypertree | 2 | 1,745 | 87 | 1,490 | 0.23 |

The hypertree here is its main set with the roots shared. That is 630 calls, ten fewer than the main set's 640. Each V and V′ row uses the smallest shape big enough for its circuit, and its time is the median of 41 runs. The remaining rows come from [the preimage-proof signature's page](one-call-device-signatures.md) and [the hypertree's](ladder-hypertree-signatures.md). The shapes used there would still hold the circuit with 14 calls added.

The fold cuts the verifier's field work from 11,047 words of the circuit to 2,237. That makes the proof 1 to 2 kB shorter. With two signers it also keeps the circuit below a step in the prover's size, which V and the preimage-proof signature pass. With V′, verifying the wallet proof outside a circuit takes under 3 ms.

Inside a circuit, the advantage over the preimage-proof signature is 3% with one signer and 2% with two. The margin is slim because the cost of verifying a proof grows slowly with its circuit. In the table, a circuit with 2.6 times the hash calls costs less than a quarter more to verify.

### The device

One pass of signing makes $15(6\cdot 256+85)=24{,}315$ hash calls for the trees, 224 for the signing randomness and about 4,200 for grinding. The five phases of Section I make [about 60,000](../../code/signing/aes-line-signatures/counts.py) on average.

On [an emulated Cortex-M4](../../code/shared/cortex-emulator) with no wait states, [the device signer](../../code/signing/aes-line-signatures/device/run.out) takes 65.7 million cycles besides the search for $n_3$. That search runs twice, at 792 cycles a try, which brings the mean to 72 million and the 99th percentile to 96 million. In plain C, without the kernels in assembly, the mean is 90 million. Slow flash adds 1% or 47% under the emulator's two models of it. The signer needs 18.9 kB of RAM and 17 kB of flash. For comparison, [Aranha et al.](https://eprint.iacr.org/2025/1261) sign once with FAEST-EM-128f (version 1.1) in 158 million cycles and 31 kB, on a real board.

Our figures leave out the operating system, the display, the transfer and recomputing $m$. They also leave out hashing the firmware for $bid$, which takes 0.3 million cycles each time for this signer alone, and 19 million for $2^{20}$ bytes of firmware. Eight keys gave the same trace of addresses and branches up to the search for $n_3$, for equal counters in Gen and round 2. Constant time also needs a single-cycle long multiply.

## K. Lean and code

The [Lean files](../../lean/signing/aes-line-signatures) define V and V′ as functions of the hash, with the fields, addresses and layout of Sections A and B, from $ak$ and its key data onward. They prove that for every $h$, both accept an honest signature with good counters and a good nonce (`sign_accepted`, `hint_accepted`), and that both are knowledge sound against classical queries to a uniformly random $h$, under a table of keys that does not depend on $h$. Lemmas 2, 3, 5, 7 and 8 and the algebra of Lemmas 4 and 6 are proved along the way.

Theorem 9 is proved for every $D_0$, with slightly wider events Long and Triple that have the same bounds (`list_binding`). With the probability of Long added, it bounds the chance of an accepted run, with its chains in the log, its paths in the log or in $D_0$ and no Triple, whose list is not Ext (`sound_log`), which is the form that Theorem 13 uses. For an empty $D_0$, `line_sound` adds the probability of Triple, and so bounds the chance that a named extractor misses. It tries at most $2^{39}$ plaintexts, one for each slope of the list, and looks for a preimage among them.

The table under `line_sound` pairs each $ak$ with the key data of an AES key and an image. Honest keys come from calls at addresses that the Lean verifiers never read; Section E fixes those calls first and binds $\kappa$ to $ak$ (Lemma 11). The verifiers test that $\kappa$ hashes to $ak$ and do not test that it comes from an AES key. An owner who puts $s=t=1$ in $W$ and solves $`C_0=\ldots=C_9=0`$ for $\kappa$ can sign under key data that comes from no AES key (`free_key_data`, for V), and such a signature exhibits no preimage. The game EUF and Proposition 17 count only signatures under honest keys.

There is no signing oracle in Lean, and the results of Sections E to G, I and J are proved on this page only.

The files also prove that these games can be won. An attacker that merely guesses succeeds with probability at least $2^{-140}$, and with at least $2^{-19}$ if the verifier does not compare $x$ with $ch_3$. Run with BLAKE3, the Lean verifiers accept two signatures of the Rust signer below, with the hints of its circuit.

Our [Rust code](../../code/shared/cell-prototype/sigrows) has a signer and circuits for V and V′, for our set and the ternary one. Its tests confirm the counts of hash calls, and that the circuits' checks refuse a flipped bit in each word that the prover chooses, with a sample repeated on real proofs. We have not proved the circuits correct.

The Rust signer makes one plain pass, and the [device signer](../../code/signing/aes-line-signatures/device) adds the protections of Section I. The two gave the same bytes on 200 signatures for each set. Both have only one key type and use a constant for the network. They take $\rho$ as an input with no generator behind it. Neither computes $bid$: the Rust signer uses a constant, and the device signer is given the same constant as an input. A real device needs a true $bid$, since with neither that nor a fresh $\rho$, a change of firmware can reveal the key (Section A).
