# Signing with a proof of one hash call

In [Tachyon](../../01-tachyon.md), a *device* that holds the seed authorizes a spend with a 64-byte curve signature, which is checked outside the proof. [One way to do without the curve](../../04-signing.md) is to hide both key and signature. The device sends its signature to the *host*, the untrusted computer that drives it, and the host verifies the signature inside the *wallet proof* that it makes for the payment. The signature never reaches the chain, so its size matters less than the cost of verifying it in a circuit. We count that cost in *hash calls*, each one BLAKE3 compression. How few calls can we manage, for a device that stores nothing but its seed?

Our [ladder hypertree](ladder-hypertree-signatures.md), made of trees of one-time keys, takes 640 with its main set, 630 with shared roots, or 454 with over three times the signing work. Here the public key is a single hash call on the secret key, and the device signs by proving in zero knowledge that it knows that key. This *preimage-proof signature* verifies in 258 calls. We prove it unforgeable, and then ask what happens when the device is updated or faulted, and when the verifier moves into a circuit.

## The idea

A proof of knowledge of a preimage becomes a signature when the message is hashed into its challenges, as in the signatures of [Chase et al.](https://eprint.iacr.org/2017/279) and in FAEST. But a FAEST verifier rebuilds thousands of tree leaves, which is cheap on a processor and expensive in a circuit. We want a verifier that hashes little more than it is sent. So we follow the architecture of [Frigo and shelat](https://eprint.iacr.org/2024/2010): a sumcheck whose messages are hidden by one-time pads, with the pads committed beside the witness.

The device writes down 7,680 bits of the compression's intermediate values, its *trace*. It packs the trace and the pads into the coefficients of 16 polynomials, and fills the remaining coefficients with random *masks*. With our default parameters each polynomial has 42 coefficients. The device evaluates these polynomials, and nine purely random ones, at 1,472 points. The 25 values at one point form a *column*, and the columns are hashed into Merkle trees.

The sumcheck then reduces "this trace computes the public key" to one linear equation. The device reveals a masked combination of the polynomials, on which the verifier checks that equation. Last, the device opens 23 columns, to show that the combination agrees with what it committed.

The verifier makes seven calls for each column and 97 for the transcript. Each round of the sumcheck fits in one call. Its field has $2^{128}$ elements, which is slightly too few for an error of $2^{-128}$ per round, and a few bits of *grinding* make up the difference. In each round the device searches for a nonce that makes some bits of the hash zero, as a forger would have to on every attempt.

The same picture shows the danger. The key is in the coefficients. The masks hide it perfectly from 23 columns, but any 42 columns determine the polynomials. So two signatures that share their masks and choose their columns independently almost always give away the key.

Deriving the masks from the seed and the message does not prevent this. Suppose that a firmware update merely tries nonces in another order. The same message, signed before and after, gets the same masks and different columns, and we recovered our own signer's key in this way. The masks therefore depend also on a digest of the firmware, and on fresh randomness from the device. Against faults, the device computes everything twice, and a *gate* sends the output, chunk by chunk, only for as long as the two runs agree.

## What we prove

Theorem 1 treats the signature on its own, outside any circuit. It assumes that the call that makes public keys is a pseudorandom function (PRF), and models the other calls that involve secrets or proofs as a programmable random oracle.

Take $U=2^{30}$ keys from 256-bit seeds, with $2^{64}$ signatures each, or $S=2^{94}$ in all. Let the attacker reset and clone the devices, use up to $2^{40}$ pairs of a key and a firmware build, and make $\bar{q}\le 2^{128}$ oracle queries, counting those that verify its forgery. Every build runs our prover faithfully, and builds differ only in their mask layout and nonce order. If each signature gets 256 fresh random bits, Theorem 1 and Proposition 4 bound the probability of a forgery by

```math
\mathrm{Adv}^{\mathrm{euf}}\le\frac{(1+2^{-49})\bar{q}}{2^{130}}+\frac{\bar{q}^2}{2^{257}}+\frac{6\bar{q}S}{2^{256}}+2^{-97}+5\,\mathrm{Adv}^{\mathrm{prf}}(U).
```

The bound holds even if the attacker chooses the device's randomness, provided that the firmware is self-contained, in the sense of Section A, and that no two firmware digests collide.

The first four terms reach $1/2$ at $2^{127.6}$ queries. The last is the advantage against the PRF under $U$ keys. Its distinguisher runs the attacker and simulates all the signatures. Letting $\bar{q}$ bound the attacker's running time too, we estimate the distinguisher's as $\bar{q}+2^{108}$. If the PRF has 128-bit security for all $2^{30}$ keys together, the whole bound reaches $1/2$ at $\bar{q}=2^{124.6}$, and guarantees a ratio of work, $\bar{q}+S$, to advantage of about $2^{112}$. To guarantee a ratio of $2^{128}$, we have to assume about 145 bits, against 226 for exhaustive search for any one of the keys.

The proofs on this page cover classical attackers. Proposition B(i) of [the quantum analysis](preimage-proof-signature.md) covers quantum attackers for the same prover, used on its own and without faults, assuming that the public-key call is one-way under many keys. Section H has the figures for both.

## What it costs

Here is a payment with two spends, two outputs and one signer. With either scheme, its authorization takes 33 bytes on chain: a commitment to the spent notes, and a fee level.

| | This scheme | Ladder hypertree |
| --- | --- | --- |
| Calls to verify the signature | 258 | 630 |
| Calls in the whole payment circuit | 743 | 1,115 |
| Wallet proof | 74 kB, 0.17 s | 79 kB, 0.20 s |
| Calls to verify the wallet proof inside another proof | 1,252 | 1,348 |
| Device cycles, for two runs | 61 million | 249 million, or 295 million with its fingerprint and padding against faults |
| Device RAM | 19.5 kB | 8.6 kB, or 8.8 kB with those defenses |
| *Reply* (what the device sends) | 16 kB | 38 kB |
| Calls to restore the public key from the seed, in one run | 2 | 231,000 |

Circuit counts, proof sizes and times are from [the code](../../code/signing/one-call-device-signatures) and [the hypertree's](../../code/signing/ladder-hypertree-signatures/payment_times.out), and we measured cycles and RAM on an emulated Cortex-M4, with firmware that indexes no table by a secret. For the hypertree we use its main set. The first four rows are for the variant with shared roots, which verifies in 630 calls. The device rows are for [the plain one](../../code/signing/ladder-hypertree-signatures/device/run.out), which verifies in 640 calls and spares the signer 5% of its cycles. See Section I for the details.

The signature is only a part of the circuit, and the wallet proof gains little. The real gains are on the device, which does about a quarter of the work, sends less than half as much, and has no trees to rebuild after a restore. It pays with more than twice the RAM.

## Where it stops

The wallet proof evaluates the very hash that Theorem 1 treats as an oracle, so inside a circuit the theorem is only evidence. Section G reduces theft, leaving aside fees and replay, to forgery against the concrete hash, to collisions and to an assumption about extraction. It also says what hiding the signature gives up. For example, the device must sign before the host can prove, and whoever makes the wallet proof sees the account's public key.

Faults are the other limit. In the model of Section F, a fault in one of the two runs releases only a correct prefix of the reply, except with probability $2^{-128}$. But whether the device stops can itself depend on a bit of the key, much as in the ineffective-fault attacks that [Dobraunig et al.](https://eprint.iacr.org/2018/071) describe. On an emulated device, we recovered our firmware's key from 256 approved signing attempts, each with one precisely placed bit flip. If the device's randomness repeats, one fault made in both runs and one clean replay are enough. We leave open power analysis, and faults that change the masks in both runs.

## A. Primitives, scheme and game

### Hash calls

A *call* is one BLAKE3 compression $`H_{\mathsf{t}}(k;M)`$, with a 256-bit key $k$, a 512-bit block $M$ and a 64-bit *tweak* $\mathsf{t}$ in the counter words. The length is 64 and the flags are 27, as in a one-block keyed hash. The call's value is the first 256 output bits, and $`H_{\mathsf{t}}^{+}`$ denotes all 512.

Tweak 0 makes public keys. Let $M_0$ be the block whose 32-bit word $i$ is $2^{31}$ times bit $i$ of the constant 0x8B35, and put

```math
f(k)=H_0(k;M_0).
```

This is ordinary keyed BLAKE3 on the message $M_0$. The constant names the key type, and a second type would take another constant and other tweaks.

The nonzero tweaks fall into disjoint classes. The *proof tweaks* serve the leaf, node, chain and squeeze calls of Section B, and the others are the *derivation*, *firmware*, *mask* and *gate tweaks*. All of them name the key type, and all but the derivation tweak name the parameter set. No other rule of the ledger uses them. We fill unused inputs with a fixed 256-bit constant $P$, or with zeros where stated.

We measure the strength of the tweak-0 function in two ways. The one-wayness advantage $`\mathrm{Adv}_U^{\mathrm{ow}}`$ is the probability of outputting $(j,k)$ with $f(k)=f(k_j)$, given $f(k_1),\ldots,f(k_U)$ for independent uniform keys. The PRF advantage $\mathrm{Adv}^{\mathrm{prf}}(U)$ is the advantage in telling the $U$ oracles $H_0(k_j;\cdot)$ from $U$ random functions. Lemma 8 bounds the first by the second.

### Keys and masks

Seeds are uniform 256-bit strings. Account $j$ has a seed and a 256-bit *path*, which holds the network and the account index, and accounts of one seed have different paths. Its signing key $ask_j$, its *mask secret* $cs_j$ and its public key $ak_j$ are

```math
ask_j\Vert cs_j=H^{+}(seed;path\Vert P),\qquad ak_j=f(ask_j),
```

with the first call at the derivation tweak. We do not model other uses of the seed.

A *build* is a prover program with a 256-bit identifier $\beta$. Its inputs are a message $m$ and randomness $rnd$, of 256 bits each. It recomputes $ask$, $cs$, $ak$ and $\beta$ for itself, and derives the *mask key* $kc=H(cs;ak\Vert\beta)$ at one mask tweak. It reads all its masks from disjoint bits of $H^{+}(kc;m\Vert rnd)$ at the other mask tweaks, and runs the prover of Section B on the statement $(ak,m)$. The verifier never sees $\beta$ or $rnd$.

A build uses $ask$ for nothing but this proof. It uses $cs$ and $kc$ nowhere else, except to key the gate of Section F. Builds may differ in how they lay out the masks, and in the public order in which they try nonces. Any other change makes another parameter set, which needs its own tweaks and its own proof.

### Two defenses against mask reuse

The first defense is that the device draws $rnd$ from its own generator, after the user approves, and the host cannot set it. Proposition 4 relies on this. The second works even if $rnd$ repeats or the adversary chooses it, and Theorem 1 relies on it instead.

**Build rule.** Two builds with the same $\beta$ compute the same function.

To meet the rule, let $\beta$ be a digest of the firmware. Block $i$ of the firmware is absorbed at firmware tweak $i$, with the running state as key, and a last call, at its own tweak, absorbs the length. Call firmware *self-contained* if it is deterministic, runs and reads no code or constant outside the hashed range, and reads no uninitialized memory. Two self-contained builds that break the rule have different firmware and the same $\beta$. Walking back from the last call then gives a collision of $H$ at one firmware tweak.

### The game

In the game EUF, the adversary gets $ak_1,\ldots,ak_U$ and an oracle $\mathrm{Sign}(j,\beta,m,rnd)$. The oracle returns the build's output, or $\bot$ if the build gives up. The adversary wins with $`(j,m^{*},\pi^{*})`$ if the verifier accepts, $`V(ak_j,m^{*},\pi^{*})=1`$, and $`m^{*}`$ is in no query to account $j$. Corruption is static: the adversary makes the seeds of any corrupt accounts itself. For seeds that it obtains during the game, Proposition B(ii) of [the quantum analysis](preimage-proof-signature.md) gives a classical bound from one-wayness with opened keys, which Lemma O(i) there derives from the PRF at the loss of a factor $U$.

Sign is a fixed function of the keys and its arguments. So a reset, clone, restore, rollback or replay is just a repeated query, and another firmware is another $\beta$. Letting the adversary choose $rnd$ covers generators that repeat or can be predicted.

A *session* is a distinct query to Sign. We write $S\ge U$ for a bound on the number of sessions over all accounts, and $B\le S$ for a bound on the number of pairs $(j,\beta)$ queried.

### The model for Sections D to F

We model $H$ at proof and gate tweaks, and $H^{+}$ at derivation and mask tweaks, as a programmable random oracle on (tweak, key, block). [The page on hash modes](../systems/hash-modes.md) discusses this assumption about keyed BLAKE3. The function $H_0$ is fixed, and independent of the oracle.

So even outside the wallet proof, we treat one compression function as a circuit at tweak 0 and as an oracle elsewhere. The model is consistent, since the two sets of inputs are disjoint. But an ideal-cipher argument, like that of [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) for BLAKE2, cannot support both readings at once.

Theorem 1 is stated for one parameter set. Sessions under another set use other tweaks, are simulated in the same way, and count in $S$.

## B. The device proof

### Fields and parameters

We commit over a field $K$ of $2^{64}$ elements, run the sumcheck over its quadratic extension $E$, and test degrees with its cubic extension $F$:

```math
K=\mathbb{F}_2[\xi]/(\xi^{64}+\xi^4+\xi^3+\xi+1),\qquad E=K[z]/(z^2+z+\xi^{61}),\qquad F=K[\zeta]/(\zeta^3+\zeta+1).
```

Thus $|E|=2^{128}$ and $|F|=2^{192}$. A *long word* is an element of $K$, and a *short word* has 32 bits. The elements $\nu_j=\xi^{j\bmod 64}z^{\lfloor j/64\rfloor}$, for $`j<128`$, are a basis of $E$ over $`\mathbb{F}_2`$. The map $\iota(a_0+a_1z)=a_0+a_1\zeta$ from $E$ to $F$ is $K$-linear and injective. We write $\mathrm{Tr}$ for the field trace from $K$ to $`\mathbb{F}_2`$, and put $\kappa=1/(\xi^2+1)$.

Put $\mathrm{eq}(r,y)=\prod_b(1+r_b+y_b)$, reading an integer as its binary digits, lowest first. A tilde marks the multilinear extension, $\tilde{\phi}(r)=\sum_y\mathrm{eq}(r,y)\phi[y]$.

A parameter set fixes the number $`t\in\{23,24,26\}`$ of opened columns, with 23 as the default. The polynomials have $k'=t+19$ coefficients and are evaluated at $N=64t$ points. The indices of the points fall into $t$ *strata*, and one column will be opened in each. Stratum $`\mathsf{s}<t`$ is the range $[64\mathsf{s},64\mathsf{s}+64)$.

The points $`\omega_0,\ldots,\omega_{N-1}`$ are distinct elements of $K$. Coefficients refer to a basis in which $\chi_c\in K[X]$ has degree $c$ and $\chi_0=1$. The proofs use nothing more, and the code takes Cantor points and the subspace-product basis.

### The trace

A BLAKE3 compression is 14 half-rounds of four quarter-rounds each. A quarter-round is made of XORs, rotations and additions modulo $2^{32}$, and over $`\mathbb{F}_2`$ only the additions are nonlinear. There are six, but two of them add message words. Every word of $M_0$ is 0 or $2^{31}$, and adding $2^{31}$ only flips the top bit, so those two become XORs. We commit four short words for the four additions that remain. Every other value, including every carry, is an affine function of the committed bits.

The four words of one quarter-round make a *slot*. Slot $i=4h+\mathsf{g}$, with $`h<16`$ and $`\mathsf{g}<4`$, holds $(d_1,b_1,d_2,b_2)$. Bit $l$ of its word $w$ is called $`x_{i,j}`$, with $j=32w+l$, so the trace $x$ is a table of 64 by 128 bits. With $\lll$ for left rotation, the *outputs* of a slot are

```math
a_2=d_1\oplus(d_2\lll 8),\qquad b_2,\qquad c_2=b_1\oplus(b_2\lll 7),\qquad d_2.
```

Slot $4h+\mathsf{g}$ *owns* the state positions $4n+((\mathsf{g}+n\bar{h})\bmod 4)$ for $`n<4`$, where $\bar{h}=0$ for odd $h$ and $\bar{h}=1$ for even $h$. The state $`\mathsf{S}_h`$ has the four outputs of each such slot at its four positions. Thus $`\mathsf{S}_0`$ will be the initial state, and $`\mathsf{S}_h`$ the state after half-round $h$.

For $h=1,\ldots,14$, a slot reads $(a,b,c,d)$ from $`\mathsf{S}_{h-1}`$ at its own positions, and two words $`\mathsf{m}_0,\mathsf{m}_1`$ of $M_0$ by BLAKE3's schedule. Put $a_1=d\oplus(d_1\lll 16)$ and $c_1=b\oplus(b_1\lll 12)$. The slot must satisfy four additions modulo $2^{32}$, numbered by $`n<4`$:

```math
a_1\oplus\mathsf{m}_0=a+b,\qquad c_1=c+d_1,\qquad a_2\oplus\mathsf{m}_1=a_1+b_1,\qquad c_2=c_1+d_2.
```

An addition $w_3=w_1+w_2$ has the carries $\mathsf{k}=w_1\oplus w_2\oplus w_3$. Addition $n$ becomes 32 constraints $`\mathsf{A}_{i,j}\mathsf{B}_{i,j}=\mathsf{C}_{i,j}`$ on bits, with $j=32n+l$. For $`l<31`$, the three bits are bit $l$ of $w_3\oplus w_2$, bit $l$ of $w_3\oplus w_1$, and $`\mathsf{k}_l\oplus\mathsf{k}_{l+1}`$. For $l=31$ they are $0$, $0$ and $`\mathsf{k}_0`$. For $`h\in\{0,15\}`$ all three are zero.

Four linear constraints $`\mathsf{L}_3=\ldots=\mathsf{L}_6=0`$ fix the two ends of the computation. Each packs four short words into an element of $E$, on the basis $\nu$, and is numbered by the power of $\theta$ that weights it in step 4 below.

- $`\mathsf{L}_3`$ is words 8 to 11 of $`\mathsf{S}_0`$, XORed with BLAKE3's first four constants.
- $`\mathsf{L}_4`$ is words 12 to 15 of $`\mathsf{S}_0`$, XORed with $(0,0,64,27)$.
- $`\mathsf{L}_5`$ and $`\mathsf{L}_6`$ are the words $`\mathsf{S}_{14}[p]\oplus\mathsf{S}_{14}[p+8]\oplus ak[p]`$, for $`p<4`$ and for $`4\le p<8`$.

The trace is *valid* for $ak$ if all these constraints hold. Slots 60 to 63 are free, and honest provers set them to zero. The other 60 hold the 7,680 bits that carry the computation.

**Lemma 1 (traces and keys).** In a valid trace, words 0 to 7 of $`\mathsf{S}_0`$ are a key $k$ with $f(k)=ak$. Every such key has a valid trace.

*Proof.* The equation $w_3=w_1+w_2$ holds exactly when $`\mathsf{k}_0=0`$ and, for $`l<31`$, the carry $`\mathsf{k}_{l+1}`$ is the majority of bit $l$ of $w_1$, $w_2$ and $\mathsf{k}$. That majority is $`(w_1\oplus\mathsf{k})_l(w_2\oplus\mathsf{k})_l\oplus\mathsf{k}_l`$. Since $w_1\oplus\mathsf{k}=w_3\oplus w_2$ and $w_2\oplus\mathsf{k}=w_3\oplus w_1$, these are our 32 constraints.

By the form of $M_0$, the first addition says that $`a_1=a+b+\mathsf{m}_0`$, and the definition of $a_1$ says that $d_1=(d\oplus a_1)\ggg 16$. The other three additions give $b_1$, $d_2$ and $b_2$ in the same way. So each slot is BLAKE3's quarter-round, on the state's columns for odd $h$ and on its diagonals for even $h$. The linear constraints fix the parameter words and the output.

Conversely, the map from a slot's words to its outputs is a bijection. So any initial state can be stored, and the honest computation fills in the rest. $\square$

### The committed rows

A *row* $\phi$ is a list of $k'$ coefficients, and stands for the polynomial $\sum_c\phi[c]\chi_c$. The 16 rows $W_l\in K^{k'}$ hold the trace and the pads. The rows $G\in E^{k'}$, $D_1,D_2\in F^{k'}$ and $D_3\in K^{k'}$ are random, and each will mask one combination that the prover reveals. Over $K$ these make 25 rows, numbered in this order. *Column* $`y<N`$ is the 25 long words that they take at $\omega_y$.

The positions of a row fall into three parts.

| Part | Positions | Written | What the $W_l$ hold there |
| --- | --- | --- | --- |
| *hiding* | the first $t+1$ | | uniform values |
| *data* | the next 8 | $\phi(c)$, for $`c<8`$ | the trace |
| *zone* | the last 10 | $\phi\langle c\rangle$, for $`c<10`$ | the pads |

Each data entry packs one bit from each of the 64 slots. For $j=16c+l$, the entry $`\mathsf{w}_j=W_l(c)`$ is defined by

```math
\mathrm{Tr}(\kappa\xi^i\mathsf{w}_j)=x_{i,j}\quad\text{for all }i<64.
```

This is a bijection between $K$ and strings of 64 bits, because the trace form is nondegenerate.

Each zone holds five *pads* in $E$, namely $`p_{5l+c}=W_l\langle 2c\rangle+zW_l\langle 2c+1\rangle`$ for $`c<5`$. The *masks* are the hiding entries, the rows $G$ and $D_e$, and the 80 pads. They are all uniform, except for seven pads that are tied to others:

```math
p_{54}=p_{52}p_{53},\qquad p_{46+b}=p_{40+b}^{q_b}\quad\text{with }q_b=2^{2^b},\text{ for }b<6.
```

Let $`\phi_0,\ldots,\phi_{17}`$ be the first 18 rows over $K$, which are the $W_l$ and the two halves of $G$. Taken in threes, they make six rows over $F$, namely $`\psi_n=\sum_{i<3}\zeta^i\phi_{3n+i}`$ for $`n<6`$.

### Padded rounds

The prover adds a pad to each sumcheck message. The verifier never learns the pads, and does not need to. Where it updates its claim linearly in a message, the pad shifts the claim by a known multiple of a committed value. So the verifier keeps track of the multiples, and the final linear check takes in the pads along with the trace. Only a product in step 4 and six powers in step 6 are not linear, and the seven tied pads are there for them.

Formally, the verifier keeps a claim $\Gamma\in E$ and a public weight $e_n$ for each pad, all initially 0. We write $\Pi=\sum_ne_np_n$, and $\Phi$ for the value that $\Gamma$ should have. Challenges are uniform, and lie in $E$ unless we say otherwise.

Most rounds are of one kind. A *plain round* halves the length of an inner product $\langle\mathbf{a},\mathbf{b}\rangle$ that is part of $\Phi$, using two pads $p$ and $p'$. The prover computes

```math
h_0=\sum_i\mathbf{a}_{2i}\mathbf{b}_{2i},\qquad h_2=\sum_i(\mathbf{a}_{2i}+\mathbf{a}_{2i+1})(\mathbf{b}_{2i}+\mathbf{b}_{2i+1}),
```

and sends $M=h_0+p$ and $M'=h_2+p'$. The verifier draws $r$ and sets $\Gamma:=M+r(\Gamma+M')+r^2M'$. The vector $\mathbf{a}$ is *folded* to the entries $`\mathbf{a}_{2i}+r(\mathbf{a}_{2i}+\mathbf{a}_{2i+1})`$, and $\mathbf{b}$ likewise. Every term of $\Phi$ outside the inner product is multiplied by $r$, which for a pad means multiplying its weight. The pads $p$ and $p'$ get the weights $1$ and $r+r^2$.

### The protocol

The first two steps commit to the rows, and set up a test that they are polynomials of degree below $k'$.

**Step 0.** The prover sends the $N$ columns as an oracle. The verifier draws $\gamma_1,\gamma_2\in F$ and $\gamma_3\in K$.

**Step 1.** The prover sends the three rows

```math
R_e=D_e+\sum_{n<6}\gamma_e^{n+1}\psi_n\quad(e=1,2),\qquad R_3=D_3+\sum_{n<18}\gamma_3^{n+1}\phi_n.
```

The verifier draws $\tau$, and we put $\tau_b=\tau^{2^b}$ for $`b<6`$. Pack the 128 constraints of a slot into one element of $E$ by setting $`Q=\sum_j\nu_j(\tilde{\mathsf{A}}_j\tilde{\mathsf{B}}_j+\tilde{\mathsf{C}}_j)`$, with the extensions taken over the slot index $i$. The first claim is that $\Phi=\sum_i\mathrm{eq}((\tau_b),i)Q(i)$ is zero.

The next three steps reduce this claim, and the linear constraints, to one linear claim about the bits $x$ and the pads.

**Step 2.** Six rounds sum out the slot index. As in the zerocheck of [Gruen](https://eprint.iacr.org/2024/108), each round's polynomial leaves out the factor of $\mathrm{eq}$ in its own variable, and so has degree 2. In round $`b<6`$, let

```math
g_0+g_1X+g_2X^2=\sum_{i'}\mathrm{eq}(\tau_{>b},i')\,Q(\rho_{<b},X,i').
```

The prover sends $`M=g_1+p_{2b}`$ and $`M'=g_2+p_{2b+1}`$. The verifier draws $\rho_b$, sets $`e_{2b}=\tau_b+\rho_b`$ and $`e_{2b+1}=\tau_b+\rho_b^2`$, and adds $`e_{2b}M+e_{2b+1}M'`$ to $\Gamma$. At the end $`\Phi=\langle\mathbf{a},\mathbf{b}\rangle+\mathsf{C}^{*}+\Pi`$, with $`\mathbf{a}_j=\nu_j\tilde{\mathsf{A}}_j(\rho)`$, $`\mathbf{b}_j=\tilde{\mathsf{B}}_j(\rho)`$ and $`\mathsf{C}^{*}=\sum_j\nu_j\tilde{\mathsf{C}}_j(\rho)`$.

**Step 3.** Seven plain rounds, with pads $`p_{12},\ldots,p_{25}`$ and challenges $s_0,\ldots,s_6$, reduce the inner product to the product of $`a^{*}=\tilde{\mathbf{a}}(s)`$ and $`b^{*}=\tilde{\mathbf{b}}(s)`$.

**Step 4.** The prover sends $`\bar{a}=a^{*}+p_{52}`$ and $`\bar{b}=b^{*}+p_{53}`$, and the verifier draws $\theta$. All that remains to be checked is affine in $x$, so we can write

```math
\Big(\prod_bs_b\Big)\mathsf{C}^{*}+\theta a^{*}+\theta^2b^{*}+\sum_{n=3}^6\theta^n\mathsf{L}_n=\langle\Lambda,x\rangle+\Lambda_0
```

with public $\Lambda$ and $\Lambda_0$. The verifier adds $\bar{a}\bar{b}+\theta\bar{a}+\theta^2\bar{b}+\Lambda_0$ to $\Gamma$, and sets $`e_{52}=\bar{b}+\theta`$, $`e_{53}=\bar{a}+\theta^2`$ and $`e_{54}=1`$. Now $\Phi=\langle\Lambda,x\rangle+\Pi$.

This claim is about bits, but the rows hold long words. The next two steps cross that gap, much as in the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504).

**Step 5.** Seven plain rounds run on $\langle\Lambda,x\rangle$ over the bits of $j$, with pads $`p_{26},\ldots,p_{39}`$ and challenges $r_0,\ldots,r_6$. Each bit of $x$ is a field trace, and $`\mathrm{Tr}(a)=\sum_{k<64}a^{2^{-k}}`$ in $K$. So $`\Phi=\sum_{k<64}y_k+\Pi`$, where

```math
y_k=c_k\sum_j\mathrm{eq}(r,j)\,\mathsf{w}_j^{2^{-k}},\qquad c_k=\sum_i\tilde{\Lambda}_i(r)(\kappa\xi^i)^{2^{-k}}.
```

To see what comes next, suppose that there were only the terms $y_0$ and $y_1$. The first is linear in the committed words. The second is linear in their square roots, and since squaring is additive, $y_1^2$ is linear in the words themselves. If the prover sends $y_1$, the verifier has claims for both $y_0$ and $y_1^2$, and can combine them with a challenge $\sigma$ into one linear claim for $y_0+\sigma y_1^2$. With 64 terms we do this six times, halving the list each time.

**Step 6.** In round $`b<6`$ the prover sends $`M=\sum_{i\text{ odd}}y_i+p_{40+b}`$. The verifier draws $\sigma_b$, adds $M+\sigma_bM^{q_b}$ to $\Gamma$, and sets $`e_{40+b}=1`$ and $`e_{46+b}=\sigma_b`$. The list is replaced by the entries $`y_{2i}+\sigma_by_{2i+1}^{q_b}`$.

Let $\mathcal{T}$ be the map that applies these six replacements to a list of 64 elements. It is additive, and $`\mathcal{T}(y)=\sum_k\hat{\sigma}_ky_k^{2^k}`$, where $`\hat{\sigma}_k`$ depends only on $\sigma$. So at the end the claim is linear in the rows: $\Phi=\sum_l\langle\Omega_l,W_l\rangle$. The weights $\Omega_l$ are zero on the hiding positions, and on the data and the zone they are

```math
\Omega_l(c)=\mathcal{T}\big((c_k\,\mathrm{eq}(r,16c+l))_k\big),\qquad\Omega_l\langle 2c+i\rangle=z^ie_{5l+c}.
```

We will use two facts about them: $e_n=0$ for $n\ge 55$, and $`\Omega_8\langle 8\rangle=e_{44}=1`$.

The last three steps fold the 16 rows into one, and reveal it under the mask $G$.

**Step 7.** Four plain rounds run over the bits of $l$, with challenges $u_0,\ldots,u_3$. Their eight messages $M_c$ have the pads $G\langle c\rangle$, for $`c<8`$. Write $\Omega_l^{(b)}$ for the weights after $b$ folds, and let a star denote the complete fold $`\sum_l\mathrm{eq}(u,l)(\cdot)_l`$. Then $`\Phi=\langle\Omega^{*},W^{*}\rangle+\langle\Xi,G\rangle`$, where $\Xi$ holds the weights of these eight pads.

**Step 8.** The prover sends the cross terms $`\epsilon_0=\langle\Xi,W^{*}\rangle`$ and $`\epsilon_2=\langle\Omega^{*},G\rangle`$. The verifier draws $\lambda$ and sets $\Gamma:=\epsilon_0+\lambda\Gamma+\lambda^2\epsilon_2$. Now $`\Phi=\langle\Xi+\lambda\Omega^{*},W^{*}+\lambda G\rangle`$.

**Step 9.** The prover sends the row $`Y=W^{*}+\lambda G\in E^{k'}`$. It also sends the public weights $`A_c=\Omega^{*}(c)`$ for $`c<8`$, which the verifier can check all at once with one evaluation of $\mathcal{T}$. The verifier draws $v\in E$, $\mu\in F$ and one index $`\mathsf{y}_{\mathsf{s}}`$ in each stratum.

The verifier then makes three checks.

- **(V1) The claim holds for $Y$.** That is, $\langle\Xi+\lambda\hat{\Omega},Y\rangle=\Gamma$, where $\hat{\Omega}$ is $`\Omega^{*}`$ with $A$ on the data positions.
- **(V2) The weights $A$ are right.** That is, $`\tilde{A}(v,v^2,v^4)=\mathcal{T}\big((c_k\prod_{b<7}(1+r_b+w_b^{2^{-k}}))_k\big)`$, with $w=(u,v,v^2,v^4)$ and the roots taken in $E$.
- **(V3) The rows that were sent agree with the opened columns.** For each $`y=\mathsf{y}_{\mathsf{s}}`$, the value of $\iota(Y)+\sum_e\mu^eR_e$ at $\omega_y$ equals the same expression computed from column $y$ by the formulas of steps 9 and 1.

### Good challenges

A few challenges would spoil the hiding. For example, $\lambda=0$ would strip the mask from $Y$. The prover is going to search for a nonce in each round anyway, so it can skip any challenge that fails a public test. Section D shows that the following tests are enough.

The challenge $u_b$ is *good* if it meets two conditions. First, $\Omega_l^{(b+1)}\langle 8\rangle\ne 0$ for $l=\lfloor 8/2^{b+1}\rfloor$, so that the nonzero weight $\Omega_8\langle 8\rangle$ survives each fold. Second, $u_0\notin K$ if $b=0$, and $u_b\ne 0$ if $b\ge 1$.

For $\lambda$, put $\alpha_c=\Omega_2^{(2)}\langle c\rangle$, $`\alpha'_c=\Omega_0^{(3)}\langle c\rangle+\Omega_1^{(3)}\langle c\rangle`$, $\upsilon=u_2u_3$ and

```math
\delta=u_2(1+u_2)(\alpha_7\alpha'_8+\alpha'_7\alpha_8)+(1+u_3)(\alpha_5\alpha'_8+\alpha'_5\alpha_8).
```

Then $\lambda$ is good if $\lambda\ne 0$ and $`\upsilon\Omega^{*}\langle 8\rangle+\lambda\delta\ne 0`$. This *test on $\delta$* keeps a determinant in Lemma 5 from vanishing. All other challenges are good.

Goodness is a public function of the transcript, but only the prover tests it. After good challenges, the next one is good with probability at least $1-2^{-63}$. This is because $u_0$ falls in $K$ with probability $2^{-64}$, a fold of two entries that are not both zero vanishes at one point at most, and $`\upsilon\Omega^{*}\langle 8\rangle\ne 0`$.

### Compiling to a signature

**Leaves.** Let $`\mathsf{c}_0,\ldots,\mathsf{c}_{24}`$ be column $y$. It is hashed, with no salt, in three *leaf calls*. The first two values are *links*, and the last is the column's *digest*.

| Tweak | Key | Block |
| --- | --- | --- |
| $(y,0)$ | $`\mathsf{c}_{18..21}`$ | $`\mathsf{c}_{0..7}`$ |
| $(y,1)$ | the first link | $`\mathsf{c}_{16},\mathsf{c}_{17},\mathsf{c}_{22},\mathsf{c}_{23},\mathsf{c}_{24},0,0,0`$ |
| $(y,2)$ | the second link | $`\mathsf{c}_{8..15}`$ |

**Trees.** A call has room for three 256-bit values, so a node has three children. Eight values are hashed in the triples $(0,1,4)$, $(2,3,5)$ and $(6,7,P)$, and a fourth node hashes the three results. Each node has its own tweak. Two such levels, with 36 nodes in all, take the 64 digests of a stratum to one root. The $t$ roots are the *cap*.

**The chain.** The transcript is hashed by a *chain* of calls, each with the previous value as key and a counter as tweak. The chain starts from a constant, and absorbs $ak\Vert m$, the cap and each message, in zero-padded blocks.

**Grinding.** Each of the 34 messages of steps 1 to 9 ends in one 64-bit *nonce*. The call that absorbs the nonce is *live* if the $g$ low bits of long word 3 of its value are zero. We take $g=9$ for $\tau$, $g=5$ for $\theta$, $g=10$ in step 9 and $g=3$ for the other messages. Chain calls without a nonce have $g=0$. The prover takes the first nonce that is live and gives a good challenge, and gives up after $2^{g+7}$ tries. It also gives up unless (V1) holds on its own values.

**Challenges.** A challenge in $E$ is long words 0 and 1 of the chain's value. Steps 0 and 9 need more bits, so in each a *squeeze* call $H(\text{value};P\Vert P)$, at its own tweak, gives four more long words. It takes no input from the prover. All parts of a challenge and the $g$ grinding bits come from disjoint bits.

**The signature.** The verifier's input $\pi$ is the cap, the messages and nonces, and for each stratum one column with eight sibling values. The verifier checks liveness, the Merkle paths and (V1) to (V3). It takes the third input of a triple $(6,7,P)$ as a sibling like any other, and does not compare it with $P$. We write $k_V$ for its number of calls, which is 258 at $t=23$.

The device's reply is the $8t$ roots of the lower level, the messages and nonces, and for each stratum the entries $`\mathsf{c}_{0..15}`$ and four siblings. The host computes the rest of $\pi$ from these.

**Lemma 2 (completeness).** For a valid trace, $\Gamma=\Phi$ after every step, and all checks pass. If the tries are new oracle inputs, the prover gives up with probability below $2^{-179}$.

*Proof.* The first claim holds because $Q$ vanishes on Boolean points. In step 2, the sum before round $b$ is $g_0+\tau_b(g_1+g_2)$, and adding $(\tau_b+\rho_b)g_1+(\tau_b+\rho_b^2)g_2$ gives the value at $\rho_b$. In a plain round, the folded product is $h_0+h_1r+h_2r^2$ with $h_1+h_2=\langle\mathbf{a},\mathbf{b}\rangle$. In step 4, $`a^{*}b^{*}=\bar{a}\bar{b}+\bar{b}p_{52}+\bar{a}p_{53}+p_{54}`$ and every $`\mathsf{L}_n`$ is zero. Step 6 uses the additivity of $a\mapsto a^{q_b}$ and the ties between its pads. Steps 8 and 9 are identities.

For (V2), we have $`\sum_j\mathrm{eq}(w,j)\,\mathrm{eq}(r,j)^{2^k}=\prod_b(1+w_b+r_b^{2^k})`$. So the right side of (V2) is the extension of the true data weights $`\Omega^{*}(c)`$ at $(v,v^2,v^4)$.

Each of the 34 searches fails with probability at most $`(1-2^{-g}(1-2^{-63}))^{2^{g+7}}<2^{-184.6}`$. $\square$

## C. Round-by-round knowledge

A prover that has not committed to a valid trace can be accepted only by getting lucky on some single challenge. We bound the probability of that luck in each round by about $2^{-130}$, grinding included. This is the form that Fiat–Shamir needs, since each query that a forger makes to the chain is one try at one round.

Section E will read the columns out of a forger's oracle queries, and needs two allowances. A column that cannot be read is *erased*. A stratum in which the hash values of honest signatures happen to collide is conceded to the forger altogether, and called *free*. So fix arbitrary columns, some of them erased, and a set $Z$ of free strata, whose columns are all erased. The columns need not come from polynomials, so for now a row is just a function on the unerased points.

For a first message $R=(R_e)$, let $\Sigma$ be the set of unerased indices $y$ at which the three equations of step 1 hold at $\omega_y$. We first show that, for almost every $\gamma$, the first 18 rows are exactly polynomials of low degree on $\Sigma$, even if $\Sigma$ is a tiny part of the domain. This follows the degree-enforcing commitment of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573), with the bound that they state in [CAPSS](https://eprint.iacr.org/2025/061): the challenges $\gamma$ are long enough to pay for a union bound over all sets of $k'+1$ points.

**Lemma 3 (degree test).** Put

```math
\varepsilon_1=\binom{N}{k'+1}\Big(\frac{6}{2^{192}}\Big)^2\,\frac{18}{2^{64}}.
```

Except with probability at most $\varepsilon_1$ over $\gamma$, for every $R$, each of the rows $`\phi_0,\ldots,\phi_{17}`$ agrees on $\Sigma$ with a polynomial of degree below $k'$.

*Proof.* Suppose that $\phi_n$ does not. Interpolate it on $k'$ points of $\Sigma$, and add a point of $\Sigma$ where it disagrees with the result. These $k'+1$ unerased points have a parity check $\mathsf{h}$, a $K$-linear form that vanishes on polynomials of degree below $k'$. We have $\mathsf{h}(\phi_n)\ne 0$, and hence $`\mathsf{h}(\psi_{\lfloor n/3\rfloor})\ne 0`$.

Now apply $\mathsf{h}$ to the equations of step 1. Since $\mathsf{h}(R_e)=0$, each $\gamma_e$ is a root of a nonconstant polynomial that is fixed by the set of points. The three degrees are at most 6, 6 and 18. Take the union over all sets. $\square$

**Lemma 4 (round-by-round knowledge).** Let $\varepsilon=(1+2^{-70})2^{-130}$. Every transcript prefix that ends in a prover message has a *bad set* of values for the $g$ grinding bits and the next challenge, of density at most $128^{|Z|}\varepsilon$, such that the following holds. Suppose that a transcript is accepted, that its opened columns outside $Z$ are unerased, and that no round's value lies in its bad set. Then $|\Sigma|\ge k'$, and interpolating the rows on $\Sigma$ gives a valid trace.

*Proof.* Each bad set requires the $g$ bits to be zero. The set for $\gamma$ is the exception in Lemma 3, and $`\varepsilon_1<2^{-139}`$ for all three values of $t$. Outside it, either $`|\Sigma|<k'`$, a case that we leave to the column check, or the 18 rows interpolate over $K$ and fix $x$, all the pads and $G$.

Suppose that $x$ is invalid. Evaluate $\Phi$ on the interpolated values, and let $\mathcal{E}=\Gamma+\Phi$ be the error in the verifier's claim. In each round, let $\eta$ and $\eta'$ be the differences between the messages sent and those prescribed. We follow the error through the protocol, and count the challenges that let the prover get rid of it. The prover need not have tied its pads correctly, and we must allow for that.

*Steps 1 to 3.* Suppose first that an addition fails. Then some $Q(i)$ is nonzero, because the errors in a slot's constraints are bits on a basis. So the sum $\Phi$ of step 1 is a nonzero multilinear polynomial in the $\tau_b$. Its monomials become distinct powers of $\tau$, and $\mathcal{E}\ne 0$ except for at most 63 values of $\tau$.

In step 2, a nonzero error becomes $\mathcal{E}+(\tau_b+\rho_b)\eta+(\tau_b+\rho_b^2)\eta'$. This is a nonzero polynomial in $\rho_b$, with at most two roots.

In a plain round, the new error is $\eta+r(\mathcal{E}+\eta')+r^2\eta'$. When $\mathcal{E}\ne 0$ this is not constant in $r$, so it takes any one fixed value for at most two challenges. We may therefore choose which value the error must avoid. For $s_6$ we choose $`p_{52}p_{53}+p_{54}`$, the amount by which the product's tie is broken, and for the earlier rounds we choose 0.

*Step 4.* The error becomes

```math
\mathcal{E}+p_{52}p_{53}+p_{54}+a^{*}b^{*}+(a^{*}+\eta)(b^{*}+\eta')+\theta\eta+\theta^2\eta'+\sum_{n=3}^6\theta^n\mathsf{L}_n.
```

For this to vanish identically in $\theta$, we would need $\eta=\eta'=0$, every $`\mathsf{L}_n=0`$, and $`\mathcal{E}=p_{52}p_{53}+p_{54}`$. A failed addition rules out the last, and a failed linear constraint rules out the second. So the error is nonzero except for at most six values of $\theta$, and the verifier has no need to check the tie on $`p_{54}`$.

*Steps 5 and 6.* We treat the other ties in the same way. Let $`d_b=p_{46+b}+p_{40+b}^{q_b}`$, and put $J_6=0$ and $`J_b=J_{b+1}+d_b^{1/q_b}`$. These values are fixed by the rows. In step 5 we make the error avoid $J_0$ at $r_6$, and 0 before.

Suppose that $\mathcal{E}\ne J_b$ before round $b$ of step 6. The new error is $\mathcal{E}+\eta+\sigma_b(\eta^{q_b}+d_b)$. If the bracket is nonzero, just one $\sigma_b$ makes this equal to $`J_{b+1}`$. If the bracket is zero, then $\eta=d_b^{1/q_b}$ and the new error differs from $`J_{b+1}`$. So $\mathcal{E}\ne 0$ after step 6.

*Steps 7 to 9.* The rounds of step 7 are plain. In step 8 the new error is $\eta+\lambda\mathcal{E}+\lambda^2\eta'$, which vanishes for at most two values of $\lambda$. With a nonzero error, (V1) can pass only if $A$ or $Y$ is false. If $A$ is false, the two sides of (V2) differ by a nonzero multilinear polynomial, which becomes a nonzero polynomial of degree at most 7 in $v$. If $Y$ is false, it meets $`W^{*}+\lambda G`$ in fewer than $k'$ points.

*The column check.* Let $\Sigma'$ be the set of unerased indices at which all four column equations, for $Y$ and the $R_e$, hold. If $Y$ is false, or if $`|\Sigma|<k'`$, then $\Sigma'$ has at most $k'-1$ points. The prover may spread these over the strata as it likes. Let $`\mathcal{P}_n`$ be the maximum of $`\prod_{\mathsf{s}<n}(a_{\mathsf{s}}/64)`$ over nonnegative integers with $`\sum_{\mathsf{s}}a_{\mathsf{s}}\le k'-1`$. Then all the $`\mathsf{y}_{\mathsf{s}}`$ outside $Z$ fall in $\Sigma'$ with probability at most $`\mathcal{P}_{t-|Z|}`$. At the first one that does not, (V3) makes $\mu$ a root of a nonzero polynomial of degree at most 3.

The most even split puts two points in 18 strata and one in each of the others, so $`\mathcal{P}_t=2^{18-6t}\le 2^{-120}`$. Each free stratum costs a factor of at most 128. Indeed, for $`1\le n<t`$ the largest part of an optimal split has at least two points, and moving one of them to a new stratum shows that $`\mathcal{P}_{n+1}\ge\mathcal{P}_n/128`$. Also $`\mathcal{P}_1>\mathcal{P}_0/128`$, with $`\mathcal{P}_0=1`$.

With the grinding bits, the densities of the bad sets are at most these.

| Challenge | $g$ | Density |
| --- | --- | --- |
| $\gamma$ | 0 | $2^{-139}$ |
| $\tau$ | 9 | $63/2^{137}$ |
| $\theta$ | 5 | $6/2^{133}$ |
| $\rho_b$, $s_b$, $r_b$, $\sigma_b$, $u_b$, $\lambda$ | 3 | $2/2^{131}$ |
| step 9 | 10 | $`2^{-10}\max\big(7/2^{128},\,128^{\vert Z\vert}2^{-120}+3/2^{192}\big)`$ |

None exceeds $128^{|Z|}\varepsilon$. $\square$

Two steps of this proof are also [proved in Lean](../../lean/short-proofs/johnson-correlated-agreement/TriangularMasking.lean), over any field of characteristic 2. The theorems `eq_round_sound` and `plain_round_sound` say that, if the error before a round of step 2 or a plain round is nonzero, at most two challenges make it zero, whatever the differences $\eta$ and $\eta'$. Adding a fixed value to $\eta$ gives the same for a plain round whose error must avoid that value. The other proofs on this page are on paper.

## D. The view

We now show that, with good challenges, the messages and the opened columns have the same distribution for every valid trace. Most of this is easy, because most messages have a pad of their own. The difficulty is at the end, where $G$ is used more than once: it pads the messages of step 7, enters $\epsilon_2$, and masks $Y$. The unused pads in rows 12 to 15 supply the randomness that is missing.

A *view* lists all the challenges, all the messages, and the values of $`W_0,\ldots,W_{15}`$ at $n\le t+1$ given indices. It is *admissible* if its challenges are good, $A$ is the data part of $`\Omega^{*}`$, and (V1) holds.

A signature opens only $t$ columns. By allowing one more, we learn that the $W$ entries of any single closed column are still uniform, given the messages and the opened columns. That is why the leaves need no salt to hide them.

**Lemma 5 (uniform views).** For a valid trace and uniform masks, the prover, run on the challenges of an admissible view, produces that view with probability $2^{-64(9k'+114+16n)}$. The entries of $G$ and the $D_e$ at the given indices are functions of the view.

*Proof.* We go through the masks in groups, and each group makes one part of the view uniform.

*Steps 2 to 6.* These steps send 48 elements of $E$. Each is its own pad, among $`p_0,\ldots,p_{45},p_{52},p_{53}`$, plus a function of $x$ and the challenges. So they take the given values with probability $2^{-128\cdot 48}$. Fix these pads and the zone of row 11. All the weights are now fixed.

*Steps 7 to 9, on the data and the zone.* After two folds, the zones of rows 12 to 15 become

```math
\varpi_c=\sum_{l<4}\mathrm{eq}((u_0,u_1),l)\,W_{12+l}\langle c\rangle.
```

The four coefficients here sum to 1, and two of them sum to $u_0\notin K$. So they span $E$ over $K$, and $\varpi$ is uniform in $E^{10}$.

The zone weights of rows 12 to 15 vanish, so these entries do not enter rounds 0 and 1 of step 7. In round 2, $\varpi$ is the zone of the last of four rows, and in round 3, $u_2\varpi$ enters the last of two. Hence $M_c=G\langle c\rangle+\text{const}$ for $c\ne 5,7$, while

```math
M_5=G\langle 5\rangle+\langle\alpha,\varpi\rangle+\text{const},\qquad M_7=G\langle 7\rangle+u_2\langle\alpha',\varpi\rangle+\text{const},\qquad Y\langle c\rangle=\upsilon\varpi_c+\lambda G\langle c\rangle+\text{const}.
```

So we have an affine map from $E^{28}$ to $E^{27}$. It takes $\varpi$ and the data and zone of $G$ to the eight $M_c$, the cross term $\epsilon_2$, and the data and zone of $Y$. We show that it is onto.

The data of $Y$ fix the data of $G$, and six of the messages fix six of its zone entries. Choose $G\langle 9\rangle$ freely, and eliminate $\varpi$ by the zone of $Y$. This leaves three equations, for $M_5$, $M_7$ and $\epsilon_2$, in the unknowns $G\langle 5\rangle$, $G\langle 7\rangle$ and $G\langle 8\rangle$. With all vectors restricted to those three positions, their coefficients are

```math
\mathbf{r}_1=(\upsilon,0,0)+\lambda\alpha,\qquad\mathbf{r}_2=(0,\upsilon,0)+\lambda u_2\alpha',\qquad\mathbf{r}_3=\Omega^{*}.
```

On the zone $\Omega_1^{(3)}=(1+u_2)\alpha$, so $`\Omega^{*}=(1+u_2)\alpha+(1+u_3)\alpha'`$, and

```math
\lambda u_2\mathbf{r}_3+u_2(1+u_2)\mathbf{r}_1+(1+u_3)\mathbf{r}_2=\upsilon\,\big(u_2(1+u_2),\,1+u_3,\,0\big).
```

Put this vector in the place of $`\mathbf{r}_3`$, expand along it, and divide by $\lambda u_2$. The determinant of the three equations comes out as $`\upsilon(\upsilon\Omega^{*}\langle 8\rangle+\lambda\delta)`$, which is nonzero because the challenges are good.

*The rest.* The hiding entries of $W_l$ form a uniform polynomial of degree at most $t$, which makes the values of $W_l$ at $n$ points uniform. The hiding entries of $G$ then mask $Y$ on those positions, and $D_e$ masks $R_e$. None of these masks was used above. By Lemma 2, the one remaining message $\epsilon_0$ is fixed by (V1).

In all, $7k'+2(48+8+1+k')+16n=9k'+114+16n$ long words are uniform, and they determine the view. Finally, the entries of $G$ and the $D_e$ at an index are found by solving the four column equations. $\square$

### The simulator

The simulator fixes the digests first, and decides what the opened columns hold only at the end. It draws a *tape* of $3N$ uniform values, to serve as the links and digests. It uses the oracle for the nodes, the chain and the squeezes, and tries nonces in the build's order.

Through step 8 it sends uniform messages. It then sends the true $A$, and a uniform $Y$ on the hyperplane (V1). This is a proper hyperplane, since its coefficient at position $\langle 8\rangle$ is $`\lambda\Omega^{*}\langle 8\rangle\ne 0`$.

Now the indices are known. The simulator draws the $W$ entries of the opened columns, and solves for their other entries. It then *writes* the $3t$ leaf calls of these columns into the oracle's table, with their values from the tape, wherever the table is still undefined.

For fixed challenges, it produces each admissible view with $n=t$ with the probability in Lemma 5. It programs only leaf calls, and never a challenge.

## E. Unforgeability

The proof has three moves. We replace the devices by the simulator, which needs no key (Lemma 6). We read a valid trace, and so a key, out of the forger's oracle queries (Lemma 7). And we show that whoever can find such a key can also break the PRF (Lemma 8).

Throughout, the adversary makes $q$ oracle queries, and $\bar{q}=q+k_V\le 2^{128}$ includes those of the final verification. There are at most $S\le 2^{94}$ sessions. A session takes no input after its start, so it is one atomic step.

### Signing without the key

Let Sim be the game EUF with independent uniform $ask_j$, in which the simulator answers every session and a repeated query gets the stored answer. To tell Sim from EUF, the adversary needs a lucky collision, or a query that contains a secret such as a mask key or part of a closed column.

**Lemma 6 (simulation).** Under the build rule, the winning probabilities in EUF and Sim differ by at most

```math
\frac{\bar{q}S+B^2+U^2/2}{2^{256}}+2^{-353}.
```

*Proof.* We pass through a game $I$, which is EUF with private randomness in place of the secret oracle calls. Each account gets uniform $ask$ and $cs$, each pair $(j,\beta)$ a uniform $kc$, and each session uniform masks. Each session answers its $3N$ leaf calls from a tape. When it replies, it writes the calls of the opened columns, as the simulator does.

EUF and $I$ are identical until the event *Hit*, which is any of these:

- (i) Two seeds, two of the $cs$ in use, or two $kc$ coincide.
- (ii) An adversary query at a derivation or mask tweak has one of them as its key.
- (iii) A session's leaf input equals an earlier input, public or private.
- (iv) A later adversary query equals a leaf input of a closed column.

Nothing else can repeat, since distinct sessions of one pair $(j,\beta)$ have distinct blocks $m\Vert rnd$. Calls at gate and firmware tweaks either do not depend on our changes or do not reach the output.

*$`I`$ and Sim have the same distribution.* Fix the oracle and all the tapes. Then the cap, each challenge, nonce and opened index, and the decision to give up are functions of earlier messages. A session yields a given view exactly when the view agrees with these functions and the prover, run on its challenges, produces it. Such views are admissible, so by Lemma 5 each has the same probability in both games, and then so has $\bot$. The rest of the game depends on a session only through its view, so we can induct over the sessions.

*Hit is unlikely in $I$.* Event (i) costs $(U^2/2+B^2)/2^{256}$, and (ii) at most $S/2^{256}$ per query. In (iii), any one column is uniform, because $\chi_0=1$, and the links are new. So each leaf input is uniform on at least 576 bits, and the event costs at most $`S(\bar{q}+3NS)/2^{576}<2^{-353}`$.

In (iv), calls 1 and 2 of a closed column have keys that $I$ never uses. Call 0 holds eight $W$ entries, which are uniform given any view that leaves the column closed, by Lemma 5 with $n=t+1$. They are uniform given $\bot$ too, because they are uniform a priori, on the views that leave the column closed, and on those that open it. So (iv) costs $S/2^{256}$ per query. A query has only one tweak, so (ii) and (iv) together cost $\bar{q}S/2^{256}$. $\square$

### Extracting without a salt

To extract, we start from the forger's cap and follow the recorded queries down the Merkle trees to the columns. This works as long as each hash value has just one known preimage at its tweak.

Signatures of this kind often hash a fresh salt into their trees, so that different signatures never mix. We have no salt, and all $S$ sessions share their tweaks. A query then has about $S$ honest values to hit among $2^{256}$, which we can afford. But two honest trees may also collide, with no help from the forger. At $S=2^{94}$ and $t=23$, a union bound allows this a probability of $2^{-56.6}$.

We need not count such a collision as a win for the forger. It confuses the reading in one stratum out of $t$, so we concede that stratum as free. By Lemma 4, this multiplies our bound on a round's error by 128. Averaged over so rare an event, the factor is less than $1+2^{-49}$.

**Lemma 7 (extraction beside the simulator).** In Sim, the probability that the verifier accepts a statement $`(ak,m^{*})`$ that belongs to no session, and that the extractor below finds no valid trace, is at most

```math
\frac{(1+2^{-49})\,\bar{q}}{2^{130}}+\frac{\bar{q}^2}{2^{257}}+\frac{5\bar{q}S}{2^{256}}.
```

*Proof.* A *cell* is an oracle input at a proof tweak. It is an *adversary cell* if the adversary or the verifier queries it first, and otherwise a *session cell*. One tweak is a *child* of another if the scheme feeds its value into the other's input. A cell has one *child field* for each child tweak, and at most three in all. Leaf and node tweaks are *tree tweaks*, and a stratum has $192+36=228$ of them.

*Free strata.* Take exactly $S$ tapes, and their trees under the node oracle. Let $Z$ be the set of strata in which two trees have equal values at one tweak. Going from the leaves to the roots, we see that a stratum is in $Z$ with probability at most $228S^2/2^{257}$, independently of the others. So

```math
\mathbb{E}\big[128^{|Z|}\big]\le\exp\big(127\cdot 228\,tS^2/2^{257}\big)<1+2^{-49.4}.
```

The set $Z$ is independent of the chain and squeeze oracles.

*Collisions that involve the adversary.* The event *Clash* is any of these:

- (a) The value of a new adversary cell equals the value of an earlier adversary cell at the same tweak, or an earlier adversary cell's child field for that tweak.
- (b) At a tree tweak, the value of a new adversary cell equals the value that an earlier session used there. Or a session's new tape or node value equals an earlier adversary cell's value or child field for that tweak.
- (c) At a chain tweak, a live adversary cell and a live session cell have equal values.

Its probability is at most $2^{-256}$ times the expected number of pairs of a new uniform value and an earlier target. Two adversary cells form at most one pair. A session and an adversary cell at a tweak without a nonce form at most four.

At a tweak with a nonce, each new try ends the search with probability at least $2^{-g-1}$, so a session makes at most $2^{g+1}$ new tries on average. An earlier adversary cell is live with probability $2^{-g}$, which leaves two pairs on average. A later adversary cell has at most $S+S'$ targets, where $S'$ counts the live session cells that were rejected as not good, and has mean below $S$. In all, the expected number of pairs is at most $\bar{q}^2/2+5\bar{q}S$.

*Reading.* When an adversary chain cell is first queried, we read the chain backwards from it, through adversary cells. If this reaches the initial constant, it gives a prefix of a transcript: statement, cap, messages and challenges. Outside $Z$, we then read the columns downwards from the cap, through the oracle's table. We erase a column if a call is missing, or if the three zero words of its second leaf call are not zero. The input in the place of $P$ is not a child field, and we ignore it.

Assume that there is no Clash. Then two entries at one tree tweak outside $Z$ have different values, by (a), (b) and the choice of $Z$. Nor can a later entry extend what was read. Its value would equal a child field of an adversary cell, against (a) and (b), or a child field of a finished session's cell, which holds that session's value, against (b) and the choice of $Z$. So all the cells of one chain, from step 0 on, see the same columns. So does the extractor, which reads at the end and interpolates on $\Sigma$.

*The forged transcript.* No session ever queries a chain cell of the final verification. This holds for the first cell, because the statement belongs to no session. If it holds for cell $n$, then a session that queries cell $n+1$ has a different live cell with the value of cell $n$, against (a) or (c).

So these are all adversary cells. By (a), they were first queried in order and had their prefixes then, and their opened columns outside $Z$ are the ones that we read. Draw each squeeze value together with the cell that it follows, which we may do because its input is new by (a) and (c). Given the tapes, the node oracle and the past, a new chain cell with its new squeeze is uniform. It lands in its bad set of Lemma 4 with probability at most $128^{|Z|}\varepsilon$, and if no cell does, the extractor finds a valid trace. Sum over $\bar{q}$ cells, and take the mean over $Z$. $\square$

### From the PRF to one-wayness

The usual proof that a PRF is one-way in its key takes an output longer than the key, so that a random string almost never has a preimage. But $f$ maps 256 bits to 256 bits, and an inverter might do just as well on random strings.

To see why this is no obstacle, take a single key and a deterministic inverter. Count the keys $k$ for which it answers $k$ on input $f(k)$. Divided by $2^{256}$, this count is its probability of inverting a uniform string. It is also its probability of returning the very key behind a real public key, and that key can be tested on a second block. So either the inverter does worse on random strings or it recovers true keys, and each gives a distinguisher. [Chase et al.](https://eprint.iacr.org/2017/279) prove the case of one key in this way, in their Theorem D.2.

With $U$ keys, guessing which one the inverter will choose would lose a factor $U$. We avoid the guess by giving real keys to a random half of the accounts.

**Lemma 8 (one-wayness without a factor $U$).** For any block $M_0$,

```math
\mathrm{Adv}_U^{\mathrm{ow}}\le 4\,\mathrm{Adv}^{\mathrm{prf}}(U)+2^{-255},
```

where the distinguishers run the inverter, make at most two queries per key, and make at most $U+1$ more evaluations of $H_0$.

*Proof.* Let $\mathsf{r}$ be the inverter's success probability, and let $\mathcal{J}$ be a uniform subset of the accounts. In the experiment $`X_{\mathcal{J}}`$, the inverter gets $o_j=f(k_j)$ for $j\in\mathcal{J}$, and a uniform $o_j$ otherwise. Let $\mathsf{a}$ be the probability that it inverts a uniform string, by outputting $(j,k)$ with $j\notin\mathcal{J}$ and $f(k)=o_j$. Let $\mathsf{b}$ be the probability that it recovers a true key, by outputting $(j,k_j)$ with $j\in\mathcal{J}$.

Fix $j$ and a set $\mathcal{J}'$ without $j$. Summing over $k$ in place of $o_j$, the probability of inverting $o_j$ in $`X_{\mathcal{J}'}`$ is

```math
2^{-256}\sum_k\Pr[\text{output }(j,k)\mid o_j=f(k)].
```

This is also the probability of the output $(j,k_j)$ in $`X_{\mathcal{J}'\cup\{j\}}`$. All subsets are equally likely, so $\mathsf{a}=\mathsf{b}$.

Our first distinguisher uses keys of its own on $\mathcal{J}$ and its oracles at $M_0$ elsewhere, and accepts if the inverter succeeds outside $\mathcal{J}$. Against random functions it accepts with probability $\mathsf{a}$. Against real keys, $\mathcal{J}$ is independent of what the inverter sees, so it accepts with probability $\mathsf{r}/2$.

The second uses its oracles on $\mathcal{J}$ and uniform strings elsewhere. It accepts if $j\in\mathcal{J}$ and the returned key matches oracle $j$ on a second block. This has probability at least $\mathsf{b}$ against real keys, and at most $2^{-256}$ against random functions. Together they give $`\mathsf{r}/2\le 2\,\mathrm{Adv}^{\mathrm{prf}}(U)+2^{-256}`$. $\square$

### The theorem

**Theorem 1 (unforgeability).** In the model of Section A and under the build rule, let $\bar{q}\le 2^{128}$ and $U\le S\le 2^{94}$. Then, for each of the three parameter sets,

```math
\mathrm{Adv}^{\mathrm{euf}}\le\frac{(1+2^{-49})\,\bar{q}}{2^{130}}+\frac{\bar{q}^2}{2^{257}}+\frac{6\bar{q}S+B^2+U^2+3}{2^{256}}+5\,\mathrm{Adv}^{\mathrm{prf}}(U),
```

where the distinguishers run the adversary, sample the oracle and simulate $S$ sessions.

*Proof.* Pass to Sim by Lemma 6, and observe that Sim uses only the public keys $ak_j$. If a winning $`(ak_j,m^{*})`$ is the statement of some session, then two accounts share a public key. A distinguisher that looks for equal values at $M_0$ bounds this by $\mathrm{Adv}^{\mathrm{prf}}(U)+U^2/2^{257}$. Otherwise, Lemmas 7 and 1 give a preimage of $ak_j$ to an inverter that samples the oracle and runs Sim. Apply Lemma 8 to that inverter. $\square$

Lemma 6 also shows that the host learns nothing beyond $ak$ from a build that follows Section A.

Two details of the scheme matter to our bound when $S$ is large. Without the test on $\delta$, the proof would lose about $S/2^{128}$, which is $2^{-34}$ at $S=2^{94}$. And the masks are read directly from calls on $m\Vert rnd$. Had we first hashed each session's inputs to a 256-bit key, some two sessions would share their masks with probability about $2^{-69}$.

## F. Faults

Theorem 1 assumes that the device computes correctly. Someone who can glitch it gets to see other computations on the same key, and we attack our own signer in this way to find out which defenses help. The trials in this section inject faults into the emulated firmware of Section I.

### Reused masks

**Proposition 2 (mask reuse gives the key).** Suppose that several outputs are made from the trace of $ask$ and one set of masks, and open $k'$ distinct columns between them. Then they determine $ask$.

*Proof.* Rows 0 to 15 are the same polynomials of degree below $k'$ in every output, and their coefficients contain the trace. $\square$

At $t=23$, two independent openings show the 42 columns needed unless they agree in five or more strata, which has probability $2.5\cdot 10^{-5}$. So an attacker wants the same masks under different challenges, and [we tested two ways](../../code/signing/one-call-device-signatures/device/reuse.out) of getting them. Both had the gate, described below, switched on.

The first needs no fault. Take two builds that try nonces in different orders and share a constant identifier, and ask both to sign the same $(m,rnd)$. This gave our signer's key in all five trials, and so did an identifier that hashes only a shared part of the firmware. With digests of the whole firmware, or with fresh $rnd$, it gave the key in none.

The second is a differential fault, like those of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355). It flips one bit of a column's digest, in both runs, and then replays the request without the fault. This gave our signer's key in all five trials with equal $rnd$, and in none with fresh $rnd$. Any input from the host that reached the challenges after the masks were fixed would have the same effect as this fault. FAEST's signers share two of the dangers in this section, a second order of counters and the release of an invalid proof, and [note 000006](../../../000006-faest/README.md#recommendations-for-signers) gives rules against them.

### Two runs and a gate

The natural defense against a fault is to compute everything twice and compare. After the user's approval, the device latches $(m,rnd)$ and runs the build twice, each time from the seed. The output is cut into chunks of 512 bytes. Their number is fixed by the parameter set, and is at most 35.

Run 1 sends nothing, and stores only a keyed 128-bit *tag* of each prefix of chunks. If it gives up, the session ends. In run 2, the *gate* lets a chunk out if its tag matches, and otherwise stops the session for good. It ends the session after the last chunk. We call the place where it stops the *stop index*.

In the *one-run model*, a fault replaces the chunks of one of the two runs by any function of that run's memory. The tag is a random function. Neither the fault nor the adversary evaluates it or reads the stored tags. The seed, the path, the latched inputs, the code and the gate are not faulted. In this model the gate almost never lets out a wrong chunk, so what remains to worry about is where it stops, and when.

Without faults, a replay tells the adversary nothing new, and Section A does not count it as a session. But one request can be replayed with a different fault each time. So throughout Section F, a repeated request counts as a new session.

**Proposition 3 (one faulted run).** Let $`S_{\mathrm{f}}`$ sessions be faulted in the one-run model. In (2) and (3), let the running time depend only on the fault-free output and the stop index.

(1) Except with probability $`S_{\mathrm{f}}/2^{128}`$, every session sends a prefix of its fault-free output.

(2) If the stop index can be computed from the fault's description and that output, then Theorem 1 holds with $`S_{\mathrm{f}}/2^{128}`$ added, where $\bar{q}$ also counts the oracle calls that this computation makes.

(3) Otherwise, let the faults reach only $`U_{\mathrm{f}}`$ seeds, named in advance, and at most $`T_{\mathrm{f}}`$ sessions of each. Let the devices of a seed refuse all sessions after $L$ early stops in total. Then the advantage is at most $`S_{\mathrm{f}}/2^{128}`$ plus $`(U_{\mathrm{f}}+1)(35T_{\mathrm{f}}+1)^L`$ times the bound of Theorem 1, where $\bar{q}$ also counts the calls of all sessions of these seeds.

*Proof.* (1) An ideal gate would compare the chunks themselves, so whatever it sends is sent by the clean run. It never reads the tag. The real gate differs from it only if the first unequal pair of prefixes has equal tags, which has probability $2^{-128}$.

(2) A forger in the fault-free game asks for the whole output, and forwards the prefix.

(3) Take the ideal gate. The forger guesses which named seed the forgery will be for, or that it will be for none. It draws the other named seeds itself, and runs their devices and faults. For the guessed seed, it also guesses the list of early stops, and forwards prefixes accordingly. That list has at most $L$ pairs of a faulted session's number and a stop index, so there are at most $`(35T_{\mathrm{f}}+1)^L`$ possibilities. Once the oracle, the seeds and all randomness are fixed, the real run has one target and one list. The guess is independent of them, and when it is right the adversary sees the same in both games. $\square$

### Stopping leaks the key

Even a single bit flip can violate the condition in (2). In step 5 the device computes with $\langle\Lambda,x\rangle$, in which each trace bit decides whether a public weight is added. Flip one bit of one weight, for one use. If the trace bit is 0, nothing changes and the signature comes out. If it is 1, the runs differ and the gate stops.

The trace is the same in every signature, so each such fault reads one more bit of it, however fresh $m$ and $rnd$ are. With precisely placed faults in either run, [256 approved sessions](../../code/signing/one-call-device-signatures/device/stops.out) gave $ask$ in all five trials.

This is an ineffective-fault attack, of the kind that [Dobraunig et al.](https://eprint.iacr.org/2018/071) study, and the difficulty is an old one. [Gennaro et al.](https://doi.org/10.1007/978-3-540-24638-1_15) (TCC 2004) showed that an attacker who can set bits of a signing key learns it bit by bit. As [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) explain, security against faults on the key itself needs a bound on faulty queries, self-destruction or key updates. A device that stores only its seed has none of these.

The limit of $L$ stops in (3) is such a defense, and it needs state, in the form of a *fault counter*. The device must record a stop before each session and clear it only once the last chunk is out, so that a power cut counts. Restoring the seed on another device resets the count. So if no rollback or restore lowers the count of a device, $L$ is the limit of one device times the number of devices that the attacker can reach.

For the bound to say anything, the limit has to be very small. At $`T_{\mathrm{f}}=2^{10}`$, each allowed stop weakens the whole bound by 15 bits, PRF term included. Take one named seed and the numbers of Section H, where $c$ is the assumed strength of the PRF in bits. The bound in (3) then exceeds 1 from $L=2$ if $c$ is 128 or 133, and from $L=3$ if $c=145$. For any $c$ it exceeds 1 from $L=4$, once $2^{64}$ sessions of that seed put some $2^{77}$ calls in $\bar{q}$. We leave open whether splitting the trace into random shares would help.

### So does the running time

Our firmware does not meet the timing condition of Proposition 3. A faulted run searches for its nonce on a faulted message, even in a session that sends nothing, and the running time depends on how many tries that takes. If $rnd$ repeats, the adversary knows the clean message. It can then test each guess at what the fault added, by running the search itself and comparing the number of tries.

We flipped one bit of a stored weight from a chosen moment on, and let the adversary see the exact number of tries in the next round. In [three trials](../../code/signing/one-call-device-signatures/device/timing.out), 131 or 132 faults gave all 512 bits of the final state $`\mathsf{S}_{14}`$, and hence the key, with nothing sent. That is 3.9 bits per fault, though $ak$ already fixes half of those bits.

With fresh $rnd$, the block being searched holds padded words that are never sent. We expect the time then to show only the round at which the two runs part, but have not proved it.

### The same fault in both runs

The gate cannot see a fault that hits both runs alike, and here fresh randomness takes over. Mixing it into derived randomness is called hedging, and [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study which faults it stops in Fiat–Shamir signatures.

The flipped digest above did its harm by opening new columns under old masks. If masks are never reused, it does not matter which $t$ columns are opened, since Lemma 5 holds for any indices. The next proposition extends this to a class of faults in building and opening the trees. It counts $3N$ leaf calls in a run to commit, and at most $24t$ more to rebuild the siblings of the opened columns.

**Proposition 4 (device randomness).** Drop the build rule, so that a request names the build itself, and builds may share $\beta$. Count every request as a session. Let the device draw $rnd$ with min-entropy $\mathsf{e}$ given the past, from a source that reads neither the keys nor the oracle and that the distinguishers run as part of each session, and let each account have at most $T$ sessions. In $`S_{\mathrm{f}}`$ sessions, let both runs be changed alike in these ways:

- Digests, node values and opened indices are replaced by functions of the digests, the node values and earlier messages.
- The key and block of each leaf call get an XOR offset, computed from the same data. The offsets of a run agree with one of at most $2^{300}$ tables, which are fixed before the session and indexed by the call's place in the run and its column index.
- Sent words are replaced by functions of the indices and of the words due so far.

If $`\bar{q}+2^{18}S_{\mathrm{f}}\le 2^{128}`$, then Theorem 1 holds with this sum in place of $\bar{q}$ in all but the first term, and with $ST/2^{\mathsf{e}}$ added.

*Proof.* Except with probability $ST/2^{\mathsf{e}}$, no two sessions of an account have the same $rnd$. Then no masks are reused, which is all that Lemma 6 takes from the build rule. The last kind of change only post-processes the view. For the other two we revisit Lemmas 6 and 7. The two runs of a faulted session are changed alike, so they make the same calls, and we count those of one run. The limit on tries allows $2^{16}+2^{12}+2^{17}+31\cdot 2^{10}=232{,}448$ calls with a nonce. For $t\le 26$ the others number below 7,000: at most $3N+24t$ leaf calls, $36t$ node calls to commit and $4t$ to rebuild, and fewer than 100 chain and squeeze calls. So a faulted session makes at most $2^{18}-2^{14}$ different calls at proof tweaks. After counting these in $\bar{q}$, the stated bound still has a slack of $`2^{14}S_{\mathrm{f}}(\bar{q}+6S)/2^{256}`$.

*Lemma 6.* In $I$ and Sim, we answer a faulted session's leaf calls by a public rule. A call gets the value of an earlier call of the session at its tweak if their offsets are equal and, for calls 1 and 2, this rule gave one value to the calls that made their links. Otherwise it gets a new tape value. Both games write all the calls of the opened columns, with their offsets. The cap, challenges and indices are still functions of the tape, the oracle and earlier messages, and Lemma 5 allows any indices, so the two distributions are equal.

Hit can now happen in three more ways, whose total fits in the slack.

- A session has at most $t+1\le 27$ inputs per leaf tweak. Two that the rule treats as different either are different or have keys from independent tape values. This costs less than $2^{15}/2^{256}$ per session.
- In (iii), the tweak of an earlier input names the column, and a column plus a fixed offset is uniform. So each further choice of a table, a place in the run, and an input of another session or of the adversary costs $2^{-576}$. The sum is below $`S_{\mathrm{f}}(\bar{q}+2^{13}S)/2^{263}`$.
- In (iv), the key of calls 1 and 2 of a closed column is an unused tape value plus an offset. Call 0 holds uniform entries plus an offset that is fixed by the tape, the oracle and the view. (If the session gives up, it rebuilds nothing, so the tape and the oracle alone fix the offset.) This costs $`27S_{\mathrm{f}}/2^{256}`$ more per query.

*Lemma 7.* Count every call of a faulted session as an adversary cell, made at that moment. A leaf call's tweak and child field are fixed before its tape value is drawn, which is all that Clash uses, and a call that is never written is not in the table. The induction still shows that no session queries a chain cell of the final verification. So those cells are read between sessions, when all the writes of finished sessions are done, and only $\bar{q}$ cells are charged $\varepsilon$. $\square$

For $\mathsf{e}=256$, $T=2^{64}$ and $S=2^{94}$, the added term is $2^{-98}$.

The offsets cover a bit flipped in a link, a column buffer or a stored coefficient while committing or opening, because evaluation is linear with public constants. For a flip at a given place and time, the offset can also depend on the indices opened so far and on how far the run has come. In our firmware each index stays in its stratum, which leaves fewer than $2^{157}$ lists, and a run takes fewer than $2^{29}$ cycles. So $2^{300}$ tables are enough.

### A wrong trace

Lemma 5 hides only a valid trace. If a fault spoils the trace and the reply still goes out, anyone can compute the amount by which (V1) fails. With the checks removed, [that amount](../../code/signing/one-call-device-signatures/device/wrong_trace.out) usually showed five trace bits after a flip of one bit, and 52 to 115 after a change to one short word. This is why the prover checks (V1) on its own values.

The device also makes a *trace check*. It builds the trace three times in each run: to commit, for the rounds, and to open. It hashes each copy in 16 chained calls at gate tweaks, and gives up unless the three hashes agree. In step 2 it uses the *short form*, with $`\mathsf{C}'_{i,j}=\mathsf{A}_{i,j}\mathsf{B}_{i,j}`$ in place of $`\mathsf{C}_{i,j}`$, which changes nothing on a valid trace.

**Proposition 5 (wrong trace in both runs).** Let the three traces and $ak$ be arbitrary, but independent of the oracle at proof and gate tweaks. Let all else run as prescribed, and let the oracle inputs that give the challenges be new. Unless the traces are equal and valid for $ak$, the session sends nothing, except with probability $77/2^{128}$, or $20/2^{128}$ in the short form.

*Proof.* Different traces have equal hashes with probability at most $16/2^{256}$. So let them be equal and invalid, and follow the error as in Lemma 4. From step 3 on, the messages are the prescribed ones. With $`\mathcal{E}_2`$ for the error after step 2, (V1) therefore fails by

```math
\lambda\prod_bu_b\prod_br_b\,\Big(\mathcal{E}_2\prod_bs_b+\sum_n\theta^n\mathsf{L}_n\Big),
```

and run 1 gives up unless this is zero. Good $\lambda$ and $u_b$ are nonzero, and $\prod_br_b$ vanishes with probability at most $7/2^{128}$. If some $`\mathsf{L}_n\ne 0`$, the bracket vanishes for at most six values of $\theta$.

Otherwise an addition fails, and $\prod_bs_b$ costs another $7/2^{128}$. In the protocol as written, $`\mathcal{E}_2`$ is the error after step 1, which is zero for at most 63 values of $\tau$. In the short form it is $`\sum_j\nu_j(\tilde{\mathsf{C}}_j+\tilde{\mathsf{C}}'_j)(\rho)`$, a nonzero multilinear polynomial in six variables, which costs $6/2^{128}$. $\square$

### What remains exposed

These propositions do not cover a fault in both runs on the seed, path, signing key, mask keys, masks, pads, evaluation constants, chain state, challenges, weights or the latched $m$. For example, a flip in the path before the keys are derived, or in $ask$ before $ak$ is computed, leaves three equal and valid traces, so Proposition 5 does not stop it. The device then signs $m$ for another path of the seed, or under a related key.

Nor do the propositions cover a run made before approval, or power analysis. The offsets in Proposition 4 may not depend on a secret. And when a secret decides whether or where the device stops, only Proposition 3(3), with its fault counter, gives a bound on forgery.

The firmware must also be honest. The free slots, the pads $`p_{55},\ldots,p_{79}`$, the input in the place of $P$, the nonces and $rnd$ give malicious firmware a channel to the host that cannot be checked.

## G. Use inside the wallet proof

Once key and signature are hidden, the wallet proof has to show that the notes being spent belong to keys whose devices approved spending those very notes in this transaction.

### Policies and messages

The circuit has a fixed number $\varrho$ of *signature checks*. An account's *policy* lists the $\varrho$-tuples of public keys that may spend, each key tagged with its scheme and type. Any threshold up to $\varrho$ can be written by listing the allowed subsets, padded by repetition. With two checks, a 2-of-3 account lists its three pairs of keys, and a sole owner lists $(ak,ak)$. We write $pol$ for the root of a hash tree of fixed depth over the list, and a note's commitment is $\mathrm{Com}(pol,\cdot)$.

A transaction has numbered parts, with one wallet proof each. Each part has a hidden list $\mathcal{L}$, which holds a fresh salt, the spent notes, a range $rg$ of part numbers and a fee cap. The range names the parts that one signature covers. The chain sees only the 32-byte *list commitment* $\Psi(\mathcal{L})$.

The signed data $tx$ contain an expiry height and, for each part, the commitments of the new notes and the list commitment. They omit the nullifiers, the anchor (the note-tree root that the proof refers to) and the fee level, so that these can change after signing. The device signs $m=\mathrm{Msg}(\mathrm{Sighash}(tx),rg)$, where $\mathrm{Msg}$ and $\mathrm{Sighash}$ are hashes.

The statement of part $i$ holds $\mathrm{Sighash}(tx)$, $i$ and the part's list commitment. The witness opens that commitment to the notes spent and a range that contains $i$. It opens the notes to one $pol$, and $pol$ to a tuple. Each signature check then verifies $V(ak,m,\pi)=1$ for its key of the tuple.

### Theft

In the game THEFT, the adversary gets the public keys, and an oracle that stands for the devices. On input $`(j,\beta,tx,rg,(\mathcal{L}_i)_{i\in rg},rnd)`$, the oracle checks the list commitment of every part in $rg$, and records each $`(tx,i,\mathcal{L}_i)`$ as *approved* by key $j$. It then computes $m$ and returns $\mathrm{Sign}(j,\beta,m,rnd)$. Honest keys sign nothing else.

The adversary registers notes, with their policies and openings, and outputs $`tx^{*}`$ with a proof for a part $`i^{*}`$. An extractor outputs a witness, without further signing queries. We write $\mathrm{Adv}^{\mathrm{ext}}$ for the probability that the proof is accepted and the witness is invalid.

An accepted proof is a *theft* if the witness is invalid, or if its list $`\mathcal{L}^{*}`$ spends a registered note without approval. That means that every tuple of the note's policy has an honest key that did not approve $`(tx^{*},i^{*},\mathcal{L}^{*})`$. An honest key is one of the $ak_j$, tagged with this scheme and its key type.

**Proposition 6 (theft).** For every $H$,

```math
\Pr[\mathrm{theft}]\le\mathrm{Adv}^{\mathrm{ext}}+\mathrm{Adv}^{\mathrm{cr}}+\mathrm{Adv}^{\mathrm{euf}}.
```

Here $\mathrm{Adv}^{\mathrm{cr}}$ covers collisions of $\mathrm{Com}$, the policy tree, $\Psi$, $\mathrm{Msg}$ and $\mathrm{Sighash}$. The forger runs the adversary and the extractor, with the same sessions. For fixed $\varrho$ and depth, the circuit and the format of the statement do not depend on the policy or the tuple.

*Proof.* Take a theft with a valid witness. Its tuple is in the registered policy, or the two openings give a collision. So some honest key has an accepted $\pi$ on $`m^{*}`$, without having approved $`(tx^{*},i^{*},\mathcal{L}^{*})`$. If the key never signed $`m^{*}`$, this is a forgery.

Otherwise $`m^{*}`$ is the message of a query on some $(tx,rg)$. If this is not $`(tx^{*},rg^{*})`$, then $\mathrm{Msg}$ or $\mathrm{Sighash}$ collides. If it is, then $`i^{*}\in rg`$, and an approved list other than $`\mathcal{L}^{*}`$ opens the same list commitment. $\square$

The proposition covers neither fees nor replay. [The page on line signatures](aes-line-signatures.md) discusses both after its Proposition 17, which has the same form. Nor does the game cover making a note unspendable. The nullifier key stays with the host, and the constraints on balance and nullifiers do not read $\pi$.

### Two assumptions

To conclude that theft is unlikely, we need two assumptions besides collision resistance and those of Theorem 1. The first is that $\mathrm{Adv}^{\mathrm{ext}}$ is small, even under [recursion](../../07-recursion.md) and when the prover has a signing oracle. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction beside such an oracle cannot be taken for granted.

The second connects $\mathrm{Adv}^{\mathrm{euf}}$ to Theorem 1. The circuit evaluates the calls at proof tweaks, so the forger of Proposition 6 faces the concrete hash. We assume that it has a counterpart for which those tweaks are a programmable oracle, shared with the devices. Section 4 of [the quantum analysis](preimage-proof-signature.md) states an assumption of this kind for one of our designs.

[Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can fail when the relation being proved can evaluate the challenge hash. The device's relation is a single call with a fixed counter and block, committed before any challenge, but we have not proved that this puts it outside their setting.

Two of our other schemes need less of this. [A device proof with an on-chain tag](seed-device-proofs.md) avoids the signing oracle and the programming, and [the hypertree](ladder-hypertree-signatures.md) avoids the second assumption.

### What is kept, and what is given up

On chain, $\pi$ and $ak$ are hidden as far as the wallet proof hides its witness. Privacy also needs the list commitment's salt to be unpredictable and never to repeat. Any proof of ledger privacy that uses unforgeability inherits the two assumptions.

The host can [prove again without a new signature](../../goals.md#r7), for new nullifiers and a new anchor, until the signed expiry. The [fee can rise after signing](../../goals.md#r8), up to the signed cap, if $\Psi$ ends in a suitable hash chain. [The page on the fee ladder](../recursion/subset-closed-stamps.md) proves this under its own assumptions, and our circuit contains a chain of that kind. Addresses can still be fresh for each sender, since each hashes $pol$ with its own nullifier key.

For a one-key policy, neither the device nor the host has to keep any state. Keys come from the seed and the path, masks and salt are fresh, and a lost $\pi$ is signed again. A shared policy does need the other signers' public keys, which neither the seed nor the chain supplies.

Compared with Tachyon's signatures, we give up the following.

- We no longer have [a device that never proves](../../goals.md#r5), or [signing and proving in either order](../../goals.md#r6).
- Tachyon authorizes each action (a spend or an output) separately, but one of our proofs spends the notes of one policy. Two owners need two linked proofs, and that shows.
- A remade proof keeps its list commitment and outputs, so someone who sees both broadcasts can link the old and new nullifiers.
- A [hired prover](../../goals.md#r4) sees $ak$, can link the whole account, and keeps a signature that it can show to others.
- Looking alike has a price. To hide thresholds, everyone pays for all $\varrho$ signature checks. A transaction without spends must fill them with a key of the host's, or show its kind. Signers that cannot run this prover need another type of check, which either shows or puts both verifiers in the circuit.

## H. Parameters

### Three sets

The verifier makes $7t$ calls for the opened columns, two squeezes, and

```math
1+\lceil t/2\rceil+\lceil(7k'+1)/8\rceil+32+\lceil(2k'+17)/8\rceil
```

calls for the chain. These five terms absorb the statement, the cap, the first message, the 32 middle messages and the last message. The reply has $512t+72k'+1328$ bytes. [We compute](../../code/signing/one-call-device-signatures/bounds.py) the following, and the Rust code's counts of calls and bytes agree.

| $t$ | Error of the last round | Error $\varepsilon_1$ of the degree test | Calls $k_V$ | Reply, bytes |
| --- | --- | --- | --- | --- |
| 23 (default) | $2^{-130.0}$ | $2^{-162.4}$ | 258 | 16,128 |
| 24 | $2^{-135.2}$ | $2^{-154.6}$ | 266 | 16,712 |
| 26 | $2^{-135.2}$ | $2^{-139.2}$ | 284 | 17,880 |

Opening more columns does not improve Theorem 1, since the plain rounds hold all three sets at $\varepsilon\approx 2^{-130}$. The field $E$ limits the round error to about $2^{-128-g}$. So [our stronger profile P2](../../conventions.md#security-bounds), with error $2^{-256}$, needs a wider field, and Section 5 of [the quantum analysis](preimage-proof-signature.md) specifies such a set.

### The classical bound

Take $U=2^{30}$, $S=2^{94}$ and $B\le 2^{40}$, and leave out the PRF term for now. All those sessions add only $2^{-159.4}$ per query and a constant below $2^{-175}$, with $2^{-98}$ more under Proposition 4. The bound reaches $1/2$ at $\bar{q}=2^{127.6}$, as it would with no sessions. Counting $\bar{q}+S$ as the adversary's work, the ratio of work to the bound is at least $2^{128.4}$ for all $\bar{q}\le 2^{128}$. (Without free strata the constant would be $2^{-56.6}$, though these two figures would not move.)

The PRF term is where the sessions hurt, because the distinguishers must simulate them. [We estimate](../../code/signing/one-call-device-signatures/levels.py) that a simulated session takes under $2^{14}$ steps on average, each worth one hash call, for about 7,400 random draws and 59,000 products in $K$. So, counting the adversary's time as $\bar{q}$, the distinguishers use time and memory $T_{\mathrm{D}}=\bar{q}+2^{108}$.

Suppose that $\mathrm{Adv}^{\mathrm{prf}}(2^{30})\le T_{\mathrm{D}}/2^c$. Assuming 128-bit security for all $2^{30}$ keys together means $c=128$, and exhaustive search for any one of these 256-bit keys corresponds to $c=226$. Here is [the whole bound](../../code/signing/one-call-device-signatures/levels.py) under three such assumptions.

| Assumed $c$ | $\bar{q}$ at which the bound is $1/2$ | Bound at small $\bar{q}$ | Least ratio of $\bar{q}+S$ to the bound | Least ratio of $T_{\mathrm{D}}$ to the bound |
| --- | --- | --- | --- | --- |
| 128 | $2^{124.6}$ | $2^{-17.7}$ | $2^{111.7}$ | $2^{125.5}$ |
| 133 | $2^{127.4}$ | $2^{-22.7}$ | $2^{116.7}$ | $2^{128.1}$ |
| 145 | $2^{127.6}$ | $2^{-34.7}$ | $2^{128.4}$ | $2^{128.4}$ |

So to guarantee a ratio of $2^{128}$, we must assume $c>144.3$ if each signature counts as one unit of work. If it counts as the $2^{14}$ steps that simulate it, $c=133$ is enough. Either asks more than a 128-bit claim gives.

### Quantum attackers

Proposition B(i) of [the quantum analysis](preimage-proof-signature.md) bounds the probability of a quantum forgery against this prover, used on its own and without faults. Its proof uses our leaf layout, which puts 512 hidden bits in each of the first and last leaf calls. It needs $f$ to be one-way under many keys, which it takes as an assumption of its own. The level required does not follow from a 128-bit claim, even through the reduction to the PRF.

Take the same numbers of keys and signatures, with $2^{10}$ builds, one-wayness at its generic value, and queries that XOR their answer into a register. [The bound](../../code/signing/preimage-proof-signature/bounds.out) then reaches $1/2$ at $2^{63.9}$ quantum queries, and 1 at $2^{64.4}$, if at most $2^{77}$ classical calls are made besides the signers' own. Its constant term grows with those calls, from $2^{-67.9}$ at $2^{52}$ to about $2^{-24}$ at $2^{77}$. Theorem A of that page treats a variant with the chain in another order.

## I. Measurements

[Our Rust code](../../code/shared/blake3-proof/auth/src/one_call.rs) has a prover and the circuit verifier, for one key type. That prover is not a device signer: it runs once with no gate, is not constant-time, has a constant $\beta$, and draws $rnd$ from the operating system.

The device figures and fault trials come from [a signer for the Cortex-M4](../../code/signing/one-call-device-signatures/device), in C and assembly, with key derivation, the firmware digest, the trace check and the gate. It has no fault counter, and takes $rnd$ and the approved message from its caller. On 20 inputs for each parameter set, its emulated replies equal those of the Rust prover byte for byte, and pass the verifier.

### On the device

The signer computes the rows in bitsliced form and never uses a secret to index a table. When we held the challenges fixed, eight inputs produced identical address traces and identical cycle counts, assuming a long multiply that completes in one cycle. Its running time does vary with public values, though: the nonce tries, some of the challenges and the opened indices. The counts below come from [the emulator](../../code/signing/one-call-device-signatures/device/cycles.out).

| $t$ | Cycles, two runs | RAM | Calls in one run, without tags and firmware digest |
| --- | --- | --- | --- |
| 23 (default) | 61 million | 19.5 kB | 8,168 |
| 24 | 63 million | 19.7 kB | 8,432 |
| 26 | 67 million | 20.3 kB | 8,962 |

The cycles are read off at the mean number of nonce tries, and cover neither memory wait states nor sending the reply. At $t=23$ a run makes 5,773 calls for the trees, 1,879 for the chain and its nonces, 466 for the masks, which it draws three times to save memory, and 50 for the keys and the trace check. The tags add 252 calls and the firmware digest 961. At this $t$, unlucky grinding adds 8 million cycles at the 99th percentile, and at most 510 million. Tables indexed by secrets would save only 3%.

The signer does not pad its nonce searches. The hypertree, in Section H of [its page](ladder-hypertree-signatures.md), pads the total number of tries, and refuses one request in $2^{20}$. The same padding here, to [15,180 tries](../../code/signing/one-call-device-signatures/levels.out) in a run, would add about 29 million cycles at $t=23$.

The firmware is the prover alone, of 61 kB. Hashing it takes 2 million cycles over the two runs, and hashing a 1 MiB firmware would take 34 million. Likewise, the RAM leaves out the system, the display and USB. Inside [our wallet firmware](../../code/shared/device-shell), of 109 kB, [a whole approval](../../code/signing/one-call-device-signatures/device/wallet.out) takes 68 million cycles, with 19.9 kB in use while signing. That lies between the 2 to 10 kB that [Klinec and Matyas](https://eprint.iacr.org/2020/281) reported in 2020 for secure elements, and the 100 kB or so that they reported for microcontroller wallets.

### In the wallet proof

We put the verifier in a payment with two spends and two outputs, in [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md) at a round error of $2^{-132}$ or less. The rest of the circuit makes 485 calls, with trees sized for 100 transactions per second. Sizing them for 50,000 adds 96 calls ([counts](../../code/signing/one-call-device-signatures/payment_counts.out)).

A signature check's field arithmetic, 928 products and 1,088 sums of up to eight products, needs no further calls, since this proof system provides some arithmetic over $F$ beside each call. In a proof system that has to build it from gates, it would outweigh the hashing. Leaving out squarings and products by constants, [it comes to](../../code/signing/one-call-device-signatures/levels.py) about 9,800 products in $K$, which take as many gates as 740 calls. In ours, each check does add 55,000 nonzero entries to the constraint matrices, against about 120,000 for the hypertree and 14,000 for the rest of the circuit.

| Signature | Checks | Calls in the circuit | Wallet proof | Calls to verify it in another proof | Proving time |
| --- | --- | --- | --- | --- | --- |
| This scheme | 1 | 743 | 74 kB | 1,252 | 0.17 s |
| | 2 | 1,001 | 76 kB | 1,306 | 0.20 s |
| | 3 | 1,259 | 81 kB | 1,379 | 0.21 s |
| | 4 | 1,517 | 85 kB | 1,453 | 0.23 s |
| Hypertree, shared roots | 1 | 1,115 | 79 kB | 1,348 | 0.20 s |
| | 2 | 1,745 | 87 kB | 1,490 | 0.23 s |
| Walk signature | 2 | 681 | 72 kB | 1,230 | 0.15 s |

The counts and sizes are generated by [a script](../../code/signing/one-call-device-signatures/payment_counts.sh). The times were measured on a single core of an Intel Xeon 8375C ([this scheme](../../code/signing/one-call-device-signatures/payment_times.out), [the other two](../../code/signing/ladder-hypertree-signatures/payment_times.out)). Verifying outside a circuit takes 2.2 to 4.9 ms. Because each tuple in the circuit's policies holds two keys, the third and fourth checks reuse those keys, and the figures for three and four checks are therefore lower bounds. With four keys per tuple the circuit would need one extra call, and a depth-6 policy tree another three.

Going from 630 calls to 258 thus saves less than one might hope. Verifying the wallet proof takes 7% fewer calls with one check and 12% fewer with two, and the proving time falls by about 15%. [Walk signatures](walk-signatures.md) get down to about 100 calls each, by allowing only $2^{12}$ signatures per key, and yet a wallet proof with two of them takes just 6% fewer calls to verify than one with two checks of this scheme.

The hypertree in the table is its main set with shared roots, which save ten of its 640 calls. It can also trade device time for calls. Section J of [its page](ladder-hypertree-signatures.md) has a 454-call set, for which the device makes 351,000 calls per run, against 105,000 for the 640-call set. Shared roots bring that set to 453 calls, and a wallet proof with one such check takes 1,317 calls to verify. [The device proof with an on-chain tag](seed-device-proofs.md) verifies in 474 calls, and needs [128 million cycles and 63 kB of RAM](../../code/signing/seed-device-proofs/device/measure.out).

FAEST fits a small device too. [Aranha et al.](https://eprint.iacr.org/2025/1261) sign with version 1.1 of FAEST-EM-128f in 158 million cycles and 31 kB, measured for one run on a real board, where our figures are emulated. But its verifier rebuilds almost the whole seed tree. In version 3 of that set, 17 repetitions of 128 or 256 leaves carry 120 bits of challenge ([note 000006](../../../000006-faest/README.md#how-faest-signs)), which makes 2,304 leaves. Allowing about 8 calls to expand each one and commit to it, we estimate over 18,000 calls in this circuit.

### Tests

At $t=23$ and $26$, [the tests](../../code/signing/one-call-device-signatures/tests.out) flip a bit in each word of a reply in turn, and run provers that cheat in one place: a trace bit, a tie between pads, a message, a column or the grinding. The verifier rejects them all. Each of (V1), (V2), (V3) and the path check is needed, since deleting it admits a proof for a false key.

The verifier does accept a prover that changes a free slot, or a pad that is in no tie, as it should. No constraint reads the free slots, and such a pad may take any value, so a prover that holds the key has simply made another valid signature.

Two rank computations support Lemma 5. In the tests, with the challenges and the pads of rows 8 to 10 fixed, the other masks act linearly on 846 long words of the view. The map has rank 844, and the two missing words are those that (V1) determines. [The second computation](../../code/signing/one-call-device-signatures/rank.py) also fixes the zone of row 11, as the proof of Lemma 5 does. The map for steps 7 to 9 then has its full rank of 54 long words, which falls to 52 at the root of the test on $\delta$.

We also [flipped single bits at random](../../code/signing/one-call-device-signatures/device/flips.out) in the firmware's variables, leaving alone its counters, pointers, stack, latched inputs, instructions and flash. Of 15,000 faults that hit one run, or hit the two runs differently, one changed a bit that was sent. It struck the gate's own output buffer in the second run. This test does not look at what the stops reveal.

The same fault in both runs changed 1,878 of 5,000 outputs, and 40 of those faults lie outside Proposition 4. The signer sent nothing after any of 720 flips in the trace, whether the flip hit one, two or all three of the copies.

## J. Related work

Our closest debts are to two lines of work. The architecture is that of [Frigo and shelat](https://eprint.iacr.org/2024/2010), who prove hash preimages over binary fields with a sumcheck whose one-time pads are committed in a matrix as in Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). Frigo and shelat follow the pattern of Hyrax, by [Wahby, Tzialla, shelat, Thaler and Walfish](https://eprint.iacr.org/2017/1132), where the prover sends commitments in place of its messages and then proves that the verifier would accept them.

Step 1 and Lemma 3 follow the degree-enforcing commitment that [Feneuil and Rivain](https://eprint.iacr.org/2023/1573) introduced for threshold computation in the head and refined in [SmallWood](https://eprint.iacr.org/2025/1085). In CAPSS, [the same authors](https://eprint.iacr.org/2025/061) share our aim of a preimage-proof signature that is cheap to verify in a circuit, and build it from arithmetization-oriented permutations. We follow them in batching by powers, using caps, and dropping column entries that can be recomputed.

[Dao and Thaler](https://eprint.iacr.org/2024/1038) pack constraints over a small binary field into a large one, as step 1 does. Using the grinding counter to reject unsuitable challenges appears in [Baum et al.](https://eprint.iacr.org/2024/490) and in CAPSS. [Rivain](https://eprint.iacr.org/2026/1625) formalizes grinding itself, and builds it from AES. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) extract beside simulated proofs in the random-oracle model, and [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) show how to reprogram a quantum oracle adaptively.

Other signatures from preimage proofs include Picnic ([Chase et al.](https://eprint.iacr.org/2017/279)), Loquat ([Zhang et al.](https://eprint.iacr.org/2024/868)), the STARK-based scheme of [Atapoor, Delpech de Saint Guilhem and Kindi](https://eprint.iacr.org/2024/1553), and FAEST, whose version 2 [Baum et al.](https://eprint.iacr.org/2026/164) analyze against quantum queries, as [note 000006](../../../000006-faest/README.md#quantum-bounds) does version 3. [Botta, Pospieszalski, Ragnoli and Ranvier](https://eprint.iacr.org/2026/1508) sign by proving knowledge of a wallet's seed.

The multi-target attacks of [Dinur and Nadler](https://eprint.iacr.org/2018/1212) show what salts are for in such schemes. [Jendral and Dubrova](https://eprint.iacr.org/2025/378) and [Banda, Brinkmann and Krämer](https://eprint.iacr.org/2025/1745) study faults in other proof-based signatures, and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study what happens when a non-interactive prover's randomness is reset.
