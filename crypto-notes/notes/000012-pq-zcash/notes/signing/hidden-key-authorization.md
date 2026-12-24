# Signing under a hidden key, with one linear equation left for the host

A shielded payment must be authorized by the owner of the notes that it spends, without showing whose key that is. Sapling, Orchard and Tachyon [do this with curves](../../04-signing.md). A small *device*, which holds the seed, signs under a freshly rerandomized key. The *host*, the untrusted computer that drives the device, proves that this key belongs to the notes.

Without curves, the obvious way to hide a key is to verify an ordinary signature inside the host's proof. But a circuit cannot call a random oracle, so a random-oracle proof for the signature becomes a heuristic there. Can validators do the hashing themselves, outside any circuit, for a key that they never see?

They can. Here the device proves that it knows an AES key, as in the FAEST signature of [Baum et al.](https://eprint.iacr.org/2023/996) Validators check all of that proof but its last equation, and the host's proof finishes the job with one linear constraint. The public key is static and never shown, and the device stores nothing but its seed. The price is 12 kB on chain for each payment.

## The idea

The only nonlinear step of AES is the inversion of a byte in the S-box, so a proof about AES comes down to many equations $st=1$. Take just one, and recall that in these fields adding and subtracting are both XOR. The device commits to $s$ and $t$ in such a way that a random challenge $D$, from a large field, later opens only

```math
S=\mathsf{v}_s+Ds,\qquad T=\mathsf{v}_t+Dt,
```

where $`\mathsf{v}_s`$ and $`\mathsf{v}_t`$ are random pads that the commitment fixes. The verifier can then compute

```math
ST+D^2=\mathsf{v}_s\mathsf{v}_t+D\,(s\mathsf{v}_t+t\mathsf{v}_s)+D^2\,(st+1).
```

This is a polynomial in $D$ whose top coefficient vanishes exactly when $st=1$. So the device sends the other two coefficients, $\pi_0$ and $\pi_1$, before $D$ is drawn, and the verifier tests whether $ST+D^2=\pi_0+\pi_1D$. If $st\ne 1$, at most two values of $D$ pass. This is the QuickSilver check of [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076).

Now ask where the public key $\kappa$ comes in. With AES-256 it is the encryption of two fixed blocks, so it meets only the S-boxes of the last round. Suitably encoded, each of its bytes $\kappa_b$ is simply added to one $t$. The device need not commit to that byte, since a verifier who knows it can add $D\kappa_b$ to $T$. If $T_0$ is the rest of $T$, the test reads

```math
(DS)\,\kappa_b+(ST_0+D^2+\pi_0+\pi_1D)=0.
```

We leave the key out of the hashes that make the challenges, so a validator can compute both brackets without it. But then the validator could also solve for $\kappa_b$. So the host hands the device a random *mask* $\gamma$, and the device sends $\pi_0+\gamma$ in place of $\pi_0$. With all the S-boxes batched into one test, and all 32 bytes of the key, the validator is left with the public coefficients $`\mathsf{c}_b`$ and $\mathsf{r}$ of one equation that it cannot test:

```math
\gamma+\sum_b\mathsf{c}_b\kappa_b+\mathsf{r}=0.
```

We call this equation the *residue*, and the device's proof the *core*. The host's own proof already commits to $\kappa$, to show that this key owns the notes. It commits to $\gamma$ too, and takes the residue as one more constraint. This step is that of [Frigo and shelat](https://eprint.iacr.org/2024/2010), whose Protocol 2.5 pads the messages of one proof and finishes its check inside a second. Here the two proofs have different provers, and one must be protected from the other.

Two rules make that work. The signed message must fix the host's $\kappa$ and $\gamma$, since a host that could choose the mask afterwards would just solve for it. And the host keeps each mask secret and uses it only once. A residue whose mask is known is an equation in the key alone, and so is the sum of two residues with one mask.

## What it gives and what it costs

Our four theorems are in the random-oracle model and cover classical attackers. They assume honest firmware, and unforgeability rests on the first rule and on the one-wayness of AES.

- **The host cannot forge** (Theorem 1), although it knows $\kappa$ and chooses the masks. This holds even if devices are cloned, requests are replayed or the random source is malicious. The bound's terms in oracle queries give 126.7 bits, meaning that they reach 1/2 at $2^{126.7}$ queries.
- **A core does not show its key** (Theorem 2). Under a fresh secret mask and a fresh message, it cannot be told from a core made with no key at all, even by someone who holds the AES key.
- **Notes move only as the user approved on the device** (Theorem 3). We prove this for [the gray-box pool](../systems/gray-box-pool-supply.md), under that pool's assumptions. It is a shielded pool of ours that proves payments in batches, in a session with an untrusted aggregator, and it too calls its hash only outside the circuit. The theorem covers payments whose inputs share one key. We prove it for the pool's *clear form*, which posts its proofs uncompressed, and Corollary 1 carries it over to the compressed form. In both, the terms in oracle queries give about 123 bits.
- **The pool stays private** for honest hosts (Theorem 4). Its supply integrity, that no value is created, does not depend on the core being unforgeable (Proposition 3 and Corollary 1).

One core authorizes a payment with two inputs and two outputs. These are its costs in [our prototype](../../code/signing/hidden-key-authorization), with the device's cycles modeled on an emulated Cortex-M4. The device computes each core twice, as a guard against faults. The cheaper AES-128 variant has the same terms in oracle queries, but only a 128-bit key against a host that knows $\kappa$, which is below the 256-bit keys that we aim for.

| | AES-256 key | AES-128 key |
| --- | --: | --: |
| Bytes on chain | 11,962 | 7,867 |
| Validator's hash calls (compressions) | about 40,000 | about 25,000 |
| Validator's time, in scalar code | 4.3 ms | 2.4 ms |
| Device's cycles, for two runs | 139 million | 78 million |
| Device's RAM, with the core that it sends | 38 kB | 21 kB |
| Device's code | 20 kB | 23 kB |

In Tachyon, two inputs and two outputs are four actions, whose keys and signatures take [384 bytes](../../code/shared/tachyon-sizes/tachyon_sizes.out): a 32-byte key and a 64-byte signature for each. Cores do not merge, and two tempting ways to shrink them fail (Section H). The residue itself saves few bytes: linking the two proofs by a one-time MAC on the key would take only 720 more (Section J).

We also give up two of Tachyon's goals, [a device that never proves](../../goals.md#r5) and [signing and proving in either order](../../goals.md#r6). The message must fix the host's commitment, so the device signs in the middle of the session while the batch waits. It needs the second run because a single fault in our signer can reveal the key (Section I), as [Jendral and Dubrova](https://eprint.iacr.org/2025/378) show for FAEST. Section K has the other limits. Among them, subverted firmware can leak its seed in one core, and a host that has lost its files may ask the user for a second approval, and so settle one debt with two valid payments.

## A. Model

Logarithms are base 2, $`[n]=\{1,\ldots,n\}`$, and addition of strings and field elements is XOR. The AES field is $B=\mathrm{GF}(2^8)$, and its elements are *bytes*. Tests are made in a larger field $L$, the extension of $B$ of degree $e$ with basis $1,z,\ldots,z^{e-1}$. The map $\mathrm{pk}(b_0,b_1,\ldots)=\sum_pb_pz^p$ packs up to $e$ bytes into an element of $L$, and is $B$-linear and injective.

A device's seed and all digests have $\nu$ bits. To make a core, the device grows a binary tree of random strings, whose nodes, the root included, have $\lambda$ bits. Our running example has $\lvert L\rvert=2^{128}$ and $\lambda=\nu=256$. With AES-256 it meets [our profile P1](../../conventions.md#security-bounds), which asks for an error of $2^{-128}$ per round with 256-bit digests and keys. Profile P2 asks for $2^{-256}$ with 384-bit digests.

Each leaf of the tree is hashed to a digest, which commits to it, and to a *stream* of bytes. Two rounds of Fiat–Shamir challenges follow. In each, the device tries one counter after another until some *grinding bits* of the answer are zero, which makes every attempt at forgery that much dearer. Each of these jobs has its own oracle.

| Oracle | What it returns |
| --- | --- |
| $`H_{iv}(msg,iv_0)`$ | A digest $iv$ of the message and a salt, which enters all the other five |
| $H_n(iv,pos,x)$ | The two children of the node $x$ at position $pos$ |
| $H_l(iv,j,\alpha,x)$ | The digest $com$ and the stream $g$ of the leaf $x$ with index $(j,\alpha)$ |
| $H_h(iv,\ldots)$ | One digest $h$ of all the leaves' digests |
| $X_1(iv,h,\ldots)$ | A digest $ch$, $z_1$ grinding bits and the first challenges |
| $X_2(iv,ch,\ldots)$ | $z_2$ grinding bits and the last challenge $\Delta$ |

These six are also tagged with the name $par$ of a parameter set, which we do not write, so each set has oracles of its own. Four more are used only inside the device. The *seed oracles* $H_k$, $H_c$ and $H_a$ take a seed and an account name as their first inputs, and return keys, signing randomness and auxiliary strings respectively. $H_f$ returns a digest with which the device compares its two runs, and which never leaves it.

All are independent random oracles, obtained from one by domain separation. Inputs have unique encodings, and verifiers reject other lengths. A query of any length counts once. $Q$ counts the queries of the adversary and of the verifier run on its output, but not those of honest signers.

## B. The key relation

We first write AES as a list of inversions, in a form where each byte of the public key is added to one factor of one product. That is what will keep the last check affine in the key.

An *inversion relation* has witnesses $w\in B^{n_w}$, keys $\kappa\in B^{32}$ and $n_c$ constraints $s_it_i=1$, where

```math
s_i(w,\kappa)=\sigma_i(w)+\sigma_i^0+\kappa_i^s,\qquad t_i(w,\kappa)=\varphi_i(w)+\varphi_i^0+\kappa_i^t.
```

Here $\sigma_i,\varphi_i:B^{n_w}\to B$ are $`\mathbb{F}_2`$-linear and $\sigma_i^0,\varphi_i^0$ are constant bytes. An injective map $b\mapsto i(b)$ gives each key byte a constraint of its own, and $\kappa_b$ is placed in exactly one of $`\kappa_{i(b)}^s`$ and $`\kappa_{i(b)}^t`$. All other $\kappa_i^s,\kappa_i^t$ are zero. A witness is *valid* for $\kappa$ if all the constraints hold.

To put AES in this form, write its S-box as $\mathcal{L}(x^{-1})+\mathtt{63}$, where $\mathcal{L}$ is $`\mathbb{F}_2`$-linear. There is one constraint for each distinct S-box, with input $s_i$ and inverse $t_i$. The witness holds the AES key $sk$, and the $t_i$ of the key schedule and of all rounds but the last. Everything else is affine in these:

- The round keys are affine in $sk$ and the schedule's $t_i$, and the schedule's $s_i$ are bytes of round keys.
- The $s_i$ of round 1 are the plaintext plus the first round key. Those of round $r+1$ come from applying ShiftRows and MixColumns to the bytes $\mathcal{L}(t)+\mathtt{63}$ of round $r$, and adding a round key.
- The $t_i$ of the last round are read backwards from the ciphertext $y$. Let $\mathcal{T}$ apply inverse ShiftRows and then $\mathcal{L}^{-1}$ to each byte. Then these $t_i$ are $\mathcal{T}(y)+\mathcal{T}(\text{last round key}+\mathtt{63}\ldots\mathtt{63})$.

So we let the public key hold $\mathcal{T}y$ in place of $y$. We use two such relations.

**The AES-128 relation** is the one-way function of [FAEST-128](https://eprint.iacr.org/2023/996). A secret is a pair $(sk,x)$, and the public key is $\kappa=(x,\mathcal{T}y)$ with $`y=\mathrm{AES}_{sk}(x)`$. Its first half enters the $s_i$ of round 1, and its second half the $t_i$ of the last round. Here $n_w=n_c=200$.

**The AES-256 relation** has the secret $sk$ and encrypts the constant blocks 0 and 1, so $\kappa=(\mathcal{T}y_0,\mathcal{T}y_1)$. The schedule has 52 S-boxes and each block has 224. But the blocks differ only in their last byte, so 15 S-boxes of round 1 and then 12 of round 2 have the same $s_i$ in both, as functions of $w$. Keeping each of these once gives $n_w=n_c=52+2\cdot 224-27=473$.

Zero has no inverse, so we call a secret *good* if no S-box input is zero, and use only good ones. Their density $p_0$ is about 0.46 for the first relation and 0.156 for the second. A *key type* is a set of good secrets together with its map to $\kappa$.

Our hardness assumption is one-wayness over many keys. An adversary gets $U$ public keys, made from independent uniform good secrets, and must find any AES key that maps the plaintexts to the ciphertexts of one of them. Let $`\varepsilon_{ow}`$ be the best probability of success, for adversaries that run for about as long as the game in question, the devices' runs included. For the AES-128 relation we assume that it is small. For the AES-256 relation that follows from the security of AES-256 as a pseudorandom permutation, with a loss of about $13U$. The factor $U$ is real: all keys encrypt the same two blocks, so one trial key is tested against all $U$ public keys at once.

**Lemma 1 (relation).** (a) A good secret gives a valid witness for its $\kappa$, and the $sk$ of a witness that is valid for $\kappa$ maps the plaintexts to the ciphertexts of $\kappa$. (b) A witness is valid for at most one $\kappa$. (c) For the AES-256 relation, $`\varepsilon_{ow}\le U(2.01\,\varepsilon_1+2^{-254})/p_0`$, where $\varepsilon_1$ is the advantage in telling AES-256 under one key from a random permutation with four queries. (d) Two of the $U$ keys are equal with probability at most $`2\varepsilon_{ow}`$.

*Proof.* (a) The first claim is evaluation. Conversely, $s_it_i=1$ says that $s_i\ne 0$ and $t_i=s_i^{-1}$. By induction along the schedule and the rounds, the $s_i$ are the S-box inputs of AES, and the last round gives $y$.

(b) If $\kappa_b$ changes by $\delta$, the product at $i(b)$ changes by $\delta$ times a nonzero byte.

(c) Guess the target, at a factor $U$, and make the other keys. An inverter with success $\varepsilon$ on a good key has success $\varepsilon'\ge p_0\varepsilon$ on a uniform key. Let it find a preimage of the pair $y$ of ciphertexts with probability $p(y)$, and put $\bar{p}=2^{-256}\sum_yp(y)$. A random permutation gives each pair probability at most $2^{-256}(1+2^{-127})$, so $\varepsilon'\le(1+2^{-127})\bar{p}+\varepsilon_1$. Given $y$, a uniform $sk$ is uniform among the preimages, so the inverter returns $sk$ itself with overall probability $\bar{p}$. Testing its output on two more blocks is a second distinguisher, which gives $\bar{p}\le\varepsilon_1+2^{-255}$.

(d) An inverter replaces each target, with probability $1/2$, by a key of its own making. An equal pair in the new list has one key of each kind with probability $1/2$, and the inverter's own secret then inverts a target. ∎

## C. Construction

### Commitments from a tree

The idea needed a commitment to a vector $W$ that opens only to a pad plus the challenge times $W$. Two leaves, with streams $g_0$ and $g_1$, give one for a challenge of one bit. The device takes $V=g_1$ as its pad and publishes the *correction* $C=W+g_0+g_1$. The challenge $\delta$ names the leaf that stays hidden, and the other is opened. If $\delta=0$, the verifier learns $g_1=V$. If $\delta=1$, it learns $g_0$ and computes $g_0+C=V+W$. Either way it holds $V+\delta W$, and the unopened stream hides $W$.

With $N=2^k$ leaves, of which all but one are opened, a single correction serves $k$ bits of challenge. This is the technique of [Roy](https://eprint.iacr.org/2022/192)'s SoftSpokenOT, as FAEST uses it. We call such a group of leaves a *lane* (FAEST's *repetition*), and run $\tau$ lanes side by side, with $\tau k\le 8e$. The running example has 15 lanes of 256 leaves.

Let $`g_{j\alpha}`$ be the stream of leaf $`\alpha\in\{0,1\}^k`$ in lane $j\in[\tau]$, and let $C_j$ be the lane's correction. The lane commits to a vector $W_j$, with one pad $`V_{j,i}`$ for each bit position $`0\le i<k`$:

```math
u_j=\sum_{\alpha}g_{j\alpha},\qquad W_j=u_j+C_j,\qquad V_{j,i}=\sum_{\alpha}\alpha_ig_{j\alpha}.
```

A verifier who sees every leaf but $\delta$ can compute

```math
\Omega_{j,i}(\delta)=\sum_{\alpha\ne\delta}(\alpha_i+\delta_i)g_{j\alpha}+\delta_iC_j=V_{j,i}+\delta_iW_j,
```

where the second equality holds because the missing leaf would have had the coefficient zero.

Next we assemble the $\tau k$ bits of challenge into one element of $L$. Fix elements $`\epsilon_{j,i}\in L`$ that are independent over $`\mathbb{F}_2`$. Put $`D_j(\alpha)=\sum_i\alpha_i\epsilon_{j,i}`$, and for a challenge $`\Delta=(\Delta_1,\ldots,\Delta_{\tau})`$ put $D(\Delta)=\sum_jD_j(\Delta_j)$. Both maps are injective. Pads are assembled in the same way: for a family $`V=(V_{j,i})`$ of vectors and an $`\mathbb{F}_2`$-linear map $\phi$ from vectors into $L$, put $`[\phi]_j(V)=\sum_i\epsilon_{j,i}\phi(V_{j,i})`$ and $`[\phi]=\sum_j[\phi]_j`$. Then

```math
[\phi]_j(\Omega(\delta))=[\phi]_j(V)+D_j(\delta)\,\phi(W_j).\qquad(1)
```

If all lanes hold the same $W$, the sum of (1) over the lanes is what we wanted. For any linear $\phi$, the verifier gets the pad $`[\phi](V)`$ plus $D(\Delta)$ times $\phi(W)$.

All the leaves hang from one binary tree, so that a few nodes open many of them. The *co-path* of $\Delta$ is the least set of nodes that covers all leaves except the $(j,\Delta_j)$. Let $\mathcal{A}$ be the set of $\Delta$ whose co-path has at most $T$ nodes. By default each lane is a subtree and $T=\tau k$, so that $\lvert\mathcal{A}\rvert=N^{\tau}$.

### The two tests

The committed vector is $W=(w,m,\mu)\in B^{n_w+2e}$, and streams have the same length. Beside the witness $w$ it holds two random elements $m,\mu$ of $L$, read by $\mathrm{pk}$, each of which hides the answer to one test. Used as a linear map, as in $`[m](V)`$, the letter $m$ stands for reading a vector's $m$ part, and $\sigma_i$ and $\varphi_i$ act on its $w$ part. The first challenges, from $X_1$, are the weights of the two tests.

The first test checks that all lanes hold the same vector, by comparing a random linear hash. There are weights $\eta_1,\eta_2,\ldots\in L$, one for each block of $e$ bytes of $(w,m)$, and

```math
\Upsilon(W)=\mu+\sum_r\eta_r\,\mathrm{pk}(\text{block }r).
```

The second is QuickSilver's, on a weighted sum of the constraints. There are weights $\xi_0,\xi_1,\ldots\in L$, one for each group of $e$ constraints, and the constraint $i$ at place $p$ of group $r$ gets $`\xi'_i=\xi_rz^p`$. One weight is enough for a group because its errors are bytes, which cannot cancel across different powers of $z$.

An answer of $X_1$ is *admissible* if its grinding bits are zero, and an answer of $X_2$ if also $\Delta\in\mathcal{A}$. Counters stay below $`n_{max}`$, so the search for such answers fails with probability at most

```math
\varepsilon_{cap}=(1-2^{-z_1})^{n_{max}}+(1-2^{-z_2}\lvert\mathcal{A}\rvert N^{-\tau})^{n_{max}}.
```

The running example has $z_1=7$, $z_2=9$ and $`n_{max}=2^{16}`$, which makes $`\varepsilon_{cap}<2^{-184}`$.

A *parameter set* fixes every choice so far: the relation with its order of witness and constraints, $L$ and its basis, the $`\epsilon_{j,i}`$, the tree, $`T,z_1,z_2,n_{max},\lambda,\nu`$ and the hash mode. So it fixes the algorithms Sign and Check below as functions. The list of sets is finite and public, and different sets have different names $par$. One key type may have several sets.

### Signing

**Key**$`(seed,acc)`$. The account name $acc$ holds the ledger, the key type and a number, but no parameter set. The secret is $H_k(seed,acc,n)$ for the least $n$ that makes it good. The host gets $\kappa$, which is never shown and never hashed in public.

**Sign**$`(seed,acc,par,msg,\gamma,\rho)`$. The host supplies the mask $\gamma\in L$. The device supplies $\rho=(fw,rnd)$, the digest of its firmware and fresh randomness.

1. *Grow the tree.* Put $(root,iv_0)=H_c(seed,acc,par,msg,\gamma,\rho)$, with $iv_0$ of $\nu$ bits, and $`iv=H_{iv}(msg,iv_0)`$. Expand the root by $H_n$ to the leaves $`x_{j\alpha}`$. Put $`(com_{j\alpha},g_{j\alpha})=H_l(iv,j,\alpha,x_{j\alpha})`$ and $`h=H_h(iv,(com_{j\alpha}))`$.
2. *Commit to the witness.* Let $(m,\mu)$ be the last $2e$ bytes of $u_1$, and put $W=(w,m,\mu)$ and $C_j=W+u_j$. Take the least $n_1$ that gives an admissible $(ch,\eta,\xi)=X_1(iv,h,C,n_1)$.
3. *Answer the tests.* For the first, put $\tilde{u}=\Upsilon(W)$ and $`\tilde{v}_j=[\Upsilon]_j(V)`$. For the second, put $`\pi_1=m+\sum_i\xi'_i(s_i[\varphi_i](V)+t_i[\sigma_i](V))`$ and $`\pi_0=[m](V)+\sum_i\xi'_i[\sigma_i](V)[\varphi_i](V)`$. Mask the last as $A=\pi_0+\gamma$.
4. *Open.* Take the least $n_2$ that gives an admissible $\Delta=X_2(iv,ch,\tilde{u},\tilde{v},\pi_1,A,n_2)$. The core consists of $(iv_0,C,\tilde{u},\pi_1,A,\Delta,n_1,n_2)$, the co-path and the digests $`com_{j\Delta_j}`$ of the hidden leaves. The last $2e$ bytes of $C_1$ are zero and are not sent. If a counter overflows, the output is empty.
5. *Gate.* Key and steps 1 to 4 run twice on the same input, each time from the stored seed. The second output is released if both have the same digest under $H_f$. Without faults this changes no output, so only Section I uses it.

### Checking

**Check**$`(par,msg,core)`$ is run by the validator, and takes no key. It recomputes $iv$, the opened leaves, $h$ and $(ch,\eta,\xi)$, which must be admissible. It puts $\Omega=\Omega(\Delta)$ and $D=D(\Delta)$, and recovers $`\tilde{v}_j=[\Upsilon]_j(\Omega)+D_j(\Delta_j)\tilde{u}`$. It rejects unless $X_2$ then gives an admissible answer equal to $\Delta$. That completes the first test, and all the hashing.

For the second test, a verifier who knew the key would form $`S_i(\kappa)=[\sigma_i](\Omega)+D(\sigma_i^0+\kappa_i^s)`$ and $`T_i(\kappa)=[\varphi_i](\Omega)+D(\varphi_i^0+\kappa_i^t)`$, and compare $\pi_0+\pi_1D$ with

```math
Z(\kappa)=[m](\Omega)+\sum_i\xi'_i\,(S_i(\kappa)T_i(\kappa)+D^2).
```

No product has two key terms, so $`Z(\kappa)=Z(0)+\sum_b\mathsf{c}_b\kappa_b`$. At $i=i(b)$, the coefficient $`\mathsf{c}_b`$ is $`D\xi'_iT_i(0)`$ if $\kappa_b$ is part of $s_i$, and $`D\xi'_iS_i(0)`$ if it is part of $t_i$. Check outputs $\mathsf{c}\in L^{32}$ and $\mathsf{r}=A+Z(0)+\pi_1D$.

A pair $(\kappa,\gamma)$ *passes* if it satisfies the residue,

```math
\gamma+\sum_b\mathsf{c}_b\kappa_b+\mathsf{r}=0,\qquad\text{that is,}\qquad\gamma+A+\pi_1D+Z(\kappa)=0.
```

The host proves this for its committed pair. Any $B$-linear bijection of $L$ preserves the equation, so the host may use its own basis.

One identity underlies all our proofs, and it is the batched form of the one that we began with. Suppose that $`[\phi](\Omega)=\mathsf{v}_{\phi}+D\phi(W)`$ for $\phi=m,\sigma_i,\varphi_i$ and some pads $`\mathsf{v}_{\phi}`$. Then $`S_i=\mathsf{v}_{\sigma_i}+Ds_i`$ and $`T_i=\mathsf{v}_{\varphi_i}+Dt_i`$, and hence

```math
Z(\kappa)=\mathsf{v}_m+\sum_i\xi'_i\mathsf{v}_{\sigma_i}\mathsf{v}_{\varphi_i}+D\Big(m+\sum_i\xi'_i(s_i\mathsf{v}_{\varphi_i}+t_i\mathsf{v}_{\sigma_i})\Big)+D^2\sum_i\xi'_i(s_it_i+1).\qquad(2)
```

Since Check never completes the second test, anyone can make a core that it accepts. **Dummy**$`(msg)`$ does so with no key. It draws $root$, $iv_0$, $\pi_1$ and $A$ uniformly, puts $w=0$, and otherwise runs steps 1 to 4. Dummy serves the proof of unlinkability, and is not used on the ledger. It also shows that Check alone filters no spam.

**Proposition 1 (completeness).** Except with probability $`\varepsilon_{cap}`$, Check accepts the cores of Sign and Dummy, and $(\kappa,\gamma)$ passes on the core of Sign.

*Proof.* All $W_j$ equal $W$, so by (1) Check recovers the signer's $`\tilde{v}_j`$. For Sign, (2) with $`\mathsf{v}_{\phi}=[\phi](V)`$ gives $Z(\kappa)=\pi_0+\pi_1D$. ∎

## D. Two lemmas

The theorems about the core rest on two facts. A prover without a valid witness needs luck in one of the two rounds, and an honest core can be sampled without the witness. Fix one parameter set.

### Reading commitments from the queries

In the random-oracle model we can open an adversary's commitments for it, by looking up their preimages among its queries. An input of $X_2$ names a digest $ch$. The query that gave $ch$ names $iv$ and $h$, and the query that gave $h$ names the leaves' digests. Following these links leads back to the message and the streams. We need to know that what we find this way was fixed before the challenge was drawn.

A *table* is a set of oracle inputs with their answers, called *entries*. Digests are compared only within *classes*. There is one class for $`H_{iv}`$, one for each $(iv,j,\alpha)$ of $H_l$, one for each $iv$ of $H_h$, and one for each $iv$ of $X_1$, where only admissible answers count. The *link fields* are the $`com_{j\alpha}`$ in an input of $H_h$, the $iv$ and $h$ in an input of $X_1$, and the $ch$ in an input of $X_2$. Each points into the class of its kind with the same $iv$ and position.

An entry *offers* to a class its digest, or the content of its link field of that class, which is at most one value per class. A new entry *clashes* if its digest was offered to its class before, so a clash is either a collision or a preimage found late. In a table built without clashes, a link field has at most one preimage, and it gets none after its own entry was made. So the *closure* of an entry, the set of entries reached from it by links, is fixed when the entry is made.

### A cheater needs luck

In the closure of an entry of $X_1$, lane $j$ is *full* if all $N$ digests $`com_{j\alpha}`$ under $h$ have preimages. Then $W_j$ and the $`V_{j,i}`$ are defined, and the lane is valid for a key if the witness in $W_j$ is. Write $`\Theta(W,\kappa)=\sum_i\xi'_i(s_it_i+1)`$ for the top coefficient of (2). Let $\mathcal{K}$ be a list of at most $\ell$ pairs $`(\kappa^{*},\gamma^{*})\in B^{32}\times L`$, those that the cheater hopes to make pass.

Luck in the first round means that the weights hide an error. An entry of $X_1$ is *bad* for $\mathcal{K}$ if it is admissible and one of these holds:

- Two full lanes have $`W_j\ne W_{j'}`$ but $`\Upsilon(W_j)=\Upsilon(W_{j'})`$.
- A full lane is invalid for some $`\kappa^{*}`$ in the list, but $`\Theta(W_j,\kappa^{*})=0`$.

Luck in the second round means drawing a challenge that the cheater can answer. Take an input of $X_2$ whose closure holds entries of $X_1$ and $H_h$. A challenge $\Delta$ *fits* $`(\kappa^{*},\gamma^{*})`$ if all $`com_{j\alpha}`$ with $\alpha\ne\Delta_j$ have preimages, $`[\Upsilon]_j(\Omega(\Delta))+D_j(\Delta_j)\tilde{u}=\tilde{v}_j`$ for all $j$, and the pair passes. An entry of $X_2$ is *bad* for $\mathcal{K}$ if it is admissible, its entry of $X_1$ is not bad, and its $\Delta$ fits a pair of the list for which no full lane is valid.

One might fear that a cheater gains by playing the lanes against each other, with different vectors in some and a missing leaf in others. But a lane that deviates can answer only one value of its own challenge, and the lanes that remain must still satisfy one quadratic equation.

**Lemma 2 (two rounds).** Fix a table without clashes, a new input and a list $\mathcal{K}$. A uniform answer makes a bad entry with probability at most

```math
\delta_1=2^{-z_1}\Big(\binom{\tau}{2}+\ell\tau\Big)\Big/\lvert L\rvert\quad\text{at }X_1,\qquad\delta_2=2\ell\,2^{-z_2}N^{-\tau}\quad\text{at }X_2.
```

At $X_2$, if the entry of $X_1$ is not bad, at most two values of $\Delta$ fit each pair of the list for which no full lane is valid.

*Proof.* At $X_1$, the grinding bits, $\eta$ and $\xi$ are independent. Take two full lanes with $`W_j+W_{j'}\ne 0`$. If this difference vanishes on $(w,m)$, its image under $\Upsilon$ is its $\mu$ part, which is nonzero. Otherwise its image is a nonconstant affine function of $\eta$, and is zero with probability $1/\lvert L\rvert$. For an invalid lane,

```math
\Theta=\sum_r\xi_r\,\mathrm{pk}((s_it_i+1)_{i\text{ in group }r}).
```

The errors $s_it_i+1$ are bytes, because $W_j$ and $`\kappa^{*}`$ consist of bytes. So some $\xi_r$ has a nonzero coefficient, and $\Theta=0$ has probability $1/\lvert L\rvert$.

At $X_2$, the input fixes $\tilde{u},\tilde{v},\pi_1$ and $A$. Let $J$ be the set of full lanes with $\Upsilon(W_j)=\tilde{u}$. A lane outside $J$ allows at most one $\Delta_j$. If it is not full, the hidden leaf must be the one without a preimage. If it is full, (1) gives

```math
D_j(\Delta_j)\,(\Upsilon(W_j)+\tilde{u})=\tilde{v}_j+[\Upsilon]_j(V),
```

where the second factor is nonzero and $D_j$ is injective. So if $J$ is empty, at most one $\Delta$ fits.

Otherwise, as the entry of $X_1$ is not bad, the lanes of $J$ share one $W$, with $`\Theta(W,\kappa^{*})\ne 0`$. The other lanes have forced challenges $\delta_j$, so we can pretend that they hold $W$ too, and move the difference into the pad:

```math
\mathsf{v}_{\phi}=\sum_{j\in J}[\phi]_j(V)+\sum_{j\notin J}\big([\phi]_j(\Omega(\delta_j))+D_j(\delta_j)\,\phi(W)\big).
```

This does not depend on $\Delta$, and $`[\phi](\Omega(\Delta))=\mathsf{v}_{\phi}+D\phi(W)`$ for every $\Delta$ that fits. By (2), $D(\Delta)$ is then a root of a fixed polynomial of degree exactly 2. The condition $\Delta\in\mathcal{A}$ only removes values. ∎

In the running example with $\ell=1$, we get $\delta_1\approx 2^{-128.1}$ and $\delta_2=2^{-128}$.

### What a core reveals

A core must hide the witness even from the host, who knows the mask. One-time pads do most of the work: the hidden streams cover the corrections, $\mu$ covers $\tilde{u}$, and $m$ covers $\pi_1$. That leaves $A$, which the residue determines from the rest of the core, the public key and the mask.

To make this exact, consider an *ideal run* of Sign or Dummy, in which $root$, $iv_0$ and all oracle answers are independent and uniform. The queries to $H_n$ at ancestors of the leaves $(j,\Delta_j)$, and to $H_l$ at these leaves, are *hidden*. All other queries, with their answers, are *published*.

The simulator $\mathrm{Sim}(msg)$ draws the following uniformly: $iv_0$, $iv$ and $h$; the answers of $X_1$ and $X_2$, up to the first admissible ones, with an empty output if a counter overflows; the co-path, with all oracle answers below it; the $`com_{j\Delta_j}`$; and $\tilde{u}$, $\pi_1$ and the bytes of $C$ that are sent. It computes $\Omega,\tilde{v},\mathsf{c}$ and $Z(0)$ as Check does. Only $A$ is left open.

**Lemma 3 (view).** The core and the published entries of an ideal run of Sign have the distribution of $\mathrm{Sim}(msg)$ with $A=\gamma+\pi_1D+Z(\kappa)$. Those of Dummy have this distribution with an independent uniform $A$. The node in each hidden input is uniform and independent of the core and the published entries.

*Proof.* Answers do not depend on inputs, so draw those of $X_1$ and $X_2$ first. A hidden node is the root or one half of a hidden answer, and it enters only its own hidden input.

Now fix everything except the hidden streams $`g_{j\Delta_j}`$. They make $`u_1,\ldots,u_{\tau}`$ independent and uniform, and for fixed $w$ the map from $(u_j)$ to $(C,m,\mu)$ is a bijection. $\Omega$ is a function of $C$ and fixed data. By (1), $`[\sigma_i](V)=[\sigma_i](\Omega)+D\sigma_i(w)`$, and likewise for $\varphi_i$, so these pads do not depend on $(m,\mu)$. Hence, given $C$, $\pi_1$ is $m$ plus a fixed value and $\tilde{u}$ is $\mu$ plus a function of $m$, and $(m,\mu)\mapsto(\pi_1,\tilde{u})$ is a bijection. Proposition 1 gives $\tilde{v}$ and $A$. For Dummy, $\mu$ makes $\tilde{u}$ uniform, and $\pi_1$ and $A$ are drawn uniformly. ∎

## E. Unforgeability against the host

The host is a strong adversary. It knows the public key, chooses the masks and messages, and can put the same request to two copies of a device. We show that, once bound to its mask, it still cannot make a core pass for the device's key on a message that the device was never asked to sign.

We need just one thing from the host's proof system: by the time a message exists, the host is bound to a short list of pairs $`(\kappa^{*},\gamma^{*})`$ that its proof could carry with that message. We model this by a *binder* of width $\ell$. It is any function, efficient or not, that maps a parameter set, a message and a view of the adversary to a list of at most $\ell$ pairs in $B^{32}\times L$. For the pool's clear form, Section G builds one of width 1.

**Forgery game.** Fix a key type, the list $\mathcal{P}$ of its parameter sets that devices ever run, and the list $`\mathcal{P}_v\subset\mathcal{P}`$ of those that count for a win. The classical adversary makes $Q$ oracle queries, and these calls:

- **Account** names a new or existing device and an account name $acc$, and returns $\kappa$. Each device has a uniform seed, and there are at most $U$ accounts.
- **Sign** takes an account and any $(par,msg,\gamma,\rho)$ with $par\in\mathcal{P}$, and returns the core. There are at most $q$ such calls.
- **Aux** returns $H_a(seed,acc,\cdot)$ at any input.
- **Other** returns any seed oracle of a device, at any input whose $acc$ is not an account of this device, and Account refuses that $acc$ on this device from then on. So the seed's other ledgers, key types and accounts are fully revealed, though corruption is static.

For each set, the list $\mathcal{K}(msg)$ is the binder's value on the view just before the first query to $`H_{iv}`$, or call to Sign, in this set that holds $msg$. The adversary outputs a list of triples $(par,msg,core)$. It wins if, for one of them, $`par\in\mathcal{P}_v`$, Check accepts, a pair $`(\kappa^{*},\gamma^{*})\in\mathcal{K}(msg)`$ passes, $`\kappa^{*}`$ is the key of an account, and no account with this key was asked to sign $(par,msg)$.

The device is a function of its input, and the adversary chooses all of $\rho$. So the game covers clones, replays, restores, different firmware builds that follow their sets, and a stuck or malicious random source. Theorem 1 does not need $fw$. It is in the signing randomness so that two builds that name one set, but behave differently, grow independent trees.

**Theorem 1 (unforgeability).** Take $\delta_1,\delta_2,\lvert L\rvert,\lvert\mathcal{A}\rvert$ and the digest length $\nu'$ at their worst over $`\mathcal{P}_v`$, and $`\lambda,\varepsilon_{cap},\nu`$ at their worst over $\mathcal{P}$ and the seeds. For every binder of width $\ell$, the adversary wins with probability at most

```math
\varepsilon_{ow}+Q\max(\delta_1,\delta_2,2^{-\lambda})+q\Big(\frac{\ell}{\lvert L\rvert}+\frac{2\ell}{\lvert\mathcal{A}\rvert}+\varepsilon_{cap}\Big)+\frac{Q^2}{2^{\nu'+1}}+\frac{(3q+U)Q+2q^2+U^2/2}{2^{\nu}}.
```

The reduction is straight-line and does not run the binder.

*Proof.* We replace the devices by the simulator, exclude the ways of being lucky, and then read an AES key from the forger's queries.

*Game 1.* Each device answers its seed oracles from a private table. This is the real game unless a query holds a seed or two seeds are equal, which costs $(UQ+U^2/2)2^{-\nu}$. Now the secrets are independent uniform good secrets, and Aux and Other are independent of them. A repeated call to Sign repeats its answer, and a new call has a fresh $(root,iv_0)$. A call that differs only in $par$ or $fw$ is new.

*Game 2.* Each new call is an ideal run in its set, and its published entries are added to the public table in order. This is Game 1 unless one of three events occurs.

- *Overflow* of a counter costs $`q\varepsilon_{cap}`$.
- *Stale:* the call's $(msg,iv_0)$ is already in the table, or its $iv$ occurs there as an input field or as an answer of $`H_{iv}`$. Each query and each earlier call adds one value of each kind, which gives $2q(Q+q)2^{-\nu}$.
- *Hit:* a later query equals a hidden input. A query to $H_n$ or $H_l$ names one set, $iv$ and position, and hence one target. By Lemma 3 it hits with probability $2^{-\lambda}$.

In Game 2 we exclude three more events, but only for the oracles and calls of sets in $`\mathcal{P}_v`$.

- *Clash:* an entry clashes. Published entries do not, because their $iv$ is new and a call offers one value to each class, namely its own $iv$, $`com_{j\alpha}`$, $h$ or $ch$. After $t$ queries, a query meets at most $t+q$ offered values. This sums to $(Q^2/2+qQ)2^{-\nu'}$, and $\nu'\ge\nu$.
- *Bad entry:* a new query to $X_1$ or $X_2$, whose closure holds an entry $(msg,iv_0)$ of $`H_{iv}`$, is bad for $\mathcal{K}(msg)$. The list is fixed before the query, so Lemma 2 applies. Each query goes to one oracle, so Hit and Bad entry together cost $Q\max(\delta_1,\delta_2,2^{-\lambda})$.
- *Cross:* on the core of a call with key $\kappa$, a pair of $\mathcal{K}(msg)$ with $`\kappa^{*}\ne\kappa`$ passes. The list is fixed before the run, and $w$ is invalid for $`\kappa^{*}`$ by Lemma 1(b). So $`\Theta(W,\kappa^{*})=0`$ has probability $1/\lvert L\rvert$. Otherwise (2) leaves at most two values for $\Delta$, which is uniform on $\mathcal{A}$ and independent of $V,W,\xi,\pi_1$ and $A$. This costs $\ell/\lvert L\rvert+2\ell/\lvert\mathcal{A}\rvert$ per call.

*Extraction.* Take a win without these events. All of Check's queries are in the public table, and each link that it follows is the unique one.

Suppose that its input of $X_2$ was published by a call. That call has the same set, by the tag, and as the answer is admissible, this input was the call's last. The links give the same $h,C,\eta,\xi$ and $msg$, and the same digests and streams off $\Delta$, hence the same $(\mathsf{c},\mathsf{r})$. Since the adversary wins, the call's key differs from $`\kappa^{*}`$. That is Cross.

So the input was a new query, and its closure was complete at that time. Its entry of $X_1$ is not bad. Either it too was a new query, or it was published, and then no lane is full, because the $`com_{j\Delta_j}`$ of that call have no preimage in the public table. Now $\Delta$ fits $`(\kappa^{*},\gamma^{*})`$ and the entry of $X_2$ is not bad, so some full lane is valid for $`\kappa^{*}`$.

By Lemma 3, applied in each set, a reduction that holds only the public keys produces the view and the public table of Game 2 exactly. It follows the links of each output, and finds for each full lane the one key, if any, for which it is valid: the constraint $i(b)$ gives $\kappa_b$ by one inversion, as in Lemma 1(b). It looks that key up among the targets. By Lemma 1(a), a valid lane holds an AES key that inverts its target. ∎

For the running example with $\ell=1$, the bound is at most

```math
\varepsilon_{ow}+Q\,2^{-128}+q\,2^{-118.9}+Q^2\,2^{-257}+((3q+U)Q+2q^2+U^2/2)\,2^{-256}.
```

The device stores no count of its signatures, but the bound does grow with $q$. Its term per call sums to $2^{-55}$ at $q=2^{64}$, and to $2^{-25}$ at $q=2^{94}$, the total of $2^{30}$ keys with $2^{64}$ signatures each. It comes from Cross, in which one honest key's core happens to pass for another. In the bound, each signature is worth about $2^{z_2}$ queries, and it costs the device more hash calls than that.

The term $`\varepsilon_{ow}`$ grows with $q$ too, since the reduction simulates each call at about the cost of Check. Suppose that nothing beats trying keys, at the time of one hash call each. Then we [estimate](../../code/signing/hidden-key-authorization/params.out) this share at $2^{-207}$ per call for AES-256, by Lemma 1(c) with $U=2^{30}$. For AES-128 it is $2^{-112}$, which exceeds the term from Cross.

One key can also serve several parameter sets. A set that does not count for a win puts only its $\lambda$, $`\varepsilon_{cap}`$ and $\nu$ into the bound, however large its soundness error.

Theorem 1 says nothing about new cores for an old message, so our theorems do not cover a ledger whose transaction identifiers depend on cores.

## F. Unlinkability

By Lemma 3 the key enters a core only through $A=\gamma+\pi_1D+Z(\kappa)$, where a fresh secret mask is a one-time pad. So a real core should look like Dummy's. The game below also returns the mask, to show that a keyless core can be explained afterwards for any key, by the one mask that makes it pass.

**Linking game.** A bit $\mathsf{b}$ is uniform, and the adversary outputs a guess $\mathsf{b}'$. It has unlimited computation, and makes $Q$ classical queries. Account now also returns the account's secret, and Sign, Aux and Other are as before. A new call, **Challenge**, takes an account with key $\kappa$, and $par$, $msg$ and $\rho$.

- For $\mathsf{b}=0$, it draws $\gamma$ uniformly and runs Sign.
- For $\mathsf{b}=1$, it runs Dummy$`(msg)`$ and puts $`\gamma=\mathsf{r}+\sum_b\mathsf{c}_b\kappa_b`$.

It returns the core and $\gamma$. A message given to Challenge must occur in no other call, and $q$ counts the calls to Sign and to Challenge.

**Theorem 2 (unlinkability).** With $`\lambda,\varepsilon_{cap},\nu`$ as in Theorem 1,

```math
\Big\lvert\Pr[\mathsf{b}'=\mathsf{b}]-\frac{1}{2}\Big\rvert\le Q2^{-\lambda}+q\varepsilon_{cap}+((2q+U)Q+2q^2+U^2/2)2^{-\nu}.
```

Suppose instead that the game draws $\rho$ for each call to Challenge, with $\nu$ fresh secret bits. Then messages may repeat, and the adversary may be given all seeds in place of Sign, Aux and Other. The same bound holds with $q(Q+q)$ in place of $UQ+U^2/2$.

*Proof.* Pass to Game 2 in both worlds, with Dummy as an ideal run. Each call to Challenge is a new call. In each world, the events Overflow, Stale and Hit and those on seeds have the stated total. By Lemma 3, both worlds now run $\mathrm{Sim}(msg)$ and return a uniform pair $(A,\gamma)$ with $A+\gamma=\pi_1D+Z(\kappa)$. In the second case, make only Challenge's queries to $H_c$ private. They are new unless their $\rho$ occurs in a query or in another call to Challenge. ∎

So a core made under a fresh mask is as good as independent of the key, even for the holder of $sk$, as long as the mask stays hidden. The core and its mask together depend on the key in both worlds, and anyone who has both can test a guess of $\kappa$.

In the running example the bound is at most $Q2^{-256}+q2^{-184}+((2q+U)Q+2q^2+U^2/2)2^{-256}$. The term $Q2^{-\lambda}$ explains why tree nodes have 256 bits when soundness has only 128. Whoever guesses one hidden node opens its lane and gets $sk$ and $\kappa$, so privacy at the level of a 256-bit key needs $\lambda=256$.

A deterministic device needs the rule that messages do not repeat. Otherwise a holder of $\kappa$ computes from a core the mask that would make it pass, asks the device to sign again with that mask, and compares.

Finally, our scheme needs both of its rules on the mask, the first against forgery and the second against linking.

**Proposition 2 (the mask rules are needed).** (a) If $`\gamma^{*}`$ may depend on the core, anyone who holds $\kappa$ forges. (b) Two cores under one $(\kappa,\gamma)$ satisfy

```math
\sum_b(\mathsf{c}_b+\mathsf{c}'_b)\kappa_b=\mathsf{r}+\mathsf{r}',
```

which a holder of $\kappa$ can test, and which holds with probability $1/\lvert L\rvert$ under independent uniform masks. These are $e$ linear equations over $B$. So at $e=16$, three cores under one pair give $\kappa$ if the system has rank 32.

*Proof.* (a) Run Dummy and solve for the mask, as Challenge does for $\mathsf{b}=1$. (b) Add the two residues. ∎

## G. Custody on a ledger

Theorem 1 is about messages, but a user cares about money: notes should move only as the device's screen showed. Three things stand between the two. The message must bind the host to one pair $(\kappa,\gamma)$. It must bind the host to the outputs that the user approved. And since sessions can abort, one approval should serve for many attempts, of which only one can land.

Any host that first commits to its witness, and then proves constraints over an extension of $B$, can use the core, if a digest in $msg$ fixes the committed $(\kappa,\gamma)$ and the proof checks that $\kappa$ consists of bytes, as Lemma 2 needs. If the host batches its constraints, the core or $(\mathsf{c},\mathsf{r})$ must also be hashed before their weights are drawn (Proposition 3). We work through the rest for [the gray-box pool](../systems/gray-box-pool-supply.md).

### What we need from the pool

The pool keeps a table with one *record* for each note. A payment fills one *slot* in a batch of $n$. It has two inputs, real or dummy, and two outputs, and it spends from a *prefix* of the table, which ends at block height $ht$. In the first two rounds of a session, every host commits to its witness. The aggregator hashes these commitments into a state $st_2$, which gives a challenge $\chi$ in a large field $E$, with $`z_{\chi}`$ grinding bits. Each host then sends its nullifiers $nf$, its new note commitments $y$, and *fold messages*, which show that its real inputs are in the table. Next comes a challenge $\beta$, whose weights batch all the constraints into one check. The weights are distinct monomials of degree 1 or 2 in independent elements of $L$.

In this section the letters $s,k,y,V,M,d,n,\sigma$ have the pool's meanings, while its $\gamma$ and $msg$ become $\mathsf{g}$ and $ext$. Its digest oracle is $H$, and $X_s,X_r$ are two of its *wallet oracles*, which no verifier calls. All are independent of the oracles of Section A.

- A *setup* is $\theta_0=H(lb,\Pi,\mathsf{R})$. The label $lb$ names the network, the profile and the fixed relation, and two ledgers have different labels. $\Pi$ is the program that computes the pool's cipher, and must pass the pool's syntax check. The matrix $\mathsf{R}$ over $B$ is an oracle answer on $(lb,\Pi)$.
- An *address* is a pair $(a,ck)$ with $a=a_0+\mathsf{R}(nk,ak)$. Here $ak$ is the key that authorizes spends, while $a_0$ and the nullifier key $nk$ are derived from a string $s$. The address with index $j$ has $(s,ck)=X_s(\theta_0,vs,ak,j)$, for a viewing seed $vs$.
- A record holds $\chi$ and the note commitment $`y=(M_0+V,\ M_{+}+\chi m_1+\chi^2m_2)`$, where $m_1,m_2\in E$ pack $(V,a)$ injectively. The value $`v<2^{52}`$ is encoded as $V=\mathsf{g}^v$, for a generator $\mathsf{g}$ of $\mathrm{GF}(2^{64})^{\times}$, and the pad $`M=(M_0,M_{+})`$ is derived from a key $k$. An *opening* of the record is a tuple $(s,ak,k,V)$ that gives $y$.
- The payer computes $k$ and an encrypted value $ct$ from $(ck,\sigma,o,v)$ by wallet oracles, for a salt $\sigma$ and the output number $o$. The payee *credits* exactly the records made in this way with $\chi\ne 0$.
- A slot has *one holder*: its two inputs share one $ak$. Its statement is $d=H(\sigma,\theta,net,ct_1,ct_2,ext)$. The digest $\theta$ hashes $\theta_0$, the pool's parameters, the prefix's height, length and root, and the payee of fees. The integer $net$ is the public exit plus the fee, less the deposit, and $ext$ holds these amounts and the destinations. A slot is accepted up to height $ht+H_w$, for a window of $H_w$ blocks.
- The pool's parameters are separate from the core's $par$. Once its table is nearly full it allows an *exit set* of them, under which value only leaves in public: both output values are 0, $ct$ and $y$ follow a fixed rule, and no record is appended.
- The ledger stores every nullifier that an accepted slot shows, for a real or a dummy input. It refuses a posting that shows a stored nullifier, or shows one nullifier twice, in one slot or in two.
- The host reads all of a session's randomness from $X_r$, on a secret key $rk$, the whole payment and a fresh nonce.

The pool's proofs exclude $`\mathcal{E}_0`$, a collision or late preimage of $H$, which has probability at most $r^22^{-\nu}$ over $r$ entries. They also exclude a few *failure events*, or lucky challenges. One is a collision of nullifiers, with total probability at most $`\varepsilon_{nb}`$, and the rest have probability at most $\varepsilon$ per query. The events read the setup from the closure of their query, so they cover all setups and chains at once. We take four facts from [the pool's analysis](../systems/gray-box-pool-supply.md), of which the first three hold on each chain outside these events. As there, validators read the true table, and one that checks it by a private sketch adds $1/\lvert L\rvert$ per check to each bound (Lemma 8 there).

- (F1) The closure of $st_2$ defines at most one witness $`f^{*}`$ per slot. In an accepted slot, it satisfies every constraint whose coefficients lie in the closure of the input of $\beta$ (Theorem 1 there).
- (F2) Each real input carries the value that its record was created with, dummy inputs carry 0, no record is used twice, and each slot balances over the integers (Theorem 2 there). Of $ak$, the proofs use only the check that it consists of bytes.
- (F3) If an accepted input shows the nullifier of a record with an opening, then it is a real input on that record, and has that opening's $(nk,ak)$ (Theorem 3 there).
- (F4) Answer the digests of the host's Merkle leaves privately, and fix the witness, apart from the pads of the fold messages, so that the constraints hold for any challenges. Then the host's messages can be sampled from public data (Lemma 9 there). In the proof of privacy, $a$ becomes uniform and independent of $ak$ (Theorem 4 there).

### Six changes to the pool

1. *Class.* The key becomes $ak=(\kappa,cls)$, of 33 bytes, and $\mathsf{R}$ gets one more column. The *class byte* $cls$ names the rule of spend authority and the key type. Without it, a host could spend any key under the weakest rule that the pool accepts. It is a parameter under $\theta$ and a constant of the relation. Other classes keep all the pool's constraints, with a byte of their own. An account's name is $acc=(\theta_0,cls,\text{number})$, and its host gets $(vs,rk)=H_a(seed,acc,view)$, where $view$ is a fixed tag.
2. *Relation.* The pool's own spending key goes, with its AES blocks. The witness holds $\kappa$, still checked to consist of bytes, and a new $\gamma\in L$, read from $X_r$. The residue is a new linear constraint. A slot without real inputs signs under a throwaway seed, also read from $X_r$.
3. *Salt.* The salt now commits to the outputs: $\sigma=H(r,O)$, where $r$ is a 256-bit secret from $X_r$ and $`O=(a_o,ck_o,v_o)_{o=1,2}`$. In an exit set $O$ is empty. The salt is a link field of $d$, though no verifier opens it.
4. *Session.* With $\chi$ the host receives $st_2$ and its slot number $\iota$. The message is $msg=(st_2,\iota,d,\chi,nf_1,nf_2,y_1,y_2)$. The host asks for one core per session and sends it with its last fold message, whose digest also holds $(\mathsf{c},\mathsf{r})$ as raw data. The validator builds $msg$ from its own values, runs Check, and hashes the $(\mathsf{c},\mathsf{r})$ that Check returns.
5. *Branch and set.* $\theta$ also hashes a branch name $br$ and the core's parameter set $par$. For each $ht$, consensus fixes one $br$, and one $par$ per class. All the core's sets use the pool's field $L$.
6. *Change.* A slot's change address has the index $(chg,nf_1)$, for a tag $chg$, and is never handed out. So change needs no counter. An honest host uses this address only if the first input is real.

### The device

The device is visited twice. Before the session, the user approves an *intent* $I=(br,O,net,ext,nf_1,ht_0)$, where $ht_0$ is the earliest height of a prefix that the payment may use. The device answers with a *token*, a MAC on the intent, so that it need not remember what was approved. During the session the host brings the token back and gets a core. A retry can use the same token, but every attempt shows the nullifier $nf_1$, so a chain accepts at most one.

The firmware lists the setups $(lb,\Pi,\mathsf{R})$ and the parameter sets that it serves. It also fixes two small numbers, a window of $H_t$ blocks and a limit of $c$ calls. Whenever the user unlocks it, the device draws a 256-bit nonce $\mathsf{n}$, which it keeps in volatile memory with a count of calls. It locks after $c$ calls to Auth, or after one mismatch at the gate.

**Confirm**$`(acc,I)`$ checks ranges, and a public cap on the account number. It marks an output as change exactly if $(a_o,ck_o)$ is the address of $acc$ with index $(chg,nf_1)$. It shows $lb$, $br$, the account's class and number, $net$, $ext$ and $ht_0$. For each other output it shows the value and the whole address, $ck_o$ included, or the digest of that address under $H$, whose collisions fall in $`\mathcal{E}_0`$. On approval it returns the $\nu$-bit token $H_a(seed,acc,tok,fw,\mathsf{n},I)$, where $tok$ is another tag.

**Auth** takes $acc$, $I$, a token, the preimage of $\theta$, and $r,st_2,\iota,\chi,nf_2,\gamma$. In each of its two runs it does the following.

1. It checks the token under its own $(fw,\mathsf{n})$, and that $\chi\ne 0$ and $ht_0\le ht\le ht_0+H_t$.
2. It checks that $\theta$ names the $\theta_0$ and $cls$ of $acc$, the $br$ of $I$, a listed $par$ of this class, and an exit set exactly if $O$ is empty.
3. It computes $\sigma,ct_o,d$ and $y_o$ itself, using $\Pi$, and signs $(par,msg)$.

Of the inputs, the device learns only their nullifiers and their total value. The token can omit $\gamma$ and $par$, because Theorem 1 lets the host choose both.

The device never sees the host's witness, so why should the outputs there be the approved ones? The witness and the salt are both fixed before $\chi$ is drawn. Each determines a note commitment as a polynomial in $\chi$, and different polynomials rarely agree. Without the salt's commitment to $O$, a host could pick the address to show after seeing $\chi$, and the record would not bind the value shown.

So we add one failure event, the *intent event*, for which we fix the wallet oracles to arbitrary functions. It occurs at a query for $\chi$ whose closure holds a slot with $`f^{*}`$ and the preimages of $d$ and $\sigma$, if an output of $`f^{*}`$ has $`(V^{*},a^{*})\ne(\mathsf{g}^{v_o},a_o)`$ and yet gives the note commitment computed from $(\sigma,O,\chi)$. Then $\chi$ is a root of a fixed nonconstant polynomial of degree at most 2. There are $2n$ outputs, so the probability per query is at most $`4n2^{-z_{\chi}}/\lvert E\rvert`$.

Let $\varepsilon'$ be $\varepsilon$ with this added to its record term. The class byte also multiplies the counts of address pairs and of openings by $2^8$, in Lemmas 3 and 4 of [the pool's analysis](../systems/gray-box-pool-supply.md), and we include that in $\varepsilon'$. At P1 the terms for addresses and records [become](../../code/signing/hidden-key-authorization/params.out) at most $2^{-248.9}$ and $2^{-133.9}$, so $\varepsilon'$ is still $2^{-128}$. There $`\varepsilon_{nb}\le Q^22^{-246.9}+Q2^{-220.9}`$.

### Supply

A flaw in the core might let a thief spend other people's notes, but it should not let anyone create value. To the pool the residue is just one more constraint, provided that its coefficients are fixed before the weights are drawn.

**Proposition 3 (supply does not depend on the core).** Replace Check by any function of $(par,msg,core)$ and the oracles of Section A that rejects or returns 33 elements of $L$. Then in the clear form (F1) to (F3), and the classical and quantum bounds of Theorems 2 and 3 of [the pool's analysis](../systems/gray-box-pool-supply.md), hold with $\varepsilon'$ in place of $\varepsilon$. But if neither the core nor $(\mathsf{c},\mathsf{r})$ is hashed before $\beta$, any key holder can make a false slot pass the batched check, whenever the residue's weight is nonzero.

*Proof.* Fix the oracles of Section A and show them to the adversary, so that the verifier queries only the pool's oracles. Lemma 1 there gives the classical and the quantum bounds together, from two facts: the verifier's queries on a winning output hold a collision or a true failure event, and each event has small probability per query. So it is enough to go through the events and the extraction again.

The events on addresses and records count one more byte in $ak$, which $\varepsilon'$ includes. The event at $\beta$ says that $`f^{*}`$ violates a constraint, and yet the weighted sum of the constraints vanishes. The residue gets a monomial of its own as its weight, and its coefficients are raw data in the closure of the input of $\beta$. So the sum is still a nonconstant polynomial of degree at most 2 in the challenges, and the probability is the same. The residue is linear in the witness and fits the pool's layout (Lemma 4 below), so the degrees and lengths in the other events stay as they are. The proofs never used the blocks of the spending key, and Check only adds a way to reject.

For the last claim, commit to a mask $\gamma'$, wait for $\beta$, and sign under $\gamma'+\mathsf{e}$. The residue then takes the value $\mathsf{e}$, which can be chosen to cancel the weighted sum of the other constraints. The host computes its later messages from its witness as usual. The pool's zero-sum check tests only that weighted sum, and its other three checks hold for every committed witness. ∎

### Spend authority

**Custody game.** The adversary plays all hosts, aggregators and miners. Account now also returns $(vs,rk)$, Other is as before, Sign and Aux are gone, and different accounts may have different setups. There are at most $q$ calls to Confirm, each of which counts as an approval, and to Auth. The adversary chooses $rnd$, $fw$ and $\mathsf{n}$ in each, and is never locked out. $Q$ includes the queries to $H$ and the wallet oracles that these calls make, whose inputs the adversary knows. At the end it outputs any number of chains, each a setup, a schedule of $br$ and $par$, and a sequence of batches that validators accept. The validators' queries count in $Q$ too.

A *record of the key* $(\kappa,cls)$ is a record of the chain that has an opening under this key, for any $s$. A slot *carries* $(acc,I)$ if it does what the intent says:

- Its $\theta$ names the setup of $acc$, the branch $br$ and a height from $ht_0$ to $ht_0+H_t$.
- Its statement has the intent's $net$ and $ext$, and its first nullifier is $nf_1$.
- Either $O$ is empty and the slot uses an exit set, or its records are credited by the addresses $(a_o,ck_o)$ at the values $v_o$, and were created with these values.

Consider the accepted slots that have $`par\in\mathcal{P}_v`$ or are of another class. The adversary wins if one of them shows the nullifier of a record of an account's key, on a chain with that account's setup, and carries no $(acc,I)$ approved by an account with this key. Showing the nullifier is enough, so burning a note wins just as stealing it does.

**Theorem 3 (custody, clear form).** Let all accounts have one class, and let each slot have one holder and balance by itself, in batches of any allowed $n$. The adversary wins with probability at most the bound of Theorem 1 with $\ell=1$, plus

```math
Q\varepsilon'+\varepsilon_{nb}+((Q+q)^2+q)2^{-\nu}.
```

An intent is carried at most once per chain, only under the label and branch shown, and only up to height $ht_0+H_t+H_w$. Outside the same events, a slot that carries it consumes records of the key worth at most $v_1+v_2+net$, so the key loses at most what the device showed. Each change record is credited by an address computed from the seed and the slot's $nf_1$.

*Proof.* The pool's extraction gives a binder, and with it we turn a thief into a forger.

Treat $st_2$ as a link field in each query to $`H_{iv}`$ and each call to Auth. Exclude $`\mathcal{E}_0`$, over $Q+q$ entries, and all the failure events. The binder looks in the view for the witness $`f^{*}`$ of slot $\iota$ in the closure of $st_2$. If it exists and its $`\kappa^{*}`$ consists of bytes, the binder outputs its $`(\kappa^{*},\gamma^{*})`$. Outside $`\mathcal{E}_0`$, this closure never changes afterwards.

In Game 1 of Theorem 1, the token for an input that Confirm never answered is uniform and unseen. So Auth refuses all such inputs, except with probability $q2^{-\nu}$. Confirm and Auth can then be computed from Aux and Sign, and we output the cores of all accepted slots in the forgery game.

Now take a slot that shows the nullifier of a record of $(\kappa,cls)$. By (F3) it has class $cls$ and $`\kappa^{*}=\kappa`$. By (F1) its pair passes, on a core that Check accepts for $(par,msg)$. Unless the forgery game is won, an account $acc$ with this key signed that message in Auth, under an approved $I$.

There are no collisions, so the preimages of $d$, $\theta$ and $\sigma$ are the device's, and they lie in the closure of $st_2$. Hence the slot's $\theta$ passed the checks of Auth. Its note commitments and $ct_o$ are those that the device computed, so its records are credited. Outside the intent event, they were created with $(v_o,a_o)$. So the slot carries $(acc,I)$.

A chain refuses a second use of $nf_1$, whatever string the host named: in the same batch or in a later one, and for a real input or a dummy. It also refuses a slot above height $ht+H_w$. The last two claims are (F2) and Confirm's rule for change. ∎

At P1 the added terms are at most $Q2^{-127.9}+(Q+q)^22^{-246.8}$. The pool's $`\varepsilon_{nb}`$ is what brings the 126.7 bits of the core down to about 123. For several classes of device, we sum the bound. Two accounts share a key with probability at most $`2\varepsilon_{ow}`$, by Lemma 1(d).

The device checks neither $nf_1$ nor the table's root, so it is the label and the branch that keep a test payment off the main network. After a chain split, one intent may be carried once on each side. That can happen through a slot whose prefix precedes the split, or through any slot if neither side renames its branch.

### The compressed form

In the pool's *compressed form*, the aggregator replaces the hosts' long messages by digests and one argument $\Sigma$ about them. Lemma (compression) of [the pool's analysis](../systems/gray-box-pool-supply.md) builds $\Sigma$ for any session whose checks have a form that it calls (∗). Let $`\mathsf{m}_h`$ be the replaced messages of slot $h$, and $`\mathsf{s}_h`$ its clear data, both vectors over $L$. Apart from one term that reads the folded table, each check must be a polynomial in $`(\mathsf{m}_h,\mathsf{s}_h)`$ that is the same for all slots. Its total degree must be at most the pool's bound on the degree of constraints, which is at least 17.

The coefficients of the residue differ from slot to slot, so we count them as clear data. The core stays in the clear. The pairs $(\mathsf{c},\mathsf{r})$ enter the session as $nf$ and $y$ do, by a tree over the slots, in the first state that follows the last fold message. The last fold's challenge is drawn on that state or a later one, and $\beta$ after it. For each posted slot the validator runs Check, and appends the 33 elements $(\mathsf{c},\mathsf{r})$ to $`\mathsf{s}_h`$.

**Lemma 4 (the residue keeps the form).** After the six changes, the checks of a slot have the form (∗) with the same bound on the degree, and Lemma (compression) holds for them. The messages also keep their lengths, so a parameter set that lies in the range of that lemma stays in it.

*Proof.* The symbols $F$, $\Gamma$, $\alpha$ and $\lambda_l$ are the pool's. It lays the witness out in rows of cells, which lie in a field $F$ with $B\subset F\subset L$. It writes each constraint $c$ as a sum over the rows $l$ of polynomials $`\Gamma_{c,l}`$ in the cells of row $l$. Only one check reads the constraints. It comes after a challenge $\alpha$, and compares a linear form in one message with

```math
\sum_l\lambda_l(\alpha)\sum_c\beta_c\,\Gamma_{c,l}(\mathsf{u})+\text{masks},
```

where the message $\mathsf{u}$ is a combination of the rows over $L$, and the $\lambda_l$ are fixed polynomials.

This class emits no constraints for the part of $\Pi$ that derived $ak$, and no byte check on its outputs. So the 32 cells of the spending key are now free, and so are the 32 auxiliary cells of that check. Put $\kappa$ in the first, where the byte check on the spending key serves for it, and the $[L:F]$ cells of $\gamma$, 8 at P1 and 16 at P2, in the second. The program $\Pi$ passes the same syntax check as before, which gives every cell a place of its own, so no other part of $\Pi$ reads the places of $\kappa$. The remaining cells of that part keep their places, and are set by the pool's rule for unused cells.

The pool read the old $ak$ in one more place, the address $a=a_0+\mathsf{R}(nk,ak)$ of each input. The outputs of $\Pi$ lie wherever $\Pi$ puts them, so the constraints that multiply $a$ by other cells read copies in fixed places, and linear constraints tie these copies to the outputs. In those constraints we move each term that read byte $b$ of the old $ak$ to the place of $\kappa_b$, with the same coefficient. The relation then has $a=a_0+\mathsf{R}(nk,(\kappa,cls))$ for the one $\kappa$ that the byte check and the residue read. The move changes the row and the place of a linear term, and adds no cell. Thus the number and the length of the rows stay the same, and these fix the lengths of the messages. Let $\kappa_b$ be at place $p_b$ of row $l_b$, and cell $j$ of $\gamma$ at place $`p'_j`$ of row $`l'_j`$, and let $`(\mathsf{f}_j)`$ be the basis of $L$ over $F$ in which $\gamma$ is held. With its weight $`\beta_{res}`$, and its constant counted in row 1, the residue adds to the check the term

```math
\beta_{res}\Big(\sum_j\mathsf{f}_j\,\lambda_{l'_j}(\alpha)\,\mathsf{u}[p'_j]+\sum_b\mathsf{c}_b\,\lambda_{l_b}(\alpha)\,\mathsf{u}[p_b]+\lambda_1(\alpha)\,\mathsf{r}\Big).
```

This has total degree 2 in $`(\mathsf{m}_h,\mathsf{s}_h)`$, and its coefficients depend only on the layout and the challenges. The class byte adds a constant vector to each address. This vector and the moved terms are the same for all slots, since a batch has one $\theta$. Dropping the constraints that derived and checked the old $ak$ only removes terms. The term for the table and the other checks do not change, so the form is (∗).

The proof of Lemma (compression) asks two more things of the clear data. The states must obey the pool's rules for links, which the new tree does as the tree for $nf$ and $y$ does. And the failure events that read $`\mathsf{s}_h`$ must find it in the closure of their challenge. In $\Sigma$ these challenges all come after the session's last. Each state links to the one before, so their closures hold $(\mathsf{c},\mathsf{r})$, and so does the closure of the input of $\beta$. The error of the lemma and its range depend on the lengths of the messages, the degree and the parameters of $\Sigma$, and not on the length of $`\mathsf{s}_h`$ or the number of checks. ∎

**Corollary 1 (compressed form).** Let $`\varepsilon_{\Sigma}`$ be the error of Lemma (compression). The first claim of Proposition 3 and Theorem 3 hold in the compressed form, with $`\max(\varepsilon',\varepsilon_{\Sigma})`$ in place of $\varepsilon'$. At P1, for parameter sets in the range of that lemma, this is $2^{-128}$, and no bound changes.

*Proof.* We follow Corollary 1 of the pool's analysis. By Lemma (compression), each state has a list of at most one history of messages, which is read from the state's closure. Read the failure events, the intent event among them, on that history. The state $st_2$ is the one on which $\chi$ is drawn. Its history and the hosts' leaves define at most one witness $`f^{*}`$ per slot, so the binder still has width 1, and outside $`\mathcal{E}_0`$ its value never changes. The event at $\beta$ finds $(\mathsf{c},\mathsf{r})$ in the closure of its input, by the proof of Lemma 4.

Exclude the failure events of $\Sigma$ too. Each reads one challenge and its closure, as Lemma 1 of the pool's analysis asks for both of its bounds. They belong to other challenges than the session's, so a query costs the larger of the two errors. Then an accepted batch has a history that passes all the checks, with the $(\mathsf{c},\mathsf{r})$ that Check computed, and each of its initial segments is the history in the list of its state. So (F1) to (F3) hold, and the two proofs use nothing else of the hosts' messages. ∎

The residue posts nothing beside the core. The verifier of $\Sigma$ reads 33 more elements of $L$ per slot, and needs at most 33 more values from the aggregator for the whole batch. The hosts' messages are the same in both forms, so Theorem 4 below covers both.

### Privacy

In the pool's privacy game the adversary plays the aggregator. It describes two worlds of payments, and must tell which one the honest wallets are running. The worlds agree in what the pool concedes, such as the statements, payments to addresses that the adversary knows, and which sessions share a note. An honest address is *unexposed* if the adversary is never given it.

Our two proofs now hide each other. The host's proof hides the mask, and the mask hides the key in the core.

**Theorem 4 (privacy).** Take the pool's privacy game with $q_w$ calls, honest hosts, and for each session the same class and parameter set in both worlds. Devices answer every call of the honest hosts, the user unlocking and approving afresh whenever the lock or the token's window requires it. The adversary has no access to the devices. It supplies any $st_2$ and $\iota$, has the call Other of Section E, and is given the $\kappa$ and $sk$ of every account. Change counts as an unexposed address, which the game names by the first input. The advantage is at most the bound of Theorem 4 of [the pool's analysis](../systems/gray-box-pool-supply.md), with $2q_w$ in place of $q_w$, plus

```math
Q2^{-\lambda}+q_w\varepsilon_{cap}+q_w(4Q+5q_w)2^{-256}.
```

*Proof.* Answer the seed oracles and the queries for $\sigma$ privately, along with those that the pool's first game makes private. A call makes at most one seed, for an account or as a throwaway, so the seeds cost $(Qq_w+q_w^2/2)2^{-256}$, and the secrets $r$ cost the same. Then $vs$, $rk$ and $\sigma$ are uniform, as in the pool's proof.

Give each note that serves as a first input an independent change address, as if by one more call for an address in each session. This differs from the game only in the event $\mathsf{N}$ that two such notes have one nullifier, which we can bound only once nullifiers are uniform. So the probability of a right guess lies between those of two events in the changed game: a right guess without $\mathsf{N}$, and a right guess or $\mathsf{N}$. Every reduction below computes the nullifiers, and so can decide both events. Each later step therefore moves the probability of either event by at most the cost of that step. In the last game a guess is right with probability $1/2$, and $\mathsf{N}$ has probability at most $q_w^22^{-257}$. So the steps are paid for once on each side of $1/2$, and $\mathsf{N}$ adds only that term.

The salts of the sessions, and then their statements $d$, are distinct except with probability $q_w^22^{-256}$, so each core is a new call. Pass to Game 2 of Theorem 1, where Stale costs $2q_w(Q+q_w)2^{-256}$, and to private leaves for the host. Fix a session's witness, $\gamma$ included, and the randomness of Sim. These fix $\mathsf{c}$ and $`\mathsf{r}=\gamma+\sum_b\mathsf{c}_b\kappa_b`$, so the residue is a true constraint with constant coefficients. By (F4), the host's messages can be sampled from public data and $(\mathsf{c},\mathsf{r})$.

Now $\gamma$ enters only $A$, and only once. So $A$ is uniform, and the core can be sampled from $msg$. The key $\kappa$ enters only the addresses, and the pool's proof continues unchanged. ∎

## H. Why the corrections stay on chain

The corrections take 7,543 of a core's 11,962 bytes, or 3,448 of 7,867 with AES-128. It is tempting to leave them off the chain, and let the aggregator prove that suitable ones exist. Nearly all that Check does with them is algebra. But they are also hashed by $X_1$, and proving that step would put the oracle back in a circuit. Here are two ways to avoid the hash, each with an attack on the resulting variant of our scheme. They rule out these variants, and are not lower bounds.

The first is to draw the challenge later, once the aggregator has committed to $C$ in some cheaper way. Then a host can bring a deterministic device two different challenges for one tree.

**Proposition 4 (no late challenge).** Take any variant in which each lane is opened at all leaves but one. Whoever sees $C_j$ and two openings of one tree with $`\Delta_j\ne\Delta'_j`$ can compute $w$. So if a device is a function of its input, and lets an input change $\Delta$ but not the tree and $C$, then two calls give $sk$.

*Proof.* The two co-paths give all $N$ streams of lane $j$, and $W=u_j+C_j$. ∎

The usual cure is to hash every input into the signing randomness. But an input that depends on $C$ cannot go there, since $C$ depends on that randomness. Informally, then, a device with only a seed, and no trusted randomness or memory, cannot take its challenge from the aggregator. The same reasoning tells against a challenge shared by a batch, grinding by the host, and additive shares across devices.

The second way is to hash only a short linear digest of $C$, which algebra can check. Then the forger changes $C$ after seeing the challenges, inside the kernel of the digest. The test on the witness is quadratic, but by touching only every other round of AES the forger moves just one factor of each product, and is left with linear equations.

**Proposition 5 (no short linear digest).** Take the AES-128 relation with $e=16$ and $\lvert\mathcal{A}\rvert=N^{\tau}$. Let $X_1$ hash $\Lambda(C)$ in place of $C$, for a uniform public $`\mathbb{F}_2`$-linear map $\Lambda$ with $d_1$ bytes of output, and let anyone prove that some $C$ with this digest passes the rest. Put $d_0=96\tau-48$. Then one run of Dummy and linear algebra forge for any given $(\kappa,\gamma)$, except with probability $`2^{8(d_1-d_0)}+N^{1-\tau}+\varepsilon_{cap}`$.

*Proof.* Run Dummy, and then add a vector $\zeta_j$ to each $C_j$. Let it be supported on the 80 bytes $t_i$ of rounds 1, 3, 5, 7 and 9, and for $j\ge 2$ also on $m$ and $\mu$. This moves $`[\phi]_j(\Omega)`$ by $D_j(\Delta_j)\phi(\zeta_j)$. The $T_i$ move only in odd rounds and the $S_i$ only in even rounds, so the change in $Z(\kappa)$ is an $`\mathbb{F}_2`$-linear map $\psi$ of $\zeta$.

Let $\mathcal{V}$ be the space of those $\zeta$ with all $\Upsilon(\zeta_j)=0$, which leave $\tilde{v}$ as it was. Its dimension is at least $8(64+96(\tau-1))$. If $\Delta_j\ne 0$ for some $j\ge 2$, then $\psi$ maps $\mathcal{V}$ onto $L$: vary $m$ in $\zeta_j$, and restore $\Upsilon$ with $\mu$. So the $\zeta\in\mathcal{V}$ that make the pair pass form a coset of a space $`\mathcal{V}_0`$, of dimension at least $8d_0$.

The streams, $C$ and the fresh challenges are independent of $\Lambda$, so $`\mathcal{V}_0`$ is too. Each nonzero combination of the output bits of $\Lambda$ vanishes on $`\mathcal{V}_0`$ with probability at most $2^{-8d_0}$. So $\Lambda$ maps $`\mathcal{V}_0`$ onto its whole range of $d_1$ bytes, except with probability $2^{8(d_1-d_0)}$. Then the coset meets the kernel of $\Lambda$, and a $\zeta$ in both changes no oracle input. ∎

At $\tau=15$ we have $d_0=1{,}392$, against 3,448 bytes of corrections. [Our implementation of the attack](../../code/signing/hidden-key-authorization/linear_digest.c) forges with digests of 64 and 1,380 bytes, and fails at 1,420. The same proof covers the AES-256 relation, on the 209 bytes $t_i$ of rounds $1,3,\ldots,13$: 17 in round 1 and 32 in each of the others. There $d_0=225\tau-48$, which is 3,327 bytes against 7,543.

For a map that is not uniform, the argument needs a condition on its rank. Whether a linear digest can be sound at some length between $d_0$ and the full length of the corrections is open.

## I. Tokens and faults

### How long an approval lasts

Theorem 3 lets the adversary choose the device's nonce, so it survives a stuck random source, or a cloned device that shares the nonce. A good nonce adds something: the user can revoke every token just by locking the device.

**Proposition 6 (life of a token).** In the custody game, let the devices draw their own nonces, in $u$ unlocks, and lock by the rule. Except with probability $(UQ+U^2/2+q)2^{-\nu}+u^22^{-257}$, every core is made during the unlock, and by the build, that confirmed its intent, and each unlock makes at most $c$ cores.

*Proof.* In Game 1, Auth accepts only inputs $(acc,fw,\mathsf{n},I)$ that Confirm answered, except with probability $q2^{-\nu}$. Two unlocks share $\mathsf{n}$ with probability at most $u^22^{-257}$. ∎

After locking, only the cores already released remain, and each expires $H_w$ blocks after the prefix that it names. But a user who cannot check $ht_0$ against a source other than the host may approve a far height. The core then needs the root of a future table, and we expect one unpredictable record to spoil any guess. A full or idle table keeps its root, so there a malicious host can hold such a core until that height.

### Why the device signs twice

The correction $C_j=W+u_j$ hides the key only because the sum $u_j$ includes one stream that is never opened. Suppose that a fault drops some streams from the sum, and the challenge happens to hide one of those. Then the opened streams give all of $u_j$, and a single core gives $sk$, however fresh $rnd$ was. [Jendral and Dubrova](https://eprint.iacr.org/2025/378) recover FAEST keys from one faulty signature, and [Banda, Brinkmann and Krämer](https://eprint.iacr.org/2025/1745) study single faults across this family of signatures.

We [simulated two such faults](../../code/signing/hidden-key-authorization/faults.c) in one run of our own signer, with [these results](../../code/signing/hidden-key-authorization/sets.out). Skipping the call that expands half a lane gave the key in about half of the trials. Skipping the addition of one leaf gives it when the challenge hides that leaf, which has probability 1/256. It did so in 98 of 30,000 trials, within sampling error of the expected 117. In that case the leaking core passes both Check and the residue, so verifying after signing would not catch it. With the gate, neither fault released anything.

**Fault model.** In any call to Auth, the adversary may either fix the verdict of the gate, or replace the output of one of the two runs by any function of the device's secrets, its input and the oracles. It sees only the released output. Queries to $H_f$ by these functions count in $Q$.

**Proposition 7 (one fault per call).** (a) Except with probability $(Q+2q)^22^{-\nu-1}$, each call releases the output of a clean run or nothing. (b) If devices lock by the rule and faults occur in $u$ unlocks, the custody game is won with probability at most this term plus $(c+1)^u$ times the bound of Theorem 3.

*Proof.* (a) Exclude collisions of $H_f$. If the second run is clean, only its output can be released. If not, the first run and the gate are clean, so a released output equals the first.

(b) Fix all oracles in advance. In each unlock with faults, the first mismatch falls on one of $c$ calls or on none. For each of the $(c+1)^u$ patterns, take an adversary that makes no faults and drops answers by this pattern. It has the same view whenever the pattern is the true one. Sum over the patterns. ∎

The factor in (b) reflects a real leak in our signer. Whether a fault changes the output can depend on a bit of the key, as in the ineffective faults of [Dobraunig et al.](https://eprint.iacr.org/2018/071), and no stored counter bounds $u$. Each unlock with faults costs the bound $\log_2(c+1)$ bits. At P1 and $Q=2^{64}$ the bound of Theorem 3 is at least $2^{-63}$, so (b) says nothing from $u=21$ if $c=7$, or from $u=63$ if $c=1$. The model leaves out faults in both runs, lasting faults and timing, and faults in the lock, the output routine, Confirm, the display and the button.

No theorem needs $rnd$ to be fresh, apart from the second case of Theorem 2. We include it so that a repeated request grows a new tree, as a hedge against repeated traces and equal faults. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) analyze such hedging under faults. Power analysis of our signer is open.

## J. A MAC link as baseline

How much does the residue buy? The standard way to tie two proofs to one hidden key is to have each compute a one-time MAC of it, and to publish the tag. The device must then commit to the key and the mask as well, which lengthens every correction.

In this baseline the vectors are $W=(w,\kappa',\gamma',m,\mu)$, with $\kappa'\in B^{32}$ and $\gamma'\in L$, and the weights of $\Upsilon$ cover all but $\mu$. The $s_i$ and $t_i$ read the key from $\kappa'$, so $Z$ and $\Theta(W)$ take no key as an argument. The oracle $X_1$ also returns a weight $\vartheta_r\in L$ for each block of $e$ key bytes, and the MAC is

```math
\mathsf{t}(\kappa,\gamma)=\gamma+\sum_r\vartheta_r\,\mathrm{pk}(\text{block }r\text{ of }\kappa),\qquad\mathsf{t}(W)=\mathsf{t}(\kappa',\gamma').
```

- Sign takes $(\kappa',\gamma')=(\kappa,\gamma)$ and sends the tag $A=\mathsf{t}(W)$. It adds $`[\mathsf{t}](V)`$ to $\pi_1$, and includes $\pi_0$ in the input of $X_2$.
- Check recovers $`\pi_0=Z+D([\mathsf{t}](\Omega)+DA)+\pi_1D`$. A pair passes if $\mathsf{t}(\kappa,\gamma)=A$.
- Dummy runs Sign on $w=0$, $\kappa'=0$ and a uniform $\gamma'$, with $A=\Theta(W)+\mathsf{t}(W)$.

**Proposition 8 (baseline).** Propositions 1 and 3, Theorems 1 to 4 and Corollary 1 hold for this variant with the same bounds, without the term $2\ell q/\lvert\mathcal{A}\rvert$. Its core is $\tau(32+e)$ bytes longer.

*Proof.* By (2), $`Z+D([\mathsf{t}](\Omega)+DA)`$ has degree at most 2 in $D$, and its top coefficient is $\Theta(W)+\mathsf{t}(W)+A$. This is zero for Sign and Dummy, which gives completeness.

In Lemma 2, call a lane valid for $`\kappa^{*}`$ if its constraints hold and $`\kappa'=\kappa^{*}`$. Replace $`\Theta(W,\kappa^{*})`$ by $`\Theta(W)+\mathsf{t}(\kappa'+\kappa^{*},\gamma'+\gamma^{*})`$, and let a challenge fit only if the equation for $\pi_0$ holds too. For an invalid lane the new expression is affine in $(\xi,\vartheta)$ with a nonzero coefficient, so it vanishes with probability $1/\lvert L\rvert$. When the pair passes it is the top coefficient, so at most two $\Delta$ fit.

In Lemma 3, fix $(w,\kappa',\gamma')$. The pad $`[\mathsf{t}](V)`$ does not depend on $(m,\mu)$, $\pi_0$ is computed as in Check, and $A=\mathsf{t}(\kappa,\gamma)$. For Dummy, $A$ is $\gamma'$ plus a fixed value, and world 1 of Theorem 2 puts $\gamma=A+\mathsf{t}(\kappa,0)$.

Cross now asks that $`\mathsf{t}(\kappa+\kappa^{*},\gamma+\gamma^{*})=0`$ with $`\kappa^{*}\ne\kappa`$, which has probability $1/\lvert L\rvert$. The theorems use only these facts, with $(\vartheta,A)$ in place of $(\mathsf{c},\mathsf{r})$. The host's constraint $\mathsf{t}(\kappa,\gamma)=A$ is again linear in its witness and in $(\vartheta,A)$, which is all that Section G uses of the residue. Each lane's correction has $32+e$ more bytes. ∎

So the baseline would be 720 bytes longer at P1, which is 6%, or 9% with AES-128. With AES-256 it also needs ten hash calls per leaf, against nine. In return its term per call in Theorem 1 is $2^{-128}$, against $2^{-118.9}$, and it gives the host's verifier 3 elements of $L$, against 33.

The larger saving is common to both, and comes from having a host's proof to link to at all. Without one, [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) blind the key inside the signature, and report signatures two to three times as long as unblinded ones.

## K. Limits

Our theorems leave out much of what it takes to live with a signing device. The observations here are informal.

### Paying and receiving

A payment needs an approval and then a second contact with the device, during the same unlock. While the token lasts, a retry needs the device again but no new approval. It must keep $nf_1$, and a new fee needs a new approval. A core covers one slot and one account, so ten inputs take five approvals and five cores, and are not spent atomically. An air-gapped device cannot keep a batch waiting. It is left with the pool's *lone form*, a batch of one, which is visibly different and needs its own pass over the whole table. Such a payment takes [about 73 kB](../../code/systems/gray-box-pool-supply/prototype/sizes.out) in the pool's prototype, with AES-128 and $2^{26}$ records.

The host makes addresses, sees all payments and can censor them. A malicious host can hand out someone else's address, unless the device recomputes and shows each one. The device should then keep address numbers below a public cap, so that recovery finds them.

Classes, batch sizes and the pool's other parameters are visible on chain. Software wallets, and slots without real inputs, can hide among devices only by posting a full core, and the aggregator still sees how quickly they answer. By forcing retries the aggregator can also use up a device's $c$ calls, and see which other sessions then wait for the user to unlock it.

### Lost and copied state

Theorem 3 rules out theft, burning and redirection under every loss, rollback and clone of host or device. A restored wallet finds its change by one more query to $X_s$ and two trial decryptions per slot. Still, the host falls short of [keeping no state that matters](../../goals.md#r39).

- *It can pay twice.* A restored or cloned host forgets a finished session that may yet be posted, and a second approval, with another first input, then pays again. To be safe, the user waits $H_t+H_w$ blocks and then scans with the payee's address, which shows all payments to it.
- *It forgets whom it paid.* Without that address, the seed and the chain give the amount that left, but not the payee.
- *It counts.* Address and account numbers are counters.
- *It must not be cloned during a batch session,* since each clone can show the aggregator a part of the witness. The witness holds no spending key. But it holds $\kappa$, the outputs, and the $s$ and $nk$ of both inputs, which identify all past and future spends from those addresses. Two cores under one mask also link (Proposition 2). The lone form is safe under clones, on the terms of Proposition 3(c) of [the pool's analysis](../systems/gray-box-pool-supply.md), and stays so only if the device keeps $rnd$ constant, since a second core gives a second $\beta$.

A chain split copies the ledger itself. Both sides keep $\theta_0$, the keys and the nullifiers, so the leak that the pool has under reorganizations lasts between them. If two records of one address sit at the same position on the two sides, and both are spent, the nullifiers identify them.

### Subverted firmware

Nobody can check how the device chose $iv_0$ or the top co-path node of each lane. With 32-byte nodes, that is at least 512 free bytes in every core. Subverted firmware can post its encrypted seed there, even under an honest host, and the seed gives $sk$ and $vs$, and so all the funds. [Camenisch et al.](https://eprint.iacr.org/2017/639) close such a channel in TPM signatures by drawing the nonce jointly. Here the host cannot check the nodes, and closing the channel is an open problem. Our [preimage-proof signature](one-call-device-signatures.md), a proof of one hash call, instead hides the device's output inside the host's proof.

### Extensions

One address can serve several parameter sets, but the pool's label fixes $L$. So under one setup at P1, the error per round falls below $2^{-128}$ only by grinding, at one doubling of the work per bit. A stronger profile needs a new label and new keys.

The theorems do not cover value carried between slots, a stored core that is released on approval, or a Check that is moved whole into the aggregator's circuit. Two more ideas come without proofs.

- *Signing before the session.* For a single slot, $\gamma$ and the outputs could be padded under a key that the circuit derives. This adds bytes and cipher calls, and that key must not follow from the nullifier key.
- *Thresholds.* A slot could carry $t$ cores, each with its own mask and with the signer's index in $msg$. Each policy would have its own account, be approved once and kept under a MAC from the seed, and be hashed in the relation. Two of three then costs two cores. Some growth is to be expected. [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) show that if such a proof is distributed with black-box use of the oracle, and all parties but one may be corrupt, the verifier's queries must grow with their number. [Carozza and Couteau](https://eprint.iacr.org/2024/1897) hold the growth to $\lambda^2$ bits per party by an interactive protocol, which is 2 kB at the security level $\lambda=128$.

## L. Parameters, measurements and code

### Parameter sets

We build three sets and size a fourth for P2. All have $k=8$, one subtree per lane and $z_2=9$. For $\ell=1$ we ask that $2^{z_1}\ge\tau(\tau+1)/2$ and $8\tau+z_2-1\ge 8e$, which keeps both errors of Lemma 2 at or below $1/\lvert L\rvert$. With $n_b$ bytes per counter, $`n_{max}=2^{8n_b}`$, and a core has

```math
\nu/8+n_w+(\tau-1)(n_w+2e)+3e+\tau+2n_b+\tau(\lambda+\nu/8)
```

bytes. We [compute](../../code/signing/hidden-key-authorization/params.py) the following. A whole payment is a core plus the pool's own bytes, in a batch of 1,024 over $2^{32}$ records.

| | AES-256 (P1) | AES-128 | AES-128, short nodes | Sized for P2 |
| --- | --- | --- | --- | --- |
| $n_w,e,\tau,z_1,n_b$ | 473, 16, 15, 7, 2 | 200, 16, 15, 7, 2 | 200, 16, 15, 7, 2 | 473, 32, 31, 9, 3 |
| $\lambda,\nu$ | 256, 256 | 256, 256 | 128, 256 | 256, 384 |
| $\log_2$ of $\delta_1$, $\delta_2$ and the term per call, rounded up | −128.09, −128, −118.9 | same | same | −256.04, −256, −246.9 |
| Bits, from the terms in oracle queries | 126.7 | 126.7 | 126.7 | 192 |
| Core, bytes | 11,962 | 7,867 | 5,947 | 26,188 |
| Whole payment, clear form, kB | 61.8 | 57.7 | 55.8 | 128 |
| Whole payment, compressed form, kB | 14.6–15.0 | 10.5–10.9 | 8.6–8.9 | 34–35 |

The last line is an estimate, from the pool's model of its bytes. Its ranges run from decoding at the Johnson radius to unique decoding.

The 4.1 kB between AES-128 and AES-256 buy a longer key against holders of $\kappa$, and no smaller error per round. Short nodes give only 128-bit privacy. The last column is a size rather than a proved profile. Its 192 bits count classical queries, where P2 aims at quantum ones. The column also keeps AES-256, and Lemma 1(c) loses $\log_2U+3.7$ of those 256 bits. It needs 384-bit seeds, salts and digests, and its totals leave out the 64 more bits of address that the class byte would need there.

### Costs

Our [prototype](../../code/signing/hidden-key-authorization) builds its oracles from the BLAKE3 compression function, in [keyed modes](../../conventions.md#hashes): data in the key, a label in the counter and 64 bytes read. Reading 32 bytes would take 17 calls per leaf in place of nine, or nine in place of five with AES-128.

We take $`\epsilon_{j,i}=\mathsf{x}^iz^{j-1}`$, where $\mathsf{x}$ generates $B$ over $`\mathbb{F}_2`$, so that each lane supplies one byte of the pad for each $s_i$ and $t_i$. The device can then make one pass over the leaves, a lane at a time, and keep only about $2n_c+2e$ elements of $L$.

| | AES-256 | AES-128 | AES-128, short nodes |
| --- | --: | --: | --: |
| Hash calls, two runs | 83,100 | 51,900 | 51,700 |
| Hash calls, Check | 40,200 | 24,800 | 24,800 |
| Check in scalar code, ms | 4.3 | 2.4 | 2.4 |
| Device's cycles, two runs | 139 million | 78 million | 80 million |
| Device's RAM, working space + output, kB | 26.2 + 12.0 | 13.5 + 7.9 | 13.2 + 6.0 |
| Device's code, kB | 19.6 | 22.7 | 22.4 |

[The times](../../code/signing/hidden-key-authorization/times.out) are for one core of an Intel Xeon Platinum 8488C. [The cycles](../../code/signing/hidden-key-authorization/device.out) weight the instructions of one emulated signature by an assumed cost table without wait states, and the [random length of grinding](../../code/signing/hidden-key-authorization/params.out) moves the hash calls by 1 to 2%. At 64 MHz with [a margin of 12%](../../conventions.md#timings), the two runs alone take 2.4 s, or 1.4 s with AES-128, and the batch's last fold waits for them.

The cycles leave out the transfer of the core, the search for a good key, and the pool's part of Confirm and Auth. At P1 that part is 42 AES blocks, evaluated through $\Pi$, and some linear algebra. The rows for RAM and code leave it out too: each setup that the firmware lists brings $\mathsf{R}$, of 8.3 kB, and the lists of $\Pi$ for addresses and note commitments.

At 100 payments per second, cores add 103 GB to the chain per day, or 68 GB with AES-128.

For comparison, FAEST-128f and FAEST-128s, whose keys are shown, take 5,170 and 4,066 bytes in [version 3](https://faest.info/faest-spec-v3.0.pdf). Our nearest set is the one with short nodes, at 5,947. [Aranha et al.](https://eprint.iacr.org/2025/1261) sign in under 190 million cycles with FAEST version 1.1 at 128 bits, in constant time on a Cortex-M4. Our cycles are modeled, and for a different hash, so they should not be read as a speedup.

The closest comparison is in these notes. [Our AES proof signature](aes-proof-signature-hiding.md) also has a 256-bit key, and can sign under a 240-byte commitment to it, which the host's proof opens with no call of the oracle. In [format 89](aes-signature-residue-tail.md) that takes 7,496 bytes with the commitment, about 230 hash calls to verify and 131 million modeled cycles for two runs, and device and host can work in either order.

In exchange, the host's circuit computes a pseudorandom generator with 160 bytes of output, taken to be independent of the oracle, where the residue adds one linear constraint. The commitment also hides the key only as far as that generator and AES are pseudorandom, which Theorem 2 does not need. [The unmerged ledger](../systems/unmerged-ledger.md) is built on that commitment, and the theorems of Section G do not cover it.

Merging a core by recursion would put all of Check's 40,000 or 25,000 hash calls in a circuit. The [preimage-proof signature](one-call-device-signatures.md) makes the opposite trade. It leaves 33 bytes on chain and puts 258 hash calls in the circuit, where its random-oracle proof is a heuristic.

The single interleaved tree of [Baum et al.](https://eprint.iacr.org/2024/490) would shorten our cores to about 11.4 and 7.3 kB, with $T=102$ and a 3-byte second counter. [By sampling](../../code/signing/hidden-key-authorization/params.py), it raises the term per call to $2^{-116}$. It also needs more memory or hash calls, a cost that [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) work to reduce.

### What the code covers

The prototype has both AES relations, Sign with its gate, Check and Dummy, and its [README](../../code/signing/hidden-key-authorization/README.md) describes the tests. Its hashing differs from Section C. The signing randomness hashes $\kappa$ in place of $acc$, and gives each lane's root directly, with no common root. The name $par$ enters only the signing randomness and $iv$. The prototype also chains the leaves' digests instead of hashing them to $h$, and expands the challenges from $ch$ by further hash calls. It passes one key to both runs, and has no token, lock, display or key derivation.

[The pool's prototype](../../code/systems/gray-box-pool-supply) runs an AES-128 core inside its session, with a token, the class byte and the residue. Its counters have four bytes each, so the core has 7,871 bytes. In the compressed form, over $2^{26}$ records, a slot [takes](../../code/systems/gray-box-pool-supply/prototype/sizes.out) 10.5 kB in a batch of 1,024, and 12.8 kB in a batch of 64. Its code is vectorized: on an Intel Xeon Platinum 8488C it [makes a core](../../code/systems/gray-box-pool-supply/prototype/bench_times.out) in 0.51 ms, and verifies a slot of the larger batch in 0.54 ms. That prototype supports sizes and times only, since Theorem 3 does not cover its device. It hashes the intent separately, switches the residue off for two dummy inputs and sends change to address 0. It has no gate, device randomness or binding of branch and set, and its token has no nonce or firmware digest.

## Related work

The core is a FAEST-style proof, with the public key left out of its public hashes and one message masked. Its trees, corrections and AES relations follow [Baum et al.](https://eprint.iacr.org/2023/996), and its check is [QuickSilver](https://eprint.iacr.org/2021/076). Grinding to shorten such a proof comes from [a later paper by Baum et al.](https://eprint.iacr.org/2024/490) In their BBQ signature, [Delpech de Saint Guilhem et al.](https://eprint.iacr.org/2019/781) restrict keys to good secrets. In Banquet, [Baum et al.](https://eprint.iacr.org/2021/068) put the inverses in the witness, check $st=1$, and reduce inversion on good keys to inversion on all keys, as the proof of Lemma 1(c) does.

[Note 000006](../../../000006-faest/README.md) introduces these tools, and proves FAEST version 3 secure under assumptions on AES, with SHAKE as a random oracle, by reading the key from the forger's queries. Version 2, as [Baum et al.](https://eprint.iacr.org/2026/164) analyze it, has a shorter relation of degree 3. Both versions have been analyzed against quantum queries, and carrying the relation or such an analysis over is open. [Delgado](https://eprint.iacr.org/2026/1808) shows why each stream should be bound to the salt and its position, as $H_l$ does here.

The step from one proof to the other is Protocol 2.5 of [Frigo and shelat](https://eprint.iacr.org/2024/2010), who also link two proofs by a MAC, as Section J does. In the same spirit, [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) wrap only the algebraic checks of a proof, and leave its hashing outside the circuit. The blind signatures of [Bouillaguet et al.](https://eprint.iacr.org/2025/895) and [Baum et al.](https://eprint.iacr.org/2026/109) have a close relative of our first rule on the mask. They commit to a mask first and hash that commitment with the message, so that this hash stays outside the circuit.

With no second proof at hand, a signature of this kind can blind its key by proving another layer of encryption or commitment. That is the route of [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963), of [Bellebaum](https://eprint.iacr.org/2025/1193), and of [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945), whose proofs cover quantum queries. [Abe et al.](https://eprint.iacr.org/2026/2155) hide the instance of an AES-128 proof by a pad and a hash in the circuit, which takes their adaptor signature from 11,912 to 19,592 bytes. The disjunction proofs of [Yang et al.](https://eprint.iacr.org/2023/1257), [Hazay et al.](https://eprint.iacr.org/2024/1427) and [Chiang et al.](https://eprint.iacr.org/2025/113) hide which of several check polynomials has a zero top coefficient.

Anonymous attestation splits signing between a device and a host, as in [Camenisch et al.](https://eprint.iacr.org/2017/639) and, from hashes, [Chen et al.](https://eprint.iacr.org/2024/650), while [Garg et al.](https://eprint.iacr.org/2025/373) split the prover of a SNARK. [Paquin, Policharla and Zaverucha](https://eprint.iacr.org/2024/2013) bind a credential to a device by proving a signature under a committed key, and [Feneuil and Rivain](https://eprint.iacr.org/2025/061) design signatures that are cheap to verify in a circuit.

Elsewhere in these notes, standard signatures are [verified inside the host's proof](hidden-stock-signatures.md), or [take a fresh key for each note or opened tree](../systems/feed-forward-notes.md). [Lattice signatures under rerandomized keys](../keys/rerandomisable-lattice-signatures.md) stay closest to Sapling and Orchard.
