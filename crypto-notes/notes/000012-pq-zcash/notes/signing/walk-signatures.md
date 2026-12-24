# Walk signatures: few-time signatures that are cheap to verify in a circuit

A shielded spend can be the work of two machines. A [small *device*](../../goals.md#r5) holds the seed and signs what the user approves, and an [untrusted *host*](../../goals.md#r4) makes the proof. In Sapling, in Orchard and in Tachyon, Zcash's proposed next protocol, the device signs under a rerandomized curve key, and the proof connects that key to the note being spent ([Chapter 4](../../04-signing.md)). Here we use a hash-based signature instead, and hide it: the signature goes into the witness, and the proof checks it.

That changes what makes a signature good. It never reaches the chain, so its size matters little. What counts is the number of hash calls that the circuit spends on it.

We build a signature that takes 97 hash calls, each one BLAKE3 compression. SLH-DSA-128s, which is tuned for size and for $2^{64}$ signatures, takes 2,387 SHA-256 compressions on average, by the count of [Kudinov and Nick](https://eprint.iacr.org/2025/2203). The price is a *budget* of 4,096 signatures per key, which a device that holds only a seed cannot count.

## The idea: fold a tree

Take a tree in which every node has $a$ children and holds a secret. Give each node a *label*, the hash of its secret and its children's labels, and publish the label of the root. To sign, hash the message to a string of digits and follow them down from the root. *Open* each node on the way, by revealing its secret and its children's labels. The verifier checks one hash per node.

If the tree is deep enough, a new message almost surely leads through a node that has never been opened, and a forger is stuck there. But nobody can compute the root of such a tree.

So we fold it. Let two paths arrive at the same node of a layer whenever their last $w$ digits, their *window*, agree. The layers now stop growing at $a^w$ nodes, so the work of computing the root is only linear in the depth. A signature is a walk down the folded graph, and we call the scheme a *walk signature*.

The cost of folding is that paths can meet and part again. Here are two signed paths with binary digits and $w=2$, each node named by its window.

| Signed digits | Layer 1 | Layer 2 | Layer 3 | Layer 4 | Layer 5 | Layer 6 |
| --- | --- | --- | --- | --- | --- | --- |
| 001011 | 0 | 00 | 01 | **10** | 01 | 11 |
| 111000 | 1 | 11 | 11 | **10** | 00 | 00 |

They meet in layer 4, so a forger can splice the start of either to the end of the other, and sign 001000 or 111011. We call a path *covered* when all its nodes have been opened. Here two signatures cover four of the 64 paths.

A wider window makes splices rare. Follow a target path down the graph, and try to cover it with $r$ random signatures. At each layer, the signature that we are following takes the same turn as the target with probability $1/a$, and then we can *stay* with it. Otherwise we must *hop* to one of the other $r-1$, which has to agree with the target on a whole window. Theorem 1 turns this into a bound on the probability that the target is covered, in which each layer after the first $w$ contributes a factor

```math
f=\frac{1}{a}+\Big(1-\frac{1}{a}\Big)(r-1)\,a^{-w}.
```

We take $a=4$, since four 128-bit labels fill one BLAKE3 block, and $w=4$. Then $f$ is 0.25 after one signature, and only 0.29 after sixteen. Each further layer costs the verifier one hash call and still gains about 1.8 bits.

To get from sixteen signatures to thousands, we let a node's name also keep the first $h$ digits of its path. The top $h$ layers then stay a tree, which selects one of $a^h$ separate folded graphs, or *instances*. With $h=4$, our 4,096 signatures spread over 256 instances, sixteen to each on average, and the device has only one instance to recompute when it signs.

Last, the device randomizes the message's digest, so that the host cannot steer the path. It also *grinds*: it tries counters until $g$ other bits of the digest are zero, which makes each of a forger's attempts $2^g$ times less likely to succeed.

Our *main parameters* have $L=96$ layers and $g=12$. After $q=2^{12}$ signatures, a random digest has its zero bits and a covered path with probability at most $2^{-159}$ (Corollary 2). The 31 bits beyond 128 leave room for an attacker who sees $2^{31}$ keys and would be content to forge under any of them.

## What we prove

A forger must either find a covered digest or supply, for some label, an input that the device never revealed. Theorem 4 bounds both when the hashes are random oracles. A circuit has to compute a fixed hash, though, so Theorem 5 gives a reduction without oracles. For $U$ keys, each within its budget, and $V$ calls to the devices,

```math
\mathrm{Adv}^{\mathrm{forge}}\le\mathrm{Adv}^{\mathrm{prf}}+\mathrm{Adv}^{\mathrm{cov}}+2\,\mathrm{Adv}^{\mathrm{spr}}+V2^{-256}+U^22^{-233}.
```

The three advantages are for distinguishing the device's pseudorandom function, finding a covered digest, and finding a second preimage of a label in an honestly generated key. The cover game also counts a node as opened if only one secret gives its label. For a random hash that almost never happens, but it means that a win cannot be checked efficiently (Section F).

We assume that all three advantages are small for [keyed BLAKE3](../systems/hash-modes.md), although in the last two games the adversary controls BLAKE3's key input, or most of it. Both theorems cover classical and quantum attackers, who call the device classically.

Proposition 6 shows what to expect of a good hash, by evaluating the cover and second-preimage terms for random functions. Take $2^{27}$ devices with 16 keys each, so that $U=2^{31}$. At the main parameters the two terms total at most $3.26\cdot 2^{-128}$ per classical query, plus $2^{-107.5}$. Their quantum bound reaches 1 at $2^{62.1}$ queries.

The signature must also be tied to the notes that it spends. The transaction carries a salted hash of the notes spent and created, which the device checks before signing and the circuit opens. By Proposition 7, spending under a transaction or a list of notes that the user never approved takes a forgery, a hash collision, or an accepted proof from which no valid witness is extracted. We assume that extraction works even when the prover can call a signing device.

## What it costs

These are the costs at the main parameters, for two spends under one key and two outputs. Section I derives them.

| | Cost |
| --- | --- |
| On chain, beside the proof | 32 bytes, the salted hash |
| In the circuit | 102 hash calls: 97 for the signature, and 5 to tie it to the notes |
| Signing | about 34,000 compressions in 4 kB of memory, in one round, for a signature of 6.5 kB |
| Generating a key, and again for each key scanned when restoring a wallet | 7.7 million compressions |
| Storage | the seed on the device, and a recomputable cache of 4 kB on the host |

The 102 calls are 5% of a [wallet proof](../short-proofs/blake3-leaf-proof.md) with room for 1,983 calls, or 12% of one with room for 831. Spending under two keys about doubles that. On a Cortex-M4, we estimate 45 million cycles to sign and 10 billion to generate a key.

A small budget helps other hash-based signatures too, so the fair comparison is at equal budget and equal cost of key generation. The best baseline that we found is a chained form of FORS, the few-time signature inside SLH-DSA. For a cover probability of $2^{-128}$, with 12 grinding bits and the digest left out, it needs 109 calls, where a walk signature shortened to that target needs 77. That is at about our cost of key generation. At sixteen times that cost, the gap shrinks to 71 against 66.

## Where it stops

The device holds only its seed, so it can be cloned, restored or rolled back, and will answer just as before. But the budget needs a count that neither the seed nor the chain holds, and a host that collects too many signatures can forge spends. For one key, the cover bound falls from 159 bits to 136, 103 and 58 as the number of signatures doubles to $2^{13}$, $2^{14}$ and $2^{15}$, and an attacker who sees $U$ keys takes off up to $\log_2U$ more. The bound is loose by then, but the simulated figure falls fast too, from 88 bits at $2^{15}$ to 55 at $2^{16}$. By $2^{20}$ only the 12 grinding bits are left.

So this is not a [*stateless signer*](../../conventions.md#terms), which would keep full security for $2^{64}$ signatures, and it misses our goal of [keeping no memory that matters](../../goals.md#r39). More instances raise the budget, but key generation grows in proportion: $2^{20}$ signatures at 152 bits take 1.9 billion compressions. The way out is a hypertree, in which one-time keys certify other keys that are generated only when needed. Section I sketches one, and [ladder hypertree signatures](ladder-hypertree-signatures.md) build a stateless signer on these walks, at 640 calls.

The labels have 128 bits and the secrets 168, short of the 256-bit digests and keys of [our profile P1](../../conventions.md#security-bounds), and they cannot be widened for notes already issued. We estimate that an error near $2^{-256}$ per query would take a circuit about six times as large. And since the signature is part of the witness, the device must sign first, which gives up [signing and proving in either order](../../goals.md#r6).

## Related work

Signing by opening part of a graph of hashes goes back to [Bleichenbacher and Maurer](https://doi.org/10.1007/3-540-48658-5_9), whose framework for one-time signatures [Zhang, Cui and Yu](https://eprint.iacr.org/2023/850) revisit. [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) lower the verifier's work for one-time signatures made of hash chains. Our question is how such a graph behaves when it is used many times. [Groot Bruinderink and Hülsing](https://eprint.iacr.org/2016/1042) ask it of Lamport and Winternitz keys that sign a second message.

The usual few-time signatures also reveal a subset of their secrets, and are also secure until a new subset is covered by old ones. They descend from HORS, by [Reyzin and Reyzin](https://eprint.iacr.org/2002/014), through the PORS of [Aumasson and Endignoux](https://eprint.iacr.org/2017/933) and the FORS of [Bernstein et al.](https://eprint.iacr.org/2019/1086), with later variants by [Yehia, AlTawy and Gulliver](https://eprint.iacr.org/2020/564) and by [Abri and Katz](https://eprint.iacr.org/2025/2069). We take grinding from the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778). Earlier, [Bos, Hülsing, Renes and van Vredendaal](https://eprint.iacr.org/2020/898) searched over a counter in the message hash to make XMSS signatures quick to verify, improving a method of Perin, Zambonin, Martins, Custódio and Martina (ISCC 2018).

[Kölbl and Philipoom](https://eprint.iacr.org/2022/1725), [Fluhrer and Dang](https://eprint.iacr.org/2024/018) and [Gonzalez](https://eprint.iacr.org/2025/298) show what SPHINCS+ gains from a smaller budget, as do Kudinov and Nick.

[Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) observed, for aggregation in a STARK, that each hash-based signature is only a witness, so that its hash calls matter more than its size. Others have also built signatures from symmetric primitives to be checked inside proofs: [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) for aggregation, [Chen, Dong, Newton and Wang](https://eprint.iacr.org/2024/649) for group signatures, and [Feneuil and Rivain](https://eprint.iacr.org/2025/061) from arithmetization-oriented permutations.

## A. Setting and security game

**The unit of cost** is one BLAKE3 compression $`\mathrm{cf}_t(key,block)`$, which is output block number $t$ of keyed BLAKE3 on a 64-byte message. It takes a 256-bit key slot, a 512-bit block, and the 58-bit number $t$, which we use as a tweak.

**Parameters.** The arity is $a\ge 2$, and $`[a]=\{0,\ldots,a-1\}`$ is the set of digits. The theorems hold for general sizes, and *our format* gives them the values below.

| Symbol | Meaning | Our format |
| --- | --- | --- |
| $a$ | children of a node | 4 |
| $n$ | bits of a label | 128 |
| $k$ | bits of a node's secret, with $k\le an$ | 168 |
| $\pi$ | bits of a key's identifier | 64 |
| $\rho$ | bits of a randomizer | 224 |
| $\kappa$ | bits of a seed or a token | 256 |
| $L$ | nodes on a path | 96 |
| $`n_{\mathrm{key}}`$ | bound on the key index | 16 |
| $`n_{\mathrm{adr}}`$ | bound on the address index | $2^{20}$ |

The *identifier* $pid$ goes into every hash of a key's graph, so that one guess by the adversary rarely counts against more than one key. The *token* is a MAC on the public key. The host stores both, and the token lets the device recognize its own public key without generating it again. Secrets are longer than labels so that many secrets give the same label, which Section F will use.

A signature has one entry, or *row*, for each node of its path. A *type* fixes the number of rows $L$. A *parameter set* is $par=(h,w,g,type)$, with $g\le 16$ and $1\le w\le\ell$, where $\ell=L-1-h$ is the number of digits that steer the path inside an instance. The firmware holds a *list* of $`n_{\mathrm{set}}`$ parameter sets, one per type, each with its budget $q$. It also fixes $`n_{\mathrm{key}}`$ and $`n_{\mathrm{adr}}`$.

We use one type, with the main parameters $(h,w,g)=(4,4,12)$ and $q=2^{12}$. If several types could receive funds, the host would pick the weakest, so the least budget would apply.

**Functions.** There are three, domain-separated from each other.

- $K(sk,\cdot)$ is a pseudorandom function keyed by the seed $`sk\in\{0,1\}^{\kappa}`$. It never appears in the circuit.
- $`F(t,pid,x,B)\in\{0,1\}^n`$ is the node hash. It takes a tweak $t$, an identifier $`pid\in\{0,1\}^{\pi}`$, a secret $x$ and a *block* $B=(B[0],\ldots,B[a-1])$ of $a$ labels. Honest secrets come from a set $X$ of size $2^k$, but $F$ accepts any $x$ in a finite set $X'$ that contains $X$ and $0$. An input of $F$ is an *$`F`$-point*.
- $G(R,c,ak,m)$ is the digest. It takes a randomizer $`R\in\{0,1\}^{\rho}`$, a 32-bit counter $c$, a public key $ak$ and a message $m$ from a finite set.

The range of $G$ is $`\mathcal{D}=\{0,1\}^{16}\times[a]^{L-1}\times\mathcal{E}`$. The first part is for grinding: a value $D\in\mathcal{D}$ is *accepted* for $par$ if $g$ fixed bits of that part are zero. The second part is the digit string $`d(D)=(d_1,\ldots,d_{L-1})`$. The third is whatever is left of the hash output, 50 bits in our format, and is ignored.

In a payment, the message $m$ is the *sighash*, the 256-bit digest of the transaction. The device recomputes it from the data that the user approves.

**The game $\mathrm{Forge}(U,V)$.** The adversary plays a malicious host of many devices, each with an independent uniform seed. There are $U$ keys, and so at most $U$ seeds. Key $u$ is a distinct triple of a device, an index and a listed parameter set.

For every key, the adversary receives all that a host might hold: the public key $ak_u$, the token $\tau_u$ and the labels of all nodes. It also receives the $`n_{\mathrm{adr}}`$ *extra values* $K_u(\text{extra},\cdot)$, from which Section G makes addresses. Here $K_u(\cdot)=K(sk,index,par,\cdot)$ is the pseudorandom function of key $u$.

The adversary makes at most $V$ classical calls to the devices, of two kinds.

- $\mathrm{Sign}(u,ak',\tau',m)$ runs the signing algorithm, and models one approval by the user. At most $q$ distinct messages may be submitted for key $u$, where $q$ is the budget of its parameter set.
- $\mathrm{Show}(u,ak',\tau')$ returns whether the device accepts $ak'$ as its own, as it must before displaying an address. It needs no approval.

The adversary wins if it outputs $`(u^{*},m^{*},\sigma^{*})`$ with $`\mathrm{Vf}(ak_{u^{*}},m^{*},\sigma^{*})=1`$, where $`m^{*}`$ was never submitted for $`u^{*}`$. It also wins if some call accepts an $ak'\ne ak_u$. Its probability of winning is $\mathrm{Adv}^{\mathrm{forge}}$. A new signature on an old message is not a win, and the game has no corruption of devices.

The triples are fixed before the game. To cover a host that creates keys adaptively, take all of them, so that $U$ is $`n_{\mathrm{key}}n_{\mathrm{set}}`$ times the number of devices. Key generation is deterministic, so running it again gives nothing new. The signature scheme never reads the extra values. In every proof below they become independent uniform strings at the first step, and are then handled like tokens.

A device that is corrupt from the start is one that the adversary can run itself, so the bounds hold for the other devices once that work is counted as the adversary's. If devices are corrupted during the game, a reduction can guess the device under attack and run all the others. That multiplies the bound for one device by the number of devices, and again counts the others' work. For $2^{27}$ devices with 16 keys each, the factor costs the classical bounds 27 bits. Our quantum bounds then [reach 1](../../code/signing/walk-signatures/estimates.out) by $2^{49.5}$ queries, and generating the other keys already takes $2^{53.9}$ compressions. Theorem 6 of [ladder hypertree signatures](ladder-hypertree-signatures.md) avoids the guess for its own scheme, with random oracles.

## B. Construction

**The graph.** A node is named by its layer, the first $h$ digits of its path and the last $w$. So a digit string $d\in[a]^{L-1}$ visits, at layer $`j\in\{0,\ldots,L-1\}`$, the node

```math
v_j(d)=\big(j;\ d_1,\ldots,d_{\min(j,h)};\ d_{\max(1,j-w+1)},\ldots,d_j\big).
```

These $L$ nodes form $\mathrm{path}(d)$. The node $`v_{j+1}(d)`$ depends only on $v_j(d)$ and $`d_{j+1}`$, and we call it $`\mathrm{child}(v_j(d),d_{j+1})`$. The $a$ children of a node are distinct, because $w\ge 1$ puts the last digit in the name.

Layers $0,\ldots,h-1$ hold the *selector nodes*, which form a tree above $M=a^h$ instances. The other nodes are *instance nodes*. Layer $h+i$ of one instance has $a^{\min(i,w)}$ nodes, so a key has

```math
N=\frac{a^h-1}{a-1}+a^h\sum_{i=0}^{\ell}a^{\min(i,w)}
```

nodes, about 5.8 million at the main parameters. In our bounds, $N$ is the largest such number over the list. Each node $v$ has a tweak $t_v$ that depends only on $v$ and $par$, and distinct nodes of one key have distinct tweaks.

**Key generation**, $\mathrm{Gen}(sk,index,par)$.

1. Set $pid=K_u(\text{pid})$. Give each instance node the secret $x_v=K_u(\text{node},v)\in X$, and each selector node $x_v=0$.
2. Work from the last layer up. The block of $v$ is $B_v=0$ at layer $L-1$, and elsewhere holds the children's labels, $`B_v[e]=y_{\mathrm{child}(v,e)}`$. The *honest point* of $v$ is $\alpha_v=(t_v,pid,x_v,B_v)$, and its label is $y_v=F(\alpha_v)$.
3. The public key is $`ak=(y_{\mathrm{root}},pid,par)`$, where the root is the node of layer 0. The token is $\tau=K_u(\text{token},ak)$.

The host stores $ak$, $\tau$, and either the labels of the $M$ instance roots or all the labels. The device stores only $sk$.

**Signing**, $\mathrm{Sign}(u,ak',\tau',m)$.

1. Refuse unless $\tau'=K_u(\text{token},ak')$.
2. Set $R=K_u(\text{coin},ak',m)$. Find the least counter $c$ for which $D=G(R,c,ak',m)$ is accepted, and refuse if there is none.
3. Output $`\sigma=(R,c,(x_v,B_v)_{v\in\mathrm{path}(d(D))})`$.

Device and host share the last step. The device either recomputes the selected instance and sends its rows on the path, or, if the host has all the labels, sends just the secrets on the path. The host adds the missing labels. The device reads no label from the host, apart from the public key that the token vouches for.

**Verification**, $\mathrm{Vf}(ak,m,\sigma)$, for $`\sigma=(R,c,(x_j,B_j)_{j=0}^{L-1})`$ with $x_j\in X'$.

1. Check that the key's type is the one expected, which fixes $L$.
2. Compute $D=G(R,c,ak,m)$ and check that it is accepted. Set $d=d(D)$ and $`y=y_{\mathrm{root}}`$.
3. For $j=0,\ldots,L-1$, check that $`F(t_{v_j(d)},pid,x_j,B_j)=y`$, and if $`j<L-1`$ set $`y=B_j[d_{j+1}]`$.

This costs $L+1$ compressions. The $F$-point checked at step $j$ is the *point of row $j$*.

Honest rows pass, because $`B_{v_j}[d_{j+1}]=y_{v_{j+1}}`$. Signing fails only if no counter is accepted, which for a random $G$ has probability $(1-2^{-g})^{2^{32}}\le e^{-2^{16}}$.

**Firmware rules.** Every call refuses an index of $`n_{\mathrm{key}}`$ or more, and a parameter set outside the list. The device displays the index and the set. $\mathrm{Show}$ accepts only if $\tau'=K_u(\text{token},ak')$. Section H shows what goes wrong if the host may choose any index or any set. Even so, it is the host that names the key in each call. Unless the user checks the display, every approval may count against the weakest key that holds funds.

**Memory.** An instance can be recomputed in place. In layer $h+i$ with $i\ge w$, the $a$ nodes that differ only in the oldest digit of their window have the same $a$ children, and these groups partition both layers. So the device reads $a$ labels and overwrites them with their $a$ parents. It needs room for $a^w$ labels, which is 4 kB at the main parameters.

**Encoding.** In our format, $F$ and $G$ are one compression each.

- $F$ is the first 128 bits of $`\mathrm{cf}_t(x\Vert pid,B)`$. The slot for $x$ has 192 bits, of which honest secrets fill 168.
- $G$ is the first 256 bits of $`\mathrm{cf}_{t'}(R\Vert c,ak\Vert m)`$. The digits are the low 190 bits, and grinding uses the top 16.
- A tweak is a 4-bit tag, a 10-bit layer and a 44-bit address. $F$ and $G$ each have a tag, which must be used nowhere else, either by the rest of the circuit or by the proof system. Our prototype gives them 8 and 9, and its [proof system](../short-proofs/blake3-leaf-proof.md) uses 1 to 7 and 15.
- The public key is the 128-bit root label, the 64-bit identifier and a 64-bit parameter word. That word holds a 20-bit window mask with its low $2w$ bits set, a 24-bit selector mask with its low $2h$ bits set, a 4-bit type, and a 16-bit grinding mask with $g$ bits set. So $h\le 12$ and $w\le 10$.
- To form the address of row $j$, put the first $\min(j,12)$ digits, oldest lowest, above the last $\min(j,10)$ digits, newest lowest, and AND the result with the selector and window masks. Within a layer, every digit in a node's name has its own position, so tweaks are distinct.

The masks are witness values, so one circuit with fixed wiring verifies every $(h,w,g)$ in this range.

The prototype derives three subkeys and $pid$ from $(sk,index,par,L)$, and cuts three secrets from each block of pseudorandom output. The proofs treat this cascade as the single function $K$, and the end of Section E gives what the subkeys add to the bound.

## C. The cover bound

We first look inside one instance. Fix a target $`s^{*}\in[a]^{\ell}`$. For $`j\in\{0,\ldots,\ell\}`$, let $`I_j=\{\max(1,j-w+1),\ldots,j\}`$ be the positions in the window of layer $j$. A string $s\in[a]^{\ell}$ *covers* layer $j$ if it agrees with $`s^{*}`$ on $I_j$, so that both visit the same node there.

Neighboring windows overlap, so the layers are far from independent, and we cannot just multiply their probabilities. The trick is to hop only when forced to. Then we leave a string at a position where it disagrees with the target, and cannot come back to it until that position has slid out of the window. So no digit of any string is looked at twice, and the probabilities do multiply.

**Theorem 1 (cover bound).** Let $s^1,\ldots,s^r$ be independent uniform strings in $[a]^{\ell}$, with $r\ge 1$ and $1\le w\le\ell$, and let $f=\frac{1}{a}+(1-\frac{1}{a})(r-1)a^{-w}$. For a nonempty $`J\subseteq\{w,\ldots,\ell\}`$, the probability that every layer of $J$ is covered by some $s^i$ is at most $`r\,a^{-w}f^{|J|-1}`$. In particular, all layers are covered with probability at most

```math
P(r)=r\,a^{-w}\Big(\frac{1}{a}+\Big(1-\frac{1}{a}\Big)(r-1)\,a^{-w}\Big)^{\ell-w}.
```

*Proof.* Write $`J=\{j_1<\cdots<j_{|J|}\}`$. Each $`I_{j_e}`$ has $w$ positions and contains $j_e$. Suppose that every layer of $J$ is covered, and choose a string to follow at each. Let $s^{i_1}$ be any string that covers $j_1$. For $e>1$, if $`s^{i_{e-1}}`$ agrees with $`s^{*}`$ at position $j_e$, we stay, and set $`i_e=i_{e-1}`$. Otherwise we hop to any string $s^{i_e}$ that covers $j_e$. Then $`i_e\ne i_{e-1}`$, since $`j_e\in I_{j_e}`$.

So for some sequence $`\iota=(i_1,\ldots,i_{|J|})`$ the following event $`E_{\iota}`$ holds, where agreement is always with $`s^{*}`$.

- The string $s^{i_1}$ agrees on $`I_{j_1}`$.
- At each stay, where $`i_e=i_{e-1}`$, the string $s^{i_e}$ agrees at $j_e$.
- At each hop, where $`i_e\ne i_{e-1}`$, the string $`s^{i_{e-1}}`$ disagrees at $j_e$ and $s^{i_e}$ agrees on $`I_{j_e}`$.

These are conditions on single digits of the strings, and the digits are independent and uniform. We claim that either $`E_{\iota}`$ is empty or no digit has two conditions on it.

Fix $\iota$ and a string $s^i$. The indices $e$ with $i_e=i$ form maximal intervals. An interval $[e_1,e_2]$ demands agreement on $`I_{j_{e_1}}`$ and at $`j_{e_1+1},\ldots,j_{e_2}`$, and disagreement at $`j_{e_2+1}`$ if $`e_2<|J|`$. These positions are distinct. Let $[e_3,e_4]$ be the next interval of the same string, so that $`j_{e_2+1}<j_{e_3}`$. If $`j_{e_3}-w+1\le j_{e_2+1}`$, then position $`j_{e_2+1}`$ lies in $`I_{j_{e_3}}`$ and must both agree and disagree, so $`E_{\iota}`$ is empty. Otherwise every position of the later interval lies above every position of the earlier one. This proves the claim.

Hence, if $\iota$ has $\nu$ hops,

```math
\Pr[E_{\iota}]\le a^{-w}\,a^{-(|J|-1-\nu)}\,\big((1-1/a)\,a^{-w}\big)^{\nu}.
```

Now sum over $\iota$. There are $r$ choices for $i_1$, and at each later index one way to stay and $r-1$ ways to hop. So the sum factors into $`r\,a^{-w}f^{|J|-1}`$. For the last claim, take $`J=\{w,\ldots,\ell\}`$. ∎

At $r=1$ the bound $P(r)$ is $a^{-\ell}$, which is exact. So $a=4$, $h=0$, $w=1$ and $L=65$ give a one-time signature with just 257 nodes and cover probability $2^{-128}$. Other one-time signatures are cheaper still to verify (Section I).

For a whole key, we average over the number of signatures that land in the target's instance. Given signed digit strings $P_1,\ldots,P_q\in[a]^{L-1}$, let $\mathrm{Rev}$ be the set of *opened* nodes: those on the paths of the $P_i$, and all selector nodes, which have no secret. Let $\mathrm{Cov}\subseteq\mathcal{D}$ be the set of *covered digests*, the accepted $D$ with $\mathrm{path}(d(D))\subseteq\mathrm{Rev}$. Their fraction is $p=|\mathrm{Cov}|/|\mathcal{D}|$.

**Corollary 2 (covered fraction).** If the $P_i$ are independent and uniform, then

```math
\mathbb{E}[p]\le\bar{p}:=2^{-g}\sum_{r=1}^q\binom{q}{r}M^{-r}(1-1/M)^{q-r}\min(1,P(r)).
```

*Proof.* $\mathbb{E}[p]$ is $2^{-g}$ times the probability that the path of an independent uniform $d$ lies in $\mathrm{Rev}$. Fix $d$, and let $`s^{*}`$ be its last $\ell$ digits. By the definition of $v_j$, a string $P$ has $`v_{h+j}(P)=v_{h+j}(d)`$ exactly if it shares the first $h$ digits of $d$ and its last $\ell$ digits cover layer $j$.

The number $r$ of strings that share the first $h$ digits is binomial with parameters $q$ and $1/M$. Given which strings they are, their last $\ell$ digits are independent and uniform. If $r=0$, the node $v_h(d)$ is not in $\mathrm{Rev}$. Otherwise apply Theorem 1. ∎

At the main parameters, [exact arithmetic](../../code/signing/walk-signatures/cover_bound.py) gives $\bar{p}\le 2^{-159}$. In bounds for several keys, $\bar{p}$ is the largest value over the list, with each set taken at its own budget.

## D. The path lemma

What if the forger's path is not covered? Read its signature from the top. As long as the rows are the honest ones, each hands an honest label down to the next. So at the first row that departs from the honest one, or that reaches an unopened node, the forger must hit an honest label. It has then found either a second preimage or a secret that was never revealed.

**Lemma 3 (path lemma).** Let $F$ be any function, let the labels $y_v$ and secrets $x_v$ be any values, and define $B_v$, $\alpha_v$ and $ak$ from them as in key generation. Suppose that $\mathrm{Vf}(ak,m,\sigma)=1$, with digits $d$.

1. If every row $`j'<j`$ has the point $`\alpha_{v_{j'}(d)}`$, then for $v=v_j(d)$ the point $\xi$ of row $j$ has tweak $t_v$ and identifier $pid$, and $F(\xi)=y_v$.
2. Let $\mathrm{Rev}$ be a set of nodes that does not contain $\mathrm{path}(d)$. Then there is a first row $j$ at which $v_j(d)\notin\mathrm{Rev}$ or the point differs from $`\alpha_{v_j(d)}`$. This $j$ is determined by $\sigma$, $d$, the labels and the secrets of the nodes in $\mathrm{Rev}$. Item 1 applies to it, and $\xi\ne\alpha_v$ or $v\notin\mathrm{Rev}$.

*Proof.* For item 1, row 0 is compared with $`y_{\mathrm{root}}`$. If $j>0$, row $j-1$ has the honest point of $`v_{j-1}(d)`$, so row $j$ is compared with $`B_{v_{j-1}(d)}[d_j]=y_{v_j(d)}`$. For item 2, some node of the path is outside $\mathrm{Rev}$, so $j$ exists. To find it, we need honest points only for nodes in $\mathrm{Rev}$. The rest is the definition of $j$. ∎

## E. Security with random oracles, classical and quantum

In this section $K$, $F$ and $G$ are independent uniformly random functions, and $k\le an$ as before. The adversary has unlimited computation and makes $Q$ oracle queries in total. A quantum query may be in superposition over all inputs of all three functions, while calls to the device stay classical.

Each way of forging is then a search. A query to $K$ may hit a seed. A query to $G$ may guess a randomizer before the device reveals it, or land on a covered digest. A query to $F$ may guess an unopened secret, or hit a label by chance. Its tweak and identifier aim it at no more than one node in each key that has that identifier.

So let $\mu$ be the largest number of keys that share an identifier, when identifiers are uniform. Let $p_u$ be the covered fraction $p$ of Section C for key $u$, independent over keys. A query finds a secret, a second preimage or a covered digest at a rate bounded by

```math
\varepsilon_0=\mathbb{E}\big[\max\big(\mu\,(2^{-n}+2^{-k}),\ \max_up_u\big)\big].
```

Since $\mu-1$ is at most the number of pairs of keys with equal identifiers, $\mathbb{E}[\mu]\le 1+U^22^{-(\pi+1)}$. With Corollary 2, this gives

```math
\varepsilon_0\le\varepsilon:=(1+U^22^{-(\pi+1)})(2^{-n}+2^{-k})+U\bar{p}.
```

We need two more quantities: $\beta$, for accidental coincidences between two honest keys, and $C$, which takes the place of the number of queries in a quantum search. They are

```math
\beta=U^2N\,2^{-(\pi+1)}(2^{-n}+2^{-k}),\qquad C=4(Q+2)(Q+3).
```

**Theorem 4 (unforgeability with random oracles).** For classical queries,

```math
\mathrm{Adv}^{\mathrm{forge}}\le(Q+2)\big(U2^{-\kappa}+2^{-\rho}+\varepsilon_0\big)+\beta+V2^{-\kappa}+U^22^{-(\kappa+1)}.
```

For quantum queries,

```math
\mathrm{Adv}^{\mathrm{forge}}\le\Big(\sqrt{CU2^{-\kappa}}+\sqrt{C2^{-\rho}}+\sqrt{C\varepsilon_0}+\sqrt{\beta+V2^{-\kappa}}\Big)^2+U^22^{-(\kappa+1)}.
```

In our format $\beta\le U^2N2^{-192.99}$. At the main parameters with $U=2^{20}$ keys, $\varepsilon$ is at most $1.001\cdot 2^{-128}$, so the width of the labels sets the level, and the quantum term $C\varepsilon_0$ reaches 1 near $Q=2^{63}$. That term is tight up to a constant factor. The verifier accepts any $x$ in the root's row, so a forger can hang a graph of its own under the root and search for an $x$ that restores the root's label. Then $Q$ iterations of Grover's search find one with probability about $(2Q+1)^22^{-n}$, while this is small.

### Switching oracles

One tool lets us prove both bounds at once. If two oracles differ only on a set that the adversary is unlikely to query, then we may switch one for the other. For quantum queries this is the semi-classical one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). It uses the *punctured* oracle $H\setminus S$, which first measures whether its input lies in $S$, raises the flag $\mathrm{Find}$ if so, and then applies $H$.

**Switching lemma.** Let $H_L$ and $H_R$ be random functions that agree outside a random set $S$, and let $z$ be a random string, all with any joint distribution. Let $A(z)$ make $\delta$ sequential oracle queries and output a bit $o$. Suppose that, for every $i$, measuring the input of the $i$-th query in a run of $A^{H_R}(z)$ gives a point of $S$ with probability at most $\eta$. Put

```math
P_L=\Pr[o=1:A^{H_L}(z)],\qquad P_R=\Pr[o=1\wedge\neg\mathrm{Find}:A^{H_R\setminus S}(z)].
```

Then $P_L\le P_R+\delta\eta$ for a classical $A$, and $\sqrt{P_L}\le\sqrt{P_R}+\sqrt{4\delta(\delta+1)\eta}$ for a quantum $A$.

*Proof.* Two classical runs with the same randomness are identical up to the first query in $S$, so $P_L\le P_R+\Pr[\mathrm{Find}]$. A union bound in the run with $H_R$ gives $\Pr[\mathrm{Find}]\le\delta\eta$. In the quantum case, variant (4) of Ambainis, Hamburg and Unruh's Theorem 1 gives $\sqrt{P_L}\le\sqrt{P_R}+\sqrt{(\delta+1)\Pr[\mathrm{Find}]}$, and their Theorem 2 gives $\Pr[\mathrm{Find}]\le 4\delta\eta$. ∎

In each use below, $A$ is the adversary together with the challenger. The challenger reads all that it needs from $z$, which may hold whole function tables.

Sometimes a query must be answered from $z$ on some inputs and by the oracle on the rest. To do that in superposition, we add to every oracle's domain a dummy point, outside $S$ and with value 0. The challenger computes into a fresh register either the input or, where $z$ answers, the dummy point. It queries once, uncomputes the register, and adds the table's value where it applies. So each of the adversary's queries costs one query to the switched oracle. We will append two more, so $\delta\le Q+2$ throughout.

### Proof of Theorem 4

The first four steps let us sample the secrets, the labels and the signed paths uniformly, before the game begins. What is left is a plain search, which the fifth step bounds. Let $W_i$ be the probability of winning game $i$.

**Step 1 (seeds).** Two seeds coincide with probability at most $U^22^{-(\kappa+1)}$. Game 0 is the real game conditioned on distinct seeds, so $\mathrm{Adv}^{\mathrm{forge}}\le W_0+U^22^{-(\kappa+1)}$, and each seed is still uniform.

Let $S$ be the set of inputs of $K$ whose key is one of the seeds. Let $H_L=K$, and let $H_R$ be $K$ resampled on $S$. Let $z$ hold $F$, $G$ and the tables $K(sk,\cdot)$ indexed by device, without the seeds. The pair $(H_R,z)$ is independent of the seeds, so $\eta=U2^{-\kappa}$.

In the punctured run, the seeds and $H_R$ are independent of $z$, so an adversary $A_1$ can sample them and simulate $H_R\setminus S$ by itself. Game 1 is the game that $A_1$ plays, with at most $Q$ queries to $F$ and $G$. In it the functions $K_u$ are independent and uniform, since the triples are distinct. Then $P_L=W_0$ and $P_R\le W_1$.

**Step 2 (tokens).** Game 2 refuses every call with $ak'\ne ak_u$. Games 1 and 2 are identical until such a call carries $\tau'=K_u(\text{token},ak')$. Game 2 never reads this value, so each call matches it with probability $2^{-\kappa}$. Hence $W_1\le W_2+V2^{-\kappa}$, and only a forgery wins game 2.

Write $`R_{u,m}=K_u(\text{coin},ak_u,m)`$. These randomizers and the tokens $\tau_u$ are uniform and independent of everything else.

**Step 3 (labels).** We now choose the labels first, and make $F$ fit them. Game 3 samples all identifiers, instance secrets and labels independently and uniformly, and defines the honest points from them. It samples a uniform function $F_0$, and lets $F$ be $F_0$ overwritten by $\alpha_v\mapsto y_v$.

Let $\mathrm{Bad}$ be the event that two nodes of different keys have the same tweak and identifier, and also the same label or the same honest point. Game 3 is won only by a forgery without $\mathrm{Bad}$, so the order of overwriting at coinciding points does not affect $W_3$.

For a pair of keys, the identifiers agree with probability $2^{-\pi}$, and at most $N$ pairs of nodes share a tweak. For each such pair, the labels agree with probability $2^{-n}$ and the points with probability at most $2^{-k}$. Indeed, if either is an instance node, its secret is uniform, and if both are selector nodes, their blocks are independent uniform strings of $an\ge k$ bits. So $\Pr[\mathrm{Bad}]\le\beta$.

To couple games 2 and 3, process the nodes key by key, from the last layer up, drawing one fresh uniform value for each. Game 3 always uses it as the label. Game 2 uses it if the honest point is new, reuses the earlier value otherwise, and fills the rest of $F$ from $F_0$. This is lazy sampling of a uniform $F$. The two processes agree up to the first repeated point. Tweaks are distinct within a key, so a repeat involves two keys and implies $\mathrm{Bad}$ in game 3. Hence $W_2\le W_3+\beta$.

Equal public keys imply $\mathrm{Bad}$ at the roots. So if two public keys are equal, game 3 may stop at once with a loss, making only dummy queries. We do not otherwise condition on $\mathrm{Bad}$.

**Step 4 (randomizers).** The adversary chooses its messages adaptively, but it cannot tell where a message will lead until the device reveals the randomizer. This lets us sample the signed paths in advance.

Sample a uniform function $H$ with the domain and range of $G$, and for every pair $(u,m)$ a table $`T_{u,m}`$ of $2^{32}$ uniform values. Let $S$ be the set of points $`(R_{u,m},c,ak_u,m)`$ over all $u$, $m$ and $c$. They are distinct, because the public keys are. Let $G$ be $H$ overwritten on $S$ by the values $`T_{u,m}[c]`$. This $G$ is uniform and independent of the $`R_{u,m}`$.

The challenger signs from $z$, which holds $F$ and all secrets, labels, tokens, randomizers and tables. A pair $(u,m)$ is *listed* once a signing call for it passes the token check. A wrapper answers from $z$ the points of $S$ that belong to listed pairs, and sends all other points to the oracle. We append one classical query through the wrapper, at the forgery's point $`\xi_G=(R^{*},c^{*},ak_{u^{*}},m^{*})`$, and use its answer $`D^{*}`$ in verification. With the oracle $H_L=G$, this is game 3.

Take $H_R=H$. In the run with $H_R$, the value $`R_{u,m}`$ is read only after $(u,m)$ is listed, so it can be sampled then, or after the measurement. A measured input to the oracle lies in $S$ only if it has the form $(R,c,ak_u,m)$ with $(u,m)$ unlisted and $`R=R_{u,m}`$. It names just one pair, so $\eta=2^{-\rho}$. Game 4 is the punctured run with the flag ignored, so $P_L=W_3$ and $P_R\le W_4$.

The puncturing reads the randomizers but not the tables. So in game 4 the table $`T_{u,m}`$ is unread until $(u,m)$ is listed. If $m$ is the $i$-th listed message of $u$, where $i\le q$, we can therefore replace $`T_{u,m}`$ by a table $`Y_{u,i}`$ sampled in advance.

Let $`P_{u,i}`$ be the digit string of the first accepted entry of $`Y_{u,i}`$, or a fresh uniform string if there is none. Acceptance depends only on the first part of a value, so the $`P_{u,i}`$ are independent and uniform. They define $`\mathrm{Rev}_u`$, $`\mathrm{Cov}_u`$ and $p_u$ as in Section C. From here on, a node counts as opened if it is in $`\mathrm{Rev}_u`$, whether or not the adversary asks for all $q$ signatures.

**Step 5 (search).** We mark every point that would help a forger, and then switch to an oracle in which the marked points are gone.

Let $z_0$ hold all identifiers, labels, tokens, randomizers, tables $Y$ and strings $P$, and the secrets of the opened nodes. From $z_0$, an algorithm $A_2$ with the oracle $(F,H)$ runs $A_1$, the device, the wrapper and the puncturing measurement. After $\xi_G$ it appends a second classical query $\xi_F$. This is the point of the row $j$ that item 2 of Lemma 3 gives for $`\mathrm{Rev}_{u^{*}}`$, or the dummy point if there is no such row.

Give each point $\xi$ a *target set* $\Theta(\xi)$, determined by $z_0$.

- For an input of $H$ with the public key $ak_u$, it is $`\mathrm{Cov}_u`$.
- For an $F$-point, it holds the labels of all nodes with the tweak and identifier of $\xi$, at most $\mu$ values.
- Otherwise it is empty.

Independently for each point, sample a bit $b(\xi)$ that is 1 with probability equal to the density of $\Theta(\xi)$ in the range. Sample also a value $O_1(\xi)$ uniform in $\Theta(\xi)$ and a value $O_0(\xi)$ uniform outside it, taking an arbitrary value if the set is empty. The dummy point is left out, and keeps the value 0 in every oracle below. The function $`\xi\mapsto O_{b(\xi)}(\xi)`$ is uniform, and independent of $z_0$ and of all secrets.

Let $H_L$ be this function overwritten by $\alpha_v\mapsto y_v$, unopened nodes first. This is the oracle of game 4. Let $H_R$ be $O_0$ overwritten at the opened nodes only, in the same order. Let $S$ consist of the points with $b=1$ and the honest points of unopened nodes, minus the honest points of opened nodes. The two functions agree outside $S$.

Given $z_0$, the function $H_R$ is independent of the bits $b$ and of the unopened secrets, which are uniform on $X$. So a measured input of $H$ is in $S$ with probability at most $\max_up_u$. A measured $F$-point has $b=1$ with probability at most $\mu 2^{-n}$, and equals an unopened honest point with probability at most $\mu 2^{-k}$. Averaging over $z_0$ gives $\eta=\varepsilon_0$.

Let the output bit be 1 if $\xi_G$ or $\xi_F$ is sent to the oracle and lies in $S$. It is computed from a part of $z$ that is read only after the last query. A classical query in $S$ raises $\mathrm{Find}$, so $P_R=0$.

It remains to show that $W_4\le P_L$. Take a forgery without $\mathrm{Bad}$. The pair $`(u^{*},m^{*})`$ is unlisted, so $`D^{*}=H_L(\xi_G)`$. If $`D^{*}\in\mathrm{Cov}_{u^{*}}`$, then $b(\xi_G)=1$ and $\xi_G\in S$. Otherwise $`D^{*}`$ is accepted and its path leaves $`\mathrm{Rev}_{u^{*}}`$, so Lemma 3 gives a node $v$ with $F(\xi_F)=y_v$. Without $\mathrm{Bad}$ all honest points are distinct, and there are three cases.

- If $\xi_F=\alpha_v$, then $v$ is unopened, and $\xi_F\in S$.
- If $\xi_F$ were the honest point of another node $v'$, that node would belong to another key and have $`y_{v'}=y_v`$, which is $\mathrm{Bad}$.
- If $\xi_F$ is no honest point, then its value lies in $\Theta(\xi_F)$ without having been overwritten. This forces $b(\xi_F)=1$, and $\xi_F\in S$.

**Adding up.** For classical queries, the losses of the five steps add. For quantum queries we have

```math
\begin{aligned}\sqrt{W_0}&\le\sqrt{W_1}+\sqrt{CU2^{-\kappa}}, & \sqrt{W_1}&\le\sqrt{W_3}+\sqrt{\beta+V2^{-\kappa}},\\ \sqrt{W_3}&\le\sqrt{W_4}+\sqrt{C2^{-\rho}}, & \sqrt{W_4}&\le\sqrt{C\varepsilon_0}.\end{aligned}
```

Chaining these gives the second bound. ∎

**Subkeys.** The prototype derives three $\kappa$-bit subkeys per key, and uses each under its own tweaks. If we model these functions as random too, Step 1 applies a second time, to the subkeys. A query's tweak names one of the three families, so again $\eta=U2^{-\kappa}$. The seed term, $U2^{-\kappa}$ or $\sqrt{CU2^{-\kappa}}$, then appears twice, and $\beta$ grows by $3U^22^{-(\kappa+1)}$ to allow for equal subkeys.

Theorem 4 covers a signature that is verified outside a circuit. Inside a proof we need Theorem 5, and the steps above will serve again to evaluate its terms for random functions.

## F. Security without oracles

Now let $K$, $F$ and $G$ be fixed functions. The path lemma leaves a forger three ways to win: find a covered digest, find a second preimage of a label, or produce the true secret of an unopened node. We will assume that the first two are hard. The third seems to call for one-wayness as well, but it reduces to the second.

This is why secrets are longer than labels. In our format, about $2^{40}$ secrets typically give a node the same label, and until the node is opened, nothing that the forger sees depends on which of them the device holds. So a forger that finds a fitting secret has most likely found a different one, and that is a second preimage. Even with only two fitting secrets this happens half of the time, which is the factor 2 in Theorem 5.

The argument fails only where a single secret fits. For an instance node $v$, let

```math
\Gamma_v=\{x\in X:F(t_v,pid,x,B_v)=y_v\},
```

and call $v$ *lonely* if $|\Gamma_v|=1$. We cannot rule out lonely nodes for a fixed $F$. So we give them away, and count them as if they had been opened. They are so rare that this barely moves the cover bound (Proposition 6).

### The reduction

We use three properties of the functions. Let $\mathrm{Keys}(U)$ be the output of key generation for the $U$ keys, run with independent uniform identifiers and instance secrets.

- **Pseudorandomness.** $\mathrm{Adv}^{\mathrm{prf}}$ is the advantage in distinguishing $K(sk_i,\cdot)$, for $U$ uniform seeds, from independent random functions, with classical queries.
- **Second preimages on honest keys.** The adversary receives $\mathrm{Keys}(U)$, including all secrets. It wins with a node $v$ of a key $u$ and an $F$-point $\xi\ne\alpha_v$ that has tweak $t_v$, identifier $pid_u$ and $F(\xi)=y_v$. Its probability of winning is $\mathrm{Adv}^{\mathrm{spr}}$.
- **Cover resilience.** The adversary receives $\mathrm{Keys}(U)$, including all secrets. A classical oracle gives it a uniform randomizer $`R_{u,m}`$ for each new pair $(u,m)$, at most $q$ times per key. Each answer opens the path of the first accepted digest, as signing would, and selector nodes count as opened. The adversary wins with $(u,R,c,m)$ if $m$ was not queried for $u$, all public keys are distinct, $G(R,c,ak_u,m)$ is accepted, and every node of its path is opened or lonely. Its probability of winning is $\mathrm{Adv}^{\mathrm{cov}}$.

Apart from the lonely nodes, cover resilience is the analogue of the interleaved target subset resilience that [Bernstein et al.](https://eprint.iacr.org/2019/1086) assume for SPHINCS+.

**Theorem 5 (unforgeability with fixed functions).** For every classical or quantum adversary in $\mathrm{Forge}(U,V)$, there are reductions with

```math
\mathrm{Adv}^{\mathrm{forge}}\le\mathrm{Adv}^{\mathrm{prf}}+\mathrm{Adv}^{\mathrm{cov}}+2\,\mathrm{Adv}^{\mathrm{spr}}+V2^{-\kappa}+U^22^{-(\pi+k+1)}.
```

Each reduction runs the adversary once, and adds the work of at most $U$ key generations, with their extra values, and $V$ device calls.

For $U=2^{31}$ keys at the main parameters, each with its budget spent, this work is [about $2^{55.6}$ compressions](../../code/signing/walk-signatures/estimates.out) if the reduction stores the keys' labels and secrets, and $\mathrm{Keys}(U)$ takes $2^{58.7}$ bytes. So the three assumptions are needed against adversaries of about that size or more. The pseudorandomness game has many seeds. A hybrid argument gets it from the usual game with one seed, at the loss of a factor of the number of seeds, one for each device.

*Proof.* Replacing $K$ by random functions costs $\mathrm{Adv}^{\mathrm{prf}}$. Refusing every call with $ak'\ne ak_u$ costs $V2^{-\kappa}$, as in Step 2. The remaining game can be simulated exactly from $\mathrm{Keys}(U)$ and uniform tokens, extra values and randomizers.

Let $\mathrm{Eq}$ be the event that two public keys are equal. Call a node opened if it is a selector node or lies on a path signed by the end of the game. Without $\mathrm{Eq}$, a forgery whose path has only opened or lonely nodes wins the cover game. So let $E$ be the event of a forgery without $\mathrm{Eq}$ whose path has a node that is neither, and let $v$ be the first such node. We bound $\Pr[\mathrm{Eq}]+\Pr[E]$ with one second-preimage reduction, which knows all honest points.

*Equal keys.* On $\mathrm{Eq}$, the reduction takes two keys with the same public key, and so with the same identifier, nodes and tweaks. It looks for a node of least layer at which their honest points differ. That node is the root or a child of a node with equal blocks, so its two labels agree, and the second key's point is a second preimage for the first key. The search fails only if two keys agree in the identifier and in all secrets. Over all pairs, that has probability at most $U^22^{-(\pi+k+1)}$.

*Distinct keys.* Otherwise the reduction runs the adversary, and outputs the point of the first row of the forgery that differs from the honest point of its node. By item 1 of Lemma 3, it wins whenever there is such a row. Let $E'$ be the event that $E$ holds and there is such a row. Since $\mathrm{Eq}$ and $E'$ are disjoint, it suffices to show that $\Pr[E]\le 2\Pr[E']$.

Fix the identifiers, tokens, extra values and randomizers, and let $\omega$ be the uniform vector of instance secrets. A transcript $\theta$ lists the adversary's input, its calls, the answers and its output. The challenger is classical, and deterministic given $\omega$. So $\Pr[\theta\mid\omega]$ has one value for all $\omega$ that are consistent with $\theta$ and is 0 for the rest, even if the adversary is quantum. Hence, given $\theta$, the vector $\omega$ is uniform on the consistent set.

The labels in $\theta$ fix all blocks and all sets $`\Gamma_{v'}`$. By induction from the last layer, $\omega$ generates these labels exactly if $`x_{v'}\in\Gamma_{v'}`$ for every instance node $v'$, since the conditions at selector nodes do not involve $\omega$. The answers depend on $\omega$ only through the labels and the secrets of opened nodes, and $\theta$ fixes which nodes are opened. So the consistent set is a product, and given $\theta$, every unopened $`x_{v'}`$ is uniform on $`\Gamma_{v'}`$.

The transcript determines the event $E$, the node $v$ and the forged row at $v$. If $E$ holds and $E'$ fails, that row's point is $\alpha_v$, so $x_v$ equals the secret that the forger wrote there. This has probability at most $1/|\Gamma_v|\le 1/2$. So $\Pr[E'\mid\theta]\ge 1/2$ for every $\theta$ in $E$. ∎

The factor 2 is the argument that [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) make for XMSS-T, assuming that every image has at least two preimages (their equation 10). [Bernstein and Hülsing](https://eprint.iacr.org/2019/492) study when that holds, and what to assume when it does not. We apply the argument only to independent uniform secrets. So we avoid the step for hash chains, where Kudinov, Kiktenko and Fedorov found a flaw in the tight proof of SPHINCS+ that [Hülsing and Kudinov](https://eprint.iacr.org/2022/346) then repaired. We also need no assumption of one-wayness, undetectability or decisional second-preimage resistance.

The price is that a win in the cover game cannot be checked efficiently, since the challenger would have to recognize lonely nodes. The checkable game, which leaves them out, differs by at most the probability that some node of some key is lonely. For a random $F$, the other $2^k-1$ secrets miss a node's label independently, so that probability is at most $UN\exp(-(2^k-1)/2^n)$, which is negligible in our format. But for a fixed $F$, counting gives only $UN2^{n-k}$, and at the main parameters that already exceeds 1 for $U=2^{18}$.

### What to expect of a good hash

To put numbers on the last two assumptions, we evaluate each with the function that it concerns taken to be random. The quantities $\mu$, $\beta$ and $C$ are those of Section E.

**Proposition 6 (the assumptions for random functions).** Let $\lambda=2^{n-k}$ and $\ell'=\ell-w+1$, and let

```math
\bar{p}^{+}=(1+a\lambda)^{\ell'}\bar{p}+2^{-g}\lambda^{\ell'},
```

maximized over the list.

1. Let $F$ be random, and $G$ any function independent of it. With $Q$ queries to $F$, $\mathrm{Adv}^{\mathrm{spr}}$ is at most $`\beta+(Q+2)\,\mathbb{E}[\mu]2^{-n}`$ if they are classical, and $`\beta+C\,\mathbb{E}[\mu]2^{-n}`$ if they are quantum.
2. Let $F$ be any fixed function, and $G$ random. With $Q$ queries to $G$, $\mathrm{Adv}^{\mathrm{cov}}$ is at most $(Q+2)(2^{-\rho}+U\bar{p}^{+})$ if they are classical, and $C\big(2^{-\rho/2}+\sqrt{U\bar{p}^{+}}\big)^2$ if they are quantum. Once $`R_{u,m}`$ has been returned, classical queries of the form $`(R_{u,m},c,ak_u,m)`$ do not count toward $Q$.

*Proof.* For item 1, apply Step 3 and then Step 5, with every node treated as opened, $G$ placed in $z_0$, and the adversary's output appended as a query. A win without $\mathrm{Bad}$ is the last case of Step 5, and $\eta=\mathbb{E}[\mu]2^{-n}$.

For item 2, stop with a loss if two public keys are equal. Apply Step 4, where a pair is listed once it is queried, and answer the uncounted queries from $z$. Let $`\mathrm{Cov}_u^{+}`$ be the set of accepted digests whose path has only lonely nodes and nodes of $`\mathrm{Rev}_u`$, and let $p_u^{+}$ be its density. Apply Step 5 with all keys and secrets in $z_0$, with only $H$ switched, and with the target sets $`\mathrm{Cov}_u^{+}`$. Every opened node lies in $`\mathrm{Rev}_u`$, so a win has $`D^{*}\in\mathrm{Cov}_{u^{*}}^{+}`$, and $\eta\le\mathbb{E}[\max_up_u^{+}]\le\sum_u\mathbb{E}[p_u^{+}]$.

It remains to show that $\mathbb{E}[p_u^{+}]\le\bar{p}^{+}$. First, lonely nodes are rare for any $F$. The block $B_v$ depends only on $pid$ and the secrets of later layers. Given these, the secrets that would make $v$ lonely all give different labels, so they number at most $2^n$ out of $2^k$. Conditioning from the last layer up, any $e$ given instance nodes of one path are all lonely with probability at most $\lambda^e$. The strings $`P_{u,i}`$ are independent of the key, and so of this event.

Now fix $d$, and suppose that its path has only lonely nodes and nodes of $`\mathrm{Rev}_u`$. Then for some $`J\subseteq\{w,\ldots,\ell\}`$, every layer of $J$ is covered as in Corollary 2, and the nodes $`v_{h+j}(d)`$ of the other $\ell'-|J|$ layers are lonely. Let $r$ strings share the first $h$ digits of $d$. The empty $J$ contributes at most $\lambda^{\ell'}$, and is the only case if $r=0$. For $r\ge 1$, Theorem 1 and $f\ge 1/a$ bound the other cases by

```math
\sum_{J\ne\emptyset}\lambda^{\ell'-|J|}\,r\,a^{-w}f^{|J|-1}\le P(r)\sum_J(\lambda/f)^{\ell'-|J|}\le P(r)(1+a\lambda)^{\ell'}.
```

Their probability is also at most 1, and hence at most $(1+a\lambda)^{\ell'}\min(1,P(r))$. Average over $r$ and multiply by $2^{-g}$. ∎

At the main parameters, $`(1+a\lambda)^{\ell'}<1+2^{-31.5}`$, and $\lambda^{\ell'}=2^{-3520}$ is tiny beside $\bar{p}$. So $\bar{p}^{+}\le(1+2^{-31})\bar{p}$, and the lonely nodes cost almost nothing. With secrets only as long as labels, the bound would be vacuous.

The reductions of Theorem 5 add no counted queries, so we can put these bounds straight into it, as Section I does. Item 2 asks nothing of $F$ except that $G$ is independent of it. When both are BLAKE3 under different tags, that independence is part of what we assume in cover resilience.

### Why the targets are honest keys

Proofs for SPHINCS+ use a stronger game, in which the adversary chooses the targets (Definition 2 of Hülsing and Kudinov). It registers them with an oracle that hashes under a hidden parameter, sees the outputs, and is given the parameter only afterwards.

Our identifier would be that parameter, and it is too short to stay hidden. From one output, the adversary recovers it in $2^{64}$ trials. In about $2^{64}$ more it finds two inputs with the same label under a fresh tweak, and registers one as its target. So our $F$ has only about 65 bits of security in that game, or about 43 against quantum queries, which find such a pair in about $2^{128/3}$. A forger has no such freedom, because the device chooses every input in key generation, and that is what our game expresses.

## G. Use inside a proof

A valid signature says that the holder of a key approved a sighash. We keep the nullifiers out of the sighash, and also the *anchor*, the state of the chain against which a spend is proved, so that the host can prove a spend again without going back to the device. But if nothing in the sighash names the notes, one approval lets the host spend any notes of that key, to any outputs.

So the transaction carries a salted hash of the notes that it spends and creates. The device opens this hash before it signs, and the circuit opens it again.

### The construction

**Addresses and notes.** An address is a *payment key* $pk=\Phi(ak,aux,uw)$, which is $`\mathrm{cf}_{t''}(aux,ak\Vert uw)`$ cut to 256 bits, under a tweak of its own. For key $u$ and address index $`e<n_{\mathrm{adr}}`$, the input $aux$ is the extra value $`aux_{u,e}`$. The [*upgrade word*](../../conventions.md#terms) $uw$ is a 256-bit field reserved for a later change of signature scheme, which devices set to a public constant $uw_0$. A note's commitment is $cm=\mathrm{Com}(pk,o)$, where $o$ is the rest of its opening.

**The list commitment.** A *note list* $\Lambda$ consists of $`n_{\mathrm{in}}`$ spent commitments, $`n_{\mathrm{out}}`$ created commitments, and one payment key $`pk_{\mathrm{fee}}`$, which receives any change from the fee. Its commitment $ac=\Psi(\zeta,\Lambda)$ is a hash chain that starts from a 256-bit salt $\zeta$.

Cut the items of $\Lambda$ into $`\nu=\lceil(n_{\mathrm{in}}+n_{\mathrm{out}}+1)/2\rceil`$ blocks of two, padding the last with zeros, and set $\psi_0=\zeta$. Let $\psi_i$ be the first 256 bits of $\mathrm{cf}$ on the key $`\psi_{i-1}`$ and block $i$, under a tweak that names $`(i,n_{\mathrm{in}},n_{\mathrm{out}})`$. Then $`ac=\psi_{\nu}`$.

The tweak must name these three numbers injectively. Three fields of 14 bits fit in its address and cover the largest bundle. Our prototype gives $i$ and $`n_{\mathrm{out}}`$ only 10 bits each and checks no range, so its tweaks are injective only for $`n_{\mathrm{out}}<1024`$ and $\nu\le 1024$.

Walking the chain back turns a collision of $\Psi$ into two distinct triples of a tweak, a key and a block with the same 256-bit output. The host can choose the salt, and also $aux$ in a witness. So for both $\Psi$ and $\Phi$, we assume that $\mathrm{cf}$ resists collisions even when the attacker chooses its key.

The transaction's data $tx$ contains $ac$, the memo, the balance, a cap on the fee, and the expiry. The sighash is $m=\Sigma(tx)$, for a hash $\Sigma$.

**The relation.** A validator reads $ac$ from $tx$ and puts $(m,ac)$ in the statement. The circuit checks three things.

1. The witness contains $(\zeta,\Lambda)$ with $ac=\Psi(\zeta,\Lambda)$.
2. The notes spent and created are exactly those of $\Lambda$, apart from at most one more created note, whose payment key is $`pk_{\mathrm{fee}}`$.
3. For every spent $cm$, the witness contains $(o,ak,aux,uw,\sigma)$ with $cm=\mathrm{Com}(\Phi(ak,aux,uw),o)$ and $\mathrm{Vf}(ak,m,\sigma)=1$. Notes with the same $ak$ share one signature check.

**The device.** A signing call for key $u$ carries $tx$, $\zeta$ and the openings of all the notes. The device recomputes $\Lambda$, and refuses unless $\Psi(\zeta,\Lambda)$ is the $ac$ in $tx$. It displays the payment for approval and runs $\mathrm{Sign}$ on $\Sigma(tx)$. We then say that the pair $(tx,\Lambda)$ is *submitted* for $u$. Three rules govern the display.

1. The device displays an address of its own only after $\mathrm{Show}$ accepts some $(u',ak',\tau')$. The address is then $`\Phi(ak',aux_{u',e},uw_0)`$, with $`e<n_{\mathrm{adr}}`$.
2. It treats an output, or $`pk_{\mathrm{fee}}`$, as change only if it is such an address and the index of $u'$ is that of $u$ or the next. Anything else is displayed as a payee.
3. It counts every spent note as the user's own. This is because the signature authorizes every note of the key in $\Lambda$, and a payment key does not show whose it is.

The calls to $\mathrm{Show}$ in these rules count toward $V$.

### Spend authority

**The game.** The adversary has the input of $\mathrm{Forge}(U,V)$ and makes the calls above, with at most $q$ distinct $tx$ submitted per key. It may register a triple $(u,e,o)$, which makes $`\mathrm{Com}(\Phi(ak_u,aux_{u,e},uw_0),o)`$ a *note of key $u$*. At the end it outputs $`tx^{*}`$ and a proof for the statement $`(m^{*},ac^{*})`$, where $`m^{*}=\Sigma(tx^{*})`$ and $`ac^{*}`$ is read from $`tx^{*}`$. An extractor then computes a witness from the adversary's view, with no further call to a device.

The *extraction error* $\chi$ is the probability, in this game, that the proof is accepted and the witness is invalid. *Theft* is the event that the proof is accepted and either the witness is invalid, or its list $`\Lambda^{*}`$ spends a note of a key $u$ for which $`(tx^{*},\Lambda^{*})`$ was never submitted.

**Proposition 7 (spend authority).** We have

```math
\Pr[\mathrm{theft}]\le\chi+\mathrm{Adv}^{\mathrm{cr}}+\mathrm{Adv}^{\mathrm{forge}},
```

for reductions that run the adversary and the extractor. Here $\mathrm{Adv}^{\mathrm{cr}}$ is the probability of finding a collision of $\mathrm{Com}$, $\Phi$, $\Psi$ or $\Sigma$.

*Proof.* The adversary holds the witness of every honest spend, so it can make all honest proofs itself, and we have none to simulate. The reduction makes the device's added checks from the extra values and $\mathrm{Show}$, and forwards $\Sigma(tx)$ to $\mathrm{Sign}$ only for submitted pairs. It runs the adversary and the extractor.

Suppose that the witness is valid and spends a note of key $u$ under the public key $ak'$, and that $`(tx^{*},\Lambda^{*})`$ was not submitted for $u$. If $ak'\ne ak_u$, the note's two openings give a collision of $\mathrm{Com}$ or $\Phi$. Otherwise $`\mathrm{Vf}(ak_u,m^{*},\sigma)=1`$, which is a forgery unless $`m^{*}`$ was forwarded for $u$. If it was, then $`m^{*}=\Sigma(tx)`$ for a submitted pair $`(tx,\Lambda)\ne(tx^{*},\Lambda^{*})`$. If $`tx\ne tx^{*}`$, we have a collision of $\Sigma$. If $`tx=tx^{*}`$, then two different lists open $`ac^{*}`$, and we have a collision of $\Psi$. ∎

Since $F$ and $G$ are in the circuit, $\mathrm{Adv}^{\mathrm{forge}}$ must be bounded by Theorem 5. We follow [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) in joining a signature proved without oracles to an extractor, and we need no simulation extractability. The host chooses both sides of a collision of $\Sigma$ or $\Psi$, so they are only as strong as the generic cost of a collision in 256 bits.

That $\chi$ is small is an assumption. The prover here can call a signer, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that in the standard model, knowledge soundness need not survive this. They also show that it does survive for [Micali](https://doi.org/10.1137/s0097539795284959)'s hash-based proofs with a random oracle. We conjecture the same for any single hash-based proof with a straight-line extractor, because the device never queries the proof's oracle. We have no such argument under [recursion](../../07-recursion.md), where the pair $(m,ac)$ must also be carried through every merge of proofs.

The game ends with one proof. If a classical adversary ends with $T$ of them, the reductions run the extractor on each and pick a witness that shows theft, so $\chi$ becomes at most $T\chi$ and the other two terms appear once. A quantum adversary has no view to hand over. The extractor can then answer the queries to the proof's oracle itself, as in Definition 12 of Drake et al., and the reductions run that simulation too. When that oracle is random, Theorem 2 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) has such an extractor, and its bound covers all the adversary's proofs at once.

The notes of an approved list are the ones that the user saw, since any other opening would be a collision of $\mathrm{Com}$. Two jobs are left to the rest of the protocol. Replaying a submitted pair would spend the same notes again, which the nullifiers must prevent. And the value of the change from the fee is a matter for the balance check.

### Recovery and privacy

A host that cannot steal might still try to lose the user's money, by sending change to an address that will never be found again. The bounds on the indices keep every such address within reach of the seed. The salt keeps $ac$ from telling observers which notes it names.

**Proposition 8 (recovery and hiding).**

1. Except with probability $\mathrm{Adv}^{\mathrm{forge}}$, every address that a device displays as its own or treats as change is one of $`n_{\mathrm{key}}n_{\mathrm{set}}n_{\mathrm{adr}}`$ values. They can be computed from its seed with $`n_{\mathrm{key}}n_{\mathrm{set}}`$ key generations, and one evaluation each of $K$ and $\Phi$ per value.
2. Let $\zeta$ be uniform and used nowhere else, and let the adversary choose $\Lambda$. Its advantage in distinguishing $\Psi(\zeta,\Lambda)$ from a uniform string is at most $\nu$ times the advantage in doing so for one 256-bit output of $\mathrm{cf}$, under a uniform key and at a chosen tweak and block.

*Proof.* In item 1, the address is $`\Phi(ak',aux_{u',e},uw_0)`$, with bounded indices and a listed parameter set. Either $`ak'=ak_{u'}`$, or $\mathrm{Show}$ accepted a foreign key, which wins $\mathrm{Forge}$.

For item 2, let hybrid $i$ replace $\psi_i$ by a uniform string and continue the chain from there. Hybrid 0 is real and hybrid $\nu$ is uniform. Hybrids $i-1$ and $i$ differ in one output of $\mathrm{cf}$ under the uniform key $`\psi_{i-1}`$. ∎

Item 1 recovers keys only. The host can still withhold the opening $o$ of a change note, unless the device checks that $tx$ carries its encryption, and we have not modeled that check.

Item 2 is computational, and hides nothing from the host, which knows the salt. To make spends unlinkable on chain, the proof must also be zero-knowledge, and padded so that its shape does not show the number of distinct keys. We have not proved that composition. A prover to whom the host delegates sees the salt and $ak$. It can link the spends that it proves, and it keeps a 128-bit label to attack for as long as the key has notes.

## H. Rules that cannot be dropped

It may seem harmless to let the host choose a few more things, since the device still holds every secret. Here are four attacks on our scheme that this would allow.

**Proposition 9 (four necessary rules).** Let $G$ be random. Each of the first three changes below allows forgery, and the fourth defeats recovery from the seed.

1. The prover chooses the number of rows, and $h\ge 1$.
2. The host chooses the randomizer $R$, or there is none.
3. The host chooses the parameter set that receives funds.
4. The key index is unbounded.

*Proof.* (1) A verifier of at most $h$ rows checks only selector nodes, which have no secrets. A forgery costs $2^g$ digests and needs no signature.

(2) The host holds the honest row of every opened node, so a covered digest is all that it needs. It fixes an accepted digest for the message that it wants to forge, and then collects the $\ell+1$ instance nodes of that path one by one. For each, it varies $R$, or a harmless message, until the path to be signed passes through the node. A path does so with probability at least $a^{-h-w}$, and costs $2^g$ digests on average. At the main parameters, that is $2^{28}$ digests per node and at most 92 approvals.

With more work, the host needs far fewer. Matching the instance and 20 consecutive digits costs $2^{60}$ digests and opens 17 nodes at once, or 21 at the start of the instance. Then six approvals suffice.

(3) The host picks $(h,w,g)=(0,1,0)$. The layers are then covered independently, so $\mathbb{E}[p]=(1-(3/4)^r)^{95}$ after $r$ signatures. That leaves about 52, 27 and 14 bits after four, six and eight signatures.

(4) The host has a key generated at a random 64-bit index. It holds the token, so $\mathrm{Show}$ accepts the key, and the device displays its addresses as the user's own. Payments arrive there, change from them stays at that index or the next, and the host withholds the index. It has forged nothing, but the owner must now search for the index, at one key generation per guess. ∎

Our proofs also use that $R$ is fixed by the key and the message, that the device checks its public key, and that each parameter set has its own secrets. Faults and side channels are outside the model. A fault that lets the host fix our signer's digest would open the way to the second attack.

## I. Parameters and costs

### Work and size

At the main parameters, $\ell=91$, and an instance has $1+4+16+64+88\cdot 256=22{,}613$ nodes. Their secrets take another 7,599 compressions, at three secrets to each and rounded up in each layer, so an instance costs 30,212 compressions. A key has 256 instances and 85 selector nodes, which makes $N=5{,}789{,}013$.

Key generation computes them all, and spends three more compressions on the subkeys and the token. That is $256\cdot 30{,}212+85+3=7{,}734{,}360$ in total.

Signing recomputes one instance and tries 4,096 digests on average. It spends four compressions on the subkeys, the token and the randomizer. For two spends and two outputs, our prototype spends 18 more on a one-block sighash and the checks of Section G. The expected total is 34,330. A host that caches all the labels can cut this to about 4,200, but the device must first send it 93 MB in place of 4 kB.

A signature has $32+92\cdot 21+95\cdot 48=6{,}524$ bytes: the randomizer and counter, the secrets, and three labels from each block but the last. The fourth label is on the path, so the verifier can compute it. The device sends 6,332 of these bytes, and the host adds the selector's.

On one core of an Intel Xeon Platinum 8488C, the prototype [takes](../../code/signing/walk-signatures/spend_times.out) 0.75 s to generate a key, 3.4 ms to sign, grinding included, and 10 µs to verify.

For a Cortex-M4, we estimate 1,750 cycles per node, secret included, and 1,200 for any other compression. These come from [emulated cycle counts](../../code/shared/blake3-proof/walk/device/cycles.out), scaled up so that our SHA-256 takes the 3,000 cycles that [Saarinen](https://eprint.iacr.org/2024/367) reports. They leave out wait states and masking. Signing then takes 45 million cycles, and key generation 10 billion. A lost cache costs one key generation. Restoring from the seed costs one for each index scanned, or 160 billion cycles for all 16, and listing each key's $2^{20}$ addresses adds 27% to the compressions.

### The budget

The cover table gives $-\log_2\bar{p}$ for one key, [computed in exact rationals](../../code/signing/walk-signatures/cover_bound.py) and rounded down. Its first set is the main one. The next two trade the budget against the size of the key, and the last two are for the wider labels at the end of this section.

| $(a,h,w,L,g)$ | $\log_2N$ | Budget $q$ | Cover bound, bits |
| --- | --- | --- | --- |
| (4, 4, 4, 96, 12) | 22.5 | $2^{12}$ | 159.0 |
| (4, 2, 4, 96, 12) | 18.5 | $2^{8}$ | 163.0 |
| (4, 6, 4, 96, 12) | 26.4 | $2^{16}$ | 155.9 |
| (3, 6, 5, 184, 0) | 24.9 | $2^{12}$ | 256.2 |
| (3, 5, 6, 192, 0) | 24.9 | $2^{12}$ | 275.9 |

Only distinct messages count against the budget. Every answer is a deterministic function of the seed and the input, so a repeated message opens nothing new, even on a cloned or restored device. But the device cannot tell when the budget is spent, so it matters what happens afterwards. Here is the bound for the main parameters, beside [a simulation](../../code/signing/walk-signatures/simulate.out) that estimates $\mathbb{E}[p]$ by counting the covered paths in sampled instances.

| Signatures | $2^{12}$ | $2^{13}$ | $2^{14}$ | $2^{15}$ | $2^{16}$ |
| --- | --- | --- | --- | --- | --- |
| Cover bound, bits | 159.0 | 136.3 | 103.2 | 58.3 | 12.8 |
| Simulated, bits | 163.0 | 144.6 | 119.3 | 88.1 | 55.1 |

At sixteen times its budget, forging our signature becomes practical. SPHINCS+ is far more forgiving: [Kölbl and Philipoom](https://eprint.iacr.org/2022/1725) find that most of their 192- and 256-bit sets for $2^{20}$ signatures still have over 100 bits after $2^{30}$.

Eventually almost every node is opened. A given node escapes $q$ signatures with probability at most $(1-2^{-16})^q$. For $q\ge 2^{20}$, a union bound over a path's 92 instance nodes gives $\mathbb{E}[p]\ge 2^{-12}(1-2^{-16})$, so only the grinding bits remain.

There are two simple ways to sign more. A seed has 16 keys, and so $2^{16}$ signatures, if funds move to the next key in time and old addresses stop receiving. Or a key can have more instances, under the same theorems and the same circuit. With $h=8$ the bound is 152.9 bits after $2^{20}$ signatures. But the host's cache grows to 1 MB, and key generation to 1.9 billion compressions, which we estimate at 2,500 billion cycles on the device.

### Sketch: a hypertree

A hypertree, as in SPHINCS+, would stop key generation from growing in proportion to the budget. Take layers of four-child trees whose leaves are the one-time walks of Section C. Each walk signs the root of a tree below it, and those in the lowest layer sign the root of an instance. Key generation builds only the top tree. Signing rebuilds one walk of the top tree, one tree in each lower layer, and one instance.

A one-time walk costs 386 compressions to generate, besides its subkey. The verifier makes one hash call for each level of a tree, 65 for each one-time walk, and 93 for the instance and the digest. We keep instances of the present size with 16 signatures each on average, so the cover bound stays at about 159 bits per key. That gives [these estimates](../../code/signing/walk-signatures/estimates.py).

| Budget | Tree heights, from the top | Hash calls to verify | Compressions to generate a key | Compressions to sign |
| --- | --- | --- | --- | --- |
| $2^{20}$ | 8 | 166 | 25 million | 35,000 |
| $2^{30}$ | 7, 3, 3 | 301 | 6.3 million | 84,000 |
| $2^{64}$ | 8, 4, 4, 4, 4, 3, 3 | 578 | 25 million | 480,000 |

Our theorems do not cover this construction, and it needs longer addresses in its tweaks. It would also expose our signer to the fault attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102), in which faults make a one-time key sign several roots, until a forger can graft on a tree of its own. [Ladder hypertree signatures](ladder-hypertree-signatures.md) work out a hypertree over walks, with a different layout.

### Many keys

Suppose that the adversary sees $U$ keys at the main parameters, each with its budget spent, and model the hashes as random functions throughout. Our classical bounds then come to an error per query plus a constant term. [We compute them](../../code/signing/walk-signatures/estimates.py) from $\bar{p}\le 2^{-159}$, leaving out $V2^{-256}$ and, in Theorem 5, the term $\mathrm{Adv}^{\mathrm{prf}}$.

| Bound | $U$ | Error per query | Constant term | Quantum queries at which the bound reaches 1 |
| --- | --- | --- | --- | --- |
| Theorem 4 | $2^{20}$ | $1.001\cdot 2^{-128}$ | $2^{-130.5}$ | $2^{62.9}$ |
| Theorem 4 | $2^{31}$ | $2.13\cdot 2^{-128}$ | $2^{-108.5}$ | $2^{62.4}$ |
| Theorem 5 with Proposition 6 | $2^{20}$ | $2.001\cdot 2^{-128}$ | $2^{-129.5}$ | $2^{62.4}$ |
| Theorem 5 with Proposition 6 | $2^{31}$ | $3.26\cdot 2^{-128}$ | $2^{-107.5}$ | $2^{62.1}$ |

For a random $K$, Step 1 of Section E bounds $\mathrm{Adv}^{\mathrm{prf}}$ by $QU2^{-256}+U^22^{-257}$ for $Q$ classical queries to $K$. For quantum ones, Ambainis, Hamburg and Unruh's Theorem 3 gives $2Q\sqrt{U2^{-256}}+U^22^{-257}$. Subkeys double the terms in $Q$ and add $3U^22^{-257}$, so at $U=2^{31}$ the quantum one is [about $Q2^{-110.5}$](../../code/signing/walk-signatures/estimates.out). It exceeds the other terms of Theorem 5 from about $2^3$ to $2^{14}$ quantum queries, but it is below $2^{-48}$ at $2^{62.1}$, so the last column stands.

At $2^{20}$ keys, nearly all of the error comes from the 128-bit labels. At $2^{31}$ the cover term $U\bar{p}$ has just caught up with them.

That union bound is loose, since the adversary can do no better than attack the weakest key. In [a simulation](../../code/signing/walk-signatures/simulate.out), the weakest of $2^{16}$ keys has 154 bits against the mean's 163, a loss of 9 bits where the union bound charges 16. The second moment proves part of this gain. Lemma 2 of [the quantum analysis of hash-based signers](device-authority-quantum.md) gives 137 bits for $2^{30}$ keys, where the union bound gives 129.

### Other hash-based signatures

To compare like with like, we searched for the fewest hash calls with which each scheme reaches a cover probability of $2^{-128}$ after $2^{12}$ signatures under one key, not counting the digest. Each scheme gets the same limit on the nodes $N$ of a key. The baselines use their standard cover formulas, may spend $2^{15}$ hashes on signing, and may fit five labels into a compression, where a walk uses four.

[FORS](https://eprint.iacr.org/2019/1086) opens one leaf in each of several trees, and we put many instances of it under a Merkle tree. In our *chained* form of it, the hash of a leaf also takes in the four top labels of the next tree, which saves one call per tree. PORS opens several leaves of a single tree, and [Abri and Katz's forced pruning](https://eprint.iacr.org/2025/2069) grinds until their paths share many nodes.

| Scheme | $N\le 2^{22.3}$, $g=0$ | $N\le 2^{22.3}$, $g=12$ | $N\le 2^{26.3}$, $g=0$ | $N\le 2^{26.3}$, $g=12$ |
| --- | --- | --- | --- | --- |
| Walk, with $w=4$ and $h=4$ or $6$ | 84 | 77 | 72 | 66 |
| Chained FORS | 121 | 109 | 79 | 71 |
| FORS | 156 | 135 | 101 | 90 |
| PORS with forced pruning | 127 | 112 | 79 | 71 |

PORS may spend $2^{12}$ tries on pruning in every column, and the columns with $g=12$ credit those tries as 12 bits of security. The baselines' figures are the best that our searches found ([FORS](../../code/signing/walk-signatures/row_search.py), [PORS](../../code/signing/walk-signatures/baselines.py)), and need not be optimal. The walk saves about 30% over the best of them with the smaller keys, and 7–9% with the larger.

Parameter sets tuned for size, and for far larger budgets, naturally take more. [Kudinov and Nick](https://eprint.iacr.org/2025/2203) count 2,387 SHA-256 compressions on average to verify SLH-DSA-128s, and 752 for a variant with a budget of $2^{20}$. A fixed circuit must pay for the worst case, which [Setty](https://eprint.iacr.org/2026/1656) puts at about 4,000 for SLH-DSA-128s.

As a one-time signature, the walk is a plain instance of Bleichenbacher and Maurer's framework, and its merit is its fixed wiring. It takes 65 calls and 257 nodes for 128 bits. By [our count](../../code/signing/walk-signatures/row_search.out), hash chains with the hypercube encoding of [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) take 71 calls. Bleichenbacher and Maurer's trees do better than either. There the message picks one of the subtrees of a fixed size that contain the root, and the signer opens all its nodes. The same program counts 52 calls in a four-child tree of 1,365 nodes, or 45 in a five-child tree of 3,906.

Merging layers with fresh secrets also have a precedent, in the same authors' one-time "best known graph". [Zhang, Cui and Yu](https://eprint.iacr.org/2023/850) describe that graph in their Section 4.3, and point out a flaw in a later encoding for it with a checksum: in a small case, one signature gives a forgery on another message. A walk needs no checksum, since its paths have one node in each layer, and so none contains another.

Even under reuse, a single path may not be the best thing to open. We [simulated](../../code/signing/walk-signatures/simulate.out) opening two nodes in each layer of a folded graph, at $q=2^{12}$ and $g=12$. That reaches 128 bits in 73 calls at $h=4$ and 60 at $h=6$, where the simulated walk needs 75 and 66. It needs wider multiplexers in the circuit, and we have no cover bound for it.

### In a circuit

Our [test circuit](../../code/signing/walk-signatures/spend/src/main.rs) is the relation of Section G for two spends and two outputs, in [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). It has no part for membership, nullifiers, balance or change from the fee. Beside its 97 hash calls, the signature check takes 385 products in the field of $2^{192}$ elements, 100 ANDs of 64-bit words, 295 linear constraints and 293 auxiliary words.

Two more calls for $\Phi$ and three for $\Psi$ bring authorization to 102 calls, or 199 if the number of keys is padded to two. The circuit has 108 in all, with four note commitments, a hash of the statement, and the one call that gives the proof zero knowledge. We proved it in two sizes of wallet proof, both with a round-by-round soundness error of at most $2^{-128}$. The [counts](../../code/signing/walk-signatures/spend.out) and [times](../../code/signing/walk-signatures/spend_times.out) are for 21 proofs, on one core of the Xeon 8488C.

| Room for | Share taken by authorization | Longest proof seen | Proving, mean | Verifying, fastest run | Verifier's hash calls |
| --- | --- | --- | --- | --- | --- |
| 1,983 calls | 5.1% | 89 kB | 0.14 s | 2.7 ms | 1,466 |
| 831 calls | 12.3% | 69 kB | 0.16 s | 2.2 ms | 1,143 |

The verifier's count depends on the size of the wallet proof and not on the circuit inside it. So as long as the whole statement still fits, the signature adds nothing to the cost of verifying that proof recursively.

For comparison, [Tachyon](../../03-keys.md) puts a 32-byte key and a 64-byte signature on chain for each action. The signature has no budget and is checked outside the circuit, and the circuit spends one scalar multiplication on tying the rerandomized key to the note. Tachyon's Schnorr signatures are also linear, which lets several devices share a key. [Threshold walk signatures](threshold-walk-signatures.md) take up that job for walks.

### Wider labels

What would an error near $2^{-256}$ per query cost? The theorems hold for $a=3$, $n=256$, $k=272$ and $\rho\ge 288$. Three such labels and a secret no longer fit in one BLAKE3 compression, but they do fit in one block of SHAKE256, if the tag and the identifier go in a prefix block. That leaves 40 bits for the tweak, enough for the layer and 16 digits. Secrets are now only 16 bits longer than labels, yet the factor $(1+a\lambda)^{\ell'}$ for lonely nodes costs just 0.012 bits.

Here are [our estimates](../../code/signing/walk-signatures/estimates.py) for the last two sets of the cover table, for one key with $q=2^{12}$. The bounds again model the hashes as random functions. We count 1.25 permutations per node, at the 12,000 cycles that Saarinen reports, and leave out the cost of mapping a digest to unbiased ternary digits.

| | (3, 6, 5, 184, 0) | (3, 5, 6, 192, 0) |
| --- | --- | --- |
| Permutations to verify, with three for the prefix and the digest | 187 | 195 |
| Signature | 18 kB | 19 kB |
| Device's memory | 7.8 kB | 23 kB |
| Cycles to sign | 0.63 billion | 2.0 billion |
| Cycles to generate a key | 460 billion | 480 billion |
| Error per query, by Theorem 5 with Proposition 6, without $\mathrm{Adv}^{\mathrm{prf}}$ | $2^{-254.4}$ | $2^{-254.9}$ |
| Quantum queries at which Theorem 4's bound reaches 1 | $2^{125.7}$ | $2^{125.9}$ |

The witness is 6.2 to 6.4 times as large as that of our 97 calls. It would fill about 10% of [a proof for 1,983 SHAKE256 permutations](../zero-knowledge/hiding-binary-iop.md), which [takes](../../code/zero-knowledge/hiding-binary-iop/hashes.out) 0.82 s and has 289 kB at a round error of $2^{-256}$.

The second set keeps $U\bar{p}\le 2^{-256}$ for up to $2^{19}$ keys. But other values must then grow too. A 256-bit seed adds $U2^{-256}$ per query, or twice that with subkeys. And the sighash, $pk$, $cm$ and $ac$ must resist collisions, so they need the 384 bits of [our profile P2](../../conventions.md#security-bounds).

## J. Lean and code

[The Lean files](../../lean/signing/walk-signatures/) prove the cover bound. `cover_bound_subset` is Theorem 1 for every set $J$ of layers that it allows, `cover_bound_all` is the bound $P(r)$, and `cover_bound_instances` gives Corollary 2 without the factor $2^{-g}$. At the main parameters, `main_covered` is the bound $2^{-159}$ on the expected fraction of covered digests after $2^{12}$ signatures, and `main_worn` shows that a path is covered with probability at least $1-2^{-16}$ after $2^{20}$ signatures.

They also prove Theorem 5 for classical adversaries and one parameter set, from the point where $K$ has been replaced by random functions and calls with foreign keys are refused (`Scheme.forge_le`). The three games and both reductions are written out, for any $F$ and $G$, and each reduction runs the forger at most once (`toCover`, `toFinder`). The first two steps, with their terms $\mathrm{Adv}^{\mathrm{prf}}$ and $V2^{-\kappa}$, and the quantum case are proved on paper. So are Theorem 4 and the propositions. The encoding is outside the model, where a node's name is its tweak.

Further statements test the definitions from the other side. If the digest depends on the message alone and the paths of two messages cover that of a third, their signatures give a forgery, as in an example at the main parameters (`Scheme.main_splice`). The factor 2 is needed for these two reductions (`Scheme.factor_two`), and the path lemma fails for a verifier that skips the check of any one row (`check_needed`).

[The code](../../code/signing/walk-signatures/) has the scripts of Section I and the test circuit, with the firmware rules. [A prototype of the signature](../../code/shared/blake3-proof/walk/) at $a=4$ sits beside the BLAKE3 proof code. Its signer takes any key index, and only the firmware beside the test circuit enforces the bound. The prototype has no display logic and is not constant-time. As a check on the cover bound, we also [forged against six toy parameter sets](../../code/shared/blake3-proof/walk/costs.out) by splicing opened paths, and each rate of success stayed within the bound.
