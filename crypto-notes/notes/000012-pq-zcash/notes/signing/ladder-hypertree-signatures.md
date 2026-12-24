# Ladder hypertrees: a stateless signature verified in 640 hash calls

A *device*, such as a hardware wallet, holds a seed and signs the payments that its user approves. An untrusted computer, the *host*, makes the zero-knowledge proofs. In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, the device makes elliptic-curve signatures, which are checked outside the proof ([Chapter 4](../../04-signing.md)). Here it makes a hash-based signature, which the host hides in the witness of its proof. The signature's bytes then never reach the chain, and the cost to reduce is the number of *hash calls*, or compressions, that the circuit spends on checking it. How few can there be, if the device keeps no state and may sign $2^{64}$ messages?

Our main parameter set takes 640. [Setty](https://eprint.iacr.org/2026/1656) counts about 4,000 compressions of SHA-256 in a circuit for SLH-DSA-128s, and we compute about 1,040 calls for the parts of SPHINCS+C when they are tuned for the same signing and setup work as ours (Section J). We keep the overall shape of those schemes. Most of the gain comes from replacing their hash chains with a one-time signature that we call a *ladder*.

## The idea

### Two bits for every call

A step along a hash chain hashes one 128-bit value, although a BLAKE3 call has room for several. A ladder uses that room. Each of its *nodes* hashes a secret together with a *block* of four 128-bit values, and the result is the node's *label*.

Here is a ladder that signs four bits. It has two layers of four nodes, under a root that has no secret. Every node's block lists the four labels of the layer below, and the root's label is the public key.

~~~text
root              r              block: the labels of a0, a1, a2, a3
layer 1    a0   a1  [a2]  a3     block: the labels of b0, b1, b2, b3
layer 2   [b0]  b1   b2   b3     block: a constant
~~~

A message is two digits, each from 0 to 3. To sign (2, 0), show the root's block and *open* the two bracketed nodes, by revealing the secret and block of each. What a signature shows of one node is a *row*. The verifier hashes each row once, and checks that the result sits at the right place in the row above, or, for the root, is the public key.

Any other message differs in some digit, and so needs a node that is still closed. There is no checksum to add, and every layer signs two more bits for one more call.

### More bits, with a code

A block has room for only four labels, which seems to hold each layer to four nodes. Opening two nodes of a layer does not help, because they carry the same block.

So give them different blocks. Let the next layer have eight nodes, whose labels fill two blocks. Read those blocks as vectors over a field, draw the line through them, and give each node above its own point on the line as its block. Any two opened nodes now determine the line, and with it all eight labels.

This is a Reed–Solomon code, and it extends. With a cubic in place of the line, any four opened nodes vouch for a layer of sixteen. The message picks four of those sixteen, which vouch for the next sixteen, and so on. There are 1,820 ways to pick, so each call signs 2.7 bits. At 128-bit security a signature from this *coded ladder* has 48 rows, against 60 without the code. The signer gains too, since the whole ladder has 177 nodes, against 237.

### From one signature to $2^{64}$

As in [SPHINCS+](https://eprint.iacr.org/2019/1086), by Bernstein et al., we gather the one-time keys into Merkle trees and stack the trees into a *hypertree*. Each ladder signs the topmost node of one tree on the level below, which we call that tree's *head*. Everything is derived from the seed, so a ladder signs the same head whenever it is used, and the device has nothing to remember.

The head's own hash output chooses the *pattern*, the set of ladder nodes to open, so no call is spent on hashing it again. A head has a counter in place of a secret, and the signer tries counters until the output spells a valid pattern. One output in 752 does. A forger has to pass the same test, which is how the coded ladder's $2^{119}$ or so patterns give 128 bits of security.

Eleven levels of trees lead to $2^{60}$ *few-time* keys, which sign the messages. A randomized hash of the message, its *digest*, picks the key, so $2^{64}$ messages use each one 16 times on average. The few-time keys are [walks](walk-signatures.md): graphs up to 256 nodes wide, in which each node lists the labels of four successors and the digest picks one path to open. A digest is *covered* if earlier signatures happen to have opened every node on its path, and the walk is made long enough for that to be rare.

## What we prove

With ideal hash functions, each classical query gives a forger about the same probability of success as a guess at one label, even when a forgery under any of a billion keys will do.

**Theorem (unforgeability of the main set).** Model the two hash functions, and the function that derives secrets from the seed, as random oracles. Take $2^{30}$ keys of the main set, with up to $2^{64}$ messages each. Let an attacker make $V\le 2^{128}$ of the device calls of Section A, which give it signatures, the public data of nodes, and the seeds of devices other than its victim's. If it makes $Q$ classical oracle queries, counting those of the self-test that the device runs on a public seed (the fingerprint of Section B), then it forges with probability

```math
\mathrm{Adv}^{\mathrm{forge}}\le 1.006\,(Q+3)\,2^{-128}+\min\big(2^{-80.8},(V+1)2^{-133.9}\big).
```

This is Theorem 6, evaluated for the main set. The second term pays for two keys that happen to share an 88-bit identifier. It can be far above $2^{-128}$, but it does not grow with $Q$. The bound also holds when the secrets come from a cascade of 256-bit subkeys in which every call names its subkey's place in the key and, for all but at most four subkeys, the identifier, as in our signer (Section E). Theorem 6 also covers quantum queries, with a bound that stays below 1 up to $Q=2^{62.9}$.

A circuit has to compute real hash functions, so use inside a proof needs a statement without oracles. Theorem 7 gives one, for an attacker that corrupts no device. Allowing corruption multiplies its bound by the number of devices. The theorem rests on a pseudorandom function and on three properties that are specific to this scheme. We assume them of BLAKE3, and one of them cannot be tested efficiently. For random functions the terms of those three come to $2.22\cdot 2^{-128}$ per classical query, plus $2^{-79.2}$. To conclude that nobody can spend beyond what the user approved, Section G also assumes collision resistance, and that a witness can be extracted from the proof of an attacker who has access to the devices. We do not prove that payments are unlinkable on chain.

## What it costs, and where it stops

The device pays for the short verifier. Computing a signature takes it about 105,000 calls, and making or restoring a key takes 231,000. To guard against faults it does each twice. Its *reply* to the host has 37.6 kB, where a Tachyon device needs no setup and sends 64 bytes per spend. The host's proof of a whole payment, with two inputs and two outputs, takes 0.20 s on one core and has about 80 kB with one signature check. With the two checks that let an account require two devices to sign, it takes 0.24 s and has 89 kB (Sections G and J).

Hypertrees are fragile under faults, as [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) showed for SPHINCS and [Genêt](https://eprint.iacr.org/2023/042) for SPHINCS+. A glitch that changes a head makes the one-time key above it sign a second value. In our coded ladder that raises a forger's mean probability per try from $2^{-128}$ to about $2^{-69}$. So the device compares its two computations, or *passes*, and releases only what matches. With that and the other defenses of Section H, a signature takes 295 million cycles on an emulated Cortex-M4, or about 5 s at 64 MHz, apart from recomputing the message. A fault that repeats in both passes still gets through, and faults that depend on secrets can leak our signer's seed. We do not treat power analysis.

The signature is part of the witness, so the host can prove only after the device has signed. That gives up [signing and proving in either order](../../goals.md#r6). Labels have 128 bits, as in SLH-DSA-128s, which is short of the 256-bit digests of [our parameter profile P1](../../conventions.md#security-bounds), and they cannot be lengthened for a key that already holds funds.

Section I asks how much better this kind of scheme could be, in a black-box model of trees whose signatures open nodes. Take 128 bits, up to $2^{10}$ expected tries per search, and a signer that rebuilds the trees below the top for each signature, with setup and signing each limited to the work of one of our passes. Then $2^{64}$ messages need at least 9 levels. The main set has 12, counting the walks. Suppose also that the one-time signatures are like ours, with a fixed number of rows, each no wider than ours and checked against an independent, uniform 128-bit label that earlier rows determine. Then the levels above the bottom need at least 280 rows, where the main set spends 563.

## Related work

One-time signatures that open part of a graph of hashes go back to [Bleichenbacher and Maurer](https://doi.org/10.1007/3-540-48658-5_9), whose framework [Zhang, Cui and Yu](https://eprint.iacr.org/2023/850) recall in their Section 4. Their trees can also be checked in few calls. Let the message pick one of the subtrees of a fixed size that contain the root. By [our count](../../code/signing/walk-signatures/row_search.out), a four-child tree of 1,365 nodes then takes 52 calls, or 47 after a search of about $2^{12}$ tries. Our coded ladder takes 48 after 752 tries, with 177 nodes. So its gain over those trees is in nodes, which set the device's work and with it the number of levels (Section I).

The search for a counter is the grinding of SPHINCS+C, by [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778). [Bos, Hülsing, Renes and van Vredendaal](https://eprint.iacr.org/2020/898) use such a search to make XMSS signatures quick to verify. Building a taller top tree once and caching it is the secret key caching of [Aumasson and Endignoux](https://eprint.iacr.org/2017/933). Coding each layer of a hash tree is the idea of the coded Merkle tree of [Yu et al.](https://eprint.iacr.org/2019/1139), built for data availability. Hash graphs in which a node vouches for several others go back at least to the stream authentication of [Miner and Staddon](https://eprint.iacr.org/2000/058).

Zhang, Cui and Yu, and [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889), take another path: they keep the chains and encode the message better. The first shorten the signature, and the second cheapen the verifier. [Kudinov and Nick](https://eprint.iacr.org/2025/2203) and [Qin and Sun](https://eprint.iacr.org/2025/2236) look at how hypertrees are shaped and parameterized. SHRINCS, which [note 000011](../../../000011-bitcoin-upgrade/11-shrincs.md) describes, is tuned for on-chain size. A stateful signer can get its signatures down to 548 bytes, and a stateless one to 5,777. Ours run to more than six times that size, because here the bytes are not stored on chain and cost is counted in calls.

Hash-based signatures are verified inside proofs by [Chen, Dong, Newton and Wang](https://eprint.iacr.org/2024/649) for group signatures, by [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) for aggregate and threshold signatures, and by [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) for Ethereum's consensus, in a framework that they instantiate again as [LeanSig](https://eprint.iacr.org/2025/1332).

## A. Setting and security game

A hash call is one keyed BLAKE3 compression $`\mathrm{cf}_t(key,block)`$, with a 58-bit tweak $t$, a 256-bit *key slot* and a 512-bit block. We write $`[n]=\{0,\ldots,n-1\}`$. The scheme uses three domain-separated functions.

- $K(sk,\cdot)$ is a pseudorandom function keyed by a 256-bit seed. It never appears in the circuit.
- $`F(pid,a,x,B)\in\{0,1\}^{256}`$ hashes a node. Here $pid$ is the key's $\ell$-bit *identifier*, $a$ is the node's *address*, $`x\in X=\{0,1\}^{136}`$ is its secret or counter, and $B=(B[0],\ldots,B[3])$ is a block of four 128-bit *slots*. An input of $F$ is a *point*. The first 128 bits of the output are its *label part*, written $\mathrm{lab}$.
- $`G(R,c,ak,m)\in\{0,1\}^{256}`$ is the digest of a 256-bit message $m$ under a public key $ak$, with a randomizer $`R\in\{0,1\}^{224}`$ and a 32-bit counter $c$. A value $D$ is *accepted* if $g_0$ fixed bits are zero. Other, disjoint bits give an index $i(D)\in[M]$, which picks one of $M=2^H$ walks, and digits $\mathbf{d}(D)\in[4]^L$, which pick a path through it.

All keys use one parameter set, fixed in the firmware and the circuit. Our format has $\ell=88$.

To fit in one call, $F$ and $G$ put data in the key slot, so a forger chooses part or all of that slot. This goes beyond what BLAKE3 claims for its keyed mode with a secret key, so the security of these calls is [an assumption of ours](../systems/hash-modes.md). Under a fixed key a point would need two blocks, and every row two calls.

### The game

In the game $\mathrm{Forge}(U,q,V)$ there are $U$ keys. Key $u$ is a distinct pair of a device and a derivation path, and each device has an independent uniform seed. The adversary receives every public key $ak_u$ with its *token* $\tau_u$, a tag by which the device later recognizes that key as its own. It makes at most $V$ classical *device calls*, of four kinds.

- $\mathrm{Release}(u,ak',\tau',m)$ returns the signature, and models one approval by the user. A refused call releases nothing.
- $\mathrm{Run}(u,ak',\tau',m)$ returns only the digest $D$ and counter $c$ that signing would use, and needs no approval. No real device offers this call, which only strengthens the adversary.
- $\mathrm{Up}(u,v)$ returns the public data of node $v$: its label and block, its counter if it is a head, and its secret if it lies on the pattern that its ladder honestly opens (Section B).
- $\mathrm{Corrupt}$ returns the seed of a device. The game answers no later call for that device's keys.

At most $q$ distinct messages per key go to Run or Release. The adversary wins with $`(u^{*},m^{*},\sigma^{*})`$ if the device of $`u^{*}`$ is uncorrupted, $`\mathrm{Vf}(ak_{u^{*}},m^{*},\sigma^{*})=1`$, and $`(u^{*},m^{*})`$ was never released. It also wins if a device call accepts some $ak'\ne ak_u$. Its probability of winning is $\mathrm{Adv}^{\mathrm{forge}}$. The *static* game has no Corrupt call. Keys that the adversary makes for itself are outside the $U$. This is ordinary unforgeability: a second signature on a released message does not count as a win.

The game is generous so that a real host can be careless or malicious. Because of Up, anyone may cache the upper levels in the clear. Because of Run, a host may learn a message's index before the approval, and ask only for signatures that fall on one walk. Together the two calls also reveal how many hash calls the device makes. And since every answer is a deterministic function of the seed and the input, a replay, a clone, a restored device and a rollback to bit-identical firmware are all the same oracle, with $q$ counted across them.

We take $q=2^{64}$, the limit of SLH-DSA, for each of $U=2^{30}$ keys. Nothing enforces this limit, but that many digests alone would take about $2^{72}$ hash calls under one key.

## B. Construction

### The hypertree

There are upper levels $k=0,\ldots,d-1$, with heights $\eta_k\ge 2$ that sum to $H$, and a bottom level $d$. An index splits as $`i=(i_0,\ldots,i_{d-1})`$ with $i_k\in[2^{\eta_k}]$. Level $k$ has one *segment* for each prefix $`(i_0,\ldots,i_{k-1})`$.

An upper segment is a *selector tree* over $2^{\eta_k}$ ladders. Its nodes have four children, except that at odd height the topmost has two, so a ladder lies under $s_k=\lceil\eta_k/2\rceil$ selector nodes. A bottom segment is a walk. The topmost node of level 0 is the *top*, and the topmost node of every other segment is its head. Ladder $i_k$ of a segment signs the output of the head with prefix $(i_0,\ldots,i_k)$, and nothing else.

Each node $v$ has an address $a_v$, distinct within a key, and an *honest point* $\alpha_v=(pid,a_v,x_v,B_v)$. Unless it is a head, it has the label $`y_v=\mathrm{lab}\,F(\alpha_v)`$. Selector nodes, ladder roots and heads are *public*, and all other nodes are *secret*. A secret node has $x_v$ uniform in $X$, a head has a counter there, and the other public nodes have $x_v=0$. A selector node's block holds the labels of its children. Unused slots hold fixed constants, written $Z$. A key has $N$ nodes, of which $`N_{\mathrm{hd}}`$ are heads.

### Ladders

A ladder has a public root, secret nodes, and a decoder that maps a head's output $`Y\in\{0,1\}^{256}`$ either to a sequence $\mathrm{dec}(Y)$ of secret nodes or to nothing. We call $Y$ *valid* if it decodes, and its pattern $S(Y)$ is the set of those nodes. Let $\mathrm{acc}$ be the least fraction of valid $Y$ over all levels. A ladder also says what each row is *compared with*, meaning the value that the label part of its hash must equal.

**Coded ladders.** The coded ladder $(b_1,\ldots,b_J;g)$ opens $`b_j\in\{1,2,4\}`$ nodes in layer $j$. Layer 0 is the root, and $b_0=1$. Layer $j$ has as many nodes as the opened blocks above it can vouch for, $`W_j=4b_{j-1}`$, and we require $W_j>b_j$. Its nodes are numbered $e\in[W_j]$. Taking every $b_j=1$ gives the uncoded ladder of our first example.

Read a block as a vector of eight elements of the field $\mathbb{K}$ with $2^{64}$ elements, and the integers 0 to 19 as distinct elements of $\mathbb{K}$. For $`p\in[b_{j-1}]`$, let $`A_{j,p}`$ be the block of the labels of nodes $4p,\ldots,4p+3$ of layer $j$. Let $f_j$ be the vector of polynomials of degree below $`b_{j-1}`$ with

```math
f_j(16+p)=A_{j,p}.
```

Node $e$ of layer $j-1$ has the block $f_j(e)$, and the nodes of layer $J$ have the block $Z$. So the labels sit at the points from 16 up, and the nodes above hold shares of them at the points below 16.

The decoder reads $g$ bits that must be zero and then, for each layer, $b_j$ digits in $[W_j]$ that must be distinct. All these bits must fit in $Y$. To check layer $j$, the verifier interpolates $f'$ through the blocks of the rows of layer $j-1$, at their digits. The row for digit $4p+s$ is compared with slot $s$ of $f'(16+p)$.

**Shared roots.** At odd height, the topmost selector node wastes two slots. If $\eta_k\ge 3$ is odd and $b_1=1$, two sibling ladders may instead share one root. Each has $W_1=2$ and owns two of the root's slots, and the selector tree has depth $(\eta_k-1)/2$. This saves one row and needs one more zero bit.

**Skip ladders.** The skip ladder $(n,\Lambda)$ needs no field arithmetic. Its nodes $p=0,\ldots,\Lambda$ stand in a line, with the root at 0, and each lists the labels of the next four: $`B_p=(y_{p+1},\ldots,y_{p+4})`$, with $Z$ past $\Lambda$. A signature jumps along the line. The decoder reads $128-2n$ bits that must be zero, and $n$ steps $`\upsilon_j\in\{1,\ldots,4\}`$ that must satisfy $\sum\upsilon_j\le\Lambda$. It names the nodes $p_j=\upsilon_1+\ldots+\upsilon_j$, and row $j$ is compared with slot $\upsilon_j-1$ of row $j-1$. Our skip ladder has 147 nodes to the coded ladder's 177, but takes 61 rows to its 48.

The security proofs use three facts about ladders. The first does the work of a checksum, since no pattern can lie inside another of the same size.

**Lemma 1 (ladders).** In each form of ladder:

1. All patterns have the same size $n\ge 1$, which is $`\sum_{j\ge 1}b_j`$ for a coded ladder.
2. Every set is the pattern of at most a fraction $\pi$ of all $Y$, where $\pi=2^{-g}\prod_jb_j!/W_j^{b_j}$ for a coded ladder and $\pi=2^{-128}$ for a skip ladder.
3. If the root row and all earlier rows of the ladder are honest points, then a row is compared with the label of the node that it addresses.

*Proof.* In a coded ladder the digits of a layer are distinct, which gives (1). A pattern fixes the zero bits, and fixes each layer's digits up to order, which gives (2). For (3), the rows of layer $j-1$ hold $f_j$ at $`b_{j-1}`$ distinct points, so $f'=f_j$, and slot $s$ of $f_j(16+p)$ is the label of node $4p+s$. With a shared root, the first row is compared with the slot that holds its label.

In a skip ladder the positions increase strictly. So there are $n$ of them, and their set determines the steps, and hence all 128 bits read. Slot $\upsilon_j-1$ of node $`p_{j-1}`$ is $`y_{p_j}`$ because $p_j\le\Lambda$. ∎

### The bottom walk

A walk is a four-child tree of depth $L$, folded up so that a node remembers only the last $w$ digits that led to it, for a *window* $1\le w\le L$. Given digits $\mathbf{d}\in[4]^L$, the node at layer $j$, for $0\le j\le L$, is named by $j$ and the digits at the positions

```math
I_j=\{\max(1,j-w+1),\ldots,j\}.
```

This node is determined by the node at layer $j-1$ and the digit $`\mathbf{d}_j`$, and its label is in slot $`\mathbf{d}_j`$ of that node's block. Layer 0 is the head, and the nodes of layer $L$ have the block $Z$. The *path* of a digest $D$ is the set of $L$ secret nodes that $\mathbf{d}(D)$ names in bottom segment $i(D)$.

### Key generation

The seed is read only through $K_u(\cdot)=K(sk,path,par,\cdot)$. The derivation path names the network, the account and the key's role. The string $par$ names the program, because two programs that built different heads from the same secrets would make a ladder sign twice. It has two parts.

- The structure that the program actually reads: the heights, the ladder's parameters, the zero bits per level, shared roots, $w$, $L$, $g_0$, $Z$, the tags, the field polynomial and the evaluation points.
- A *fingerprint* of how the program behaves: a hash of its own output on a fixed public seed, with full ladders, heights $(2,3,2)$ and $L=8$. It is recomputed in every pass (Section H), and for the main set it takes [5,361 calls](../../code/signing/ladder-hypertree-signatures/reference/counts.out).

Set $pid=K_u(\text{pid})$, and $x_v=K_u(\text{node},a_v)$ for each secret node. The labels of a segment are computed from its last layer up. The counter of a head $v$ is the least $`c<2^{32}`$ for which $Y_v=F(pid,a_v,c,B_v)$ is valid, and $S(Y_v)$ is the *honest pattern* of the ladder above it. If no counter is valid, then $v$ has no honest point, the honest pattern is empty, and the device refuses to sign through $v$.

Key generation builds only level 0. It outputs the public key $`ak=(y_{\mathrm{top}},pid,\text{role and set})`$, the token $`\tau=K_u(\text{token},ak)\in\{0,1\}^{256}`$, and the labels of that level's ladder roots as a public *cache*. The host keeps all three. If it loses them, one key generation on a firmware build with the same $par$ brings them back.

Restoring an account can take more. In Section G, funds belong to a *policy*: a small hash tree of the lists of keys that may spend, padded with filler leaves. One seed rebuilds a policy only if the fillers are derived from that seed and the lists name no other device. So an account shared with other devices needs a backup of their public keys.

### Signing

The host supplies $ak'$, $\tau'$ and $m$.

1. Refuse unless $\tau'=K_u(\text{token},ak')$.
2. Set $R=K_u(\text{coin},ak',m)$. Let $c$ be the least counter for which $D=G(R,c,ak',m)$ is accepted, and refuse if there is none.
3. Build the segments on index $i(D)$, from the bottom up. At level 0, build only the one ladder that is needed.

The signature is $(R,c)$ together with a row $(x_v,B_v)$ for each node that the verifier visits. The host fills in the top selector rows from its cache. It may also name a level $`k<d`$ at which the device stops, which saves work if it has kept the rows above. The device reads no label or counter from the host, since a false one could change a head.

### Verification

Check that the key's role and set are those of this circuit. Recompute $D$, and check that it is accepted. The rows are ordered from the top. For each $k=0,\ldots,d-1$ come the selector rows along $i_k$, the ladder root, and the $n$ ladder rows named by $`\mathrm{dec}(Y'_{k+1})`$. Here $`Y'_{k+1}`$ is the output of the head row of level $k+1$, and it must be valid. Last come the bottom head and the path of $D$.

In each row, $x\in X$ and $B$ are free, and the verifier supplies $pid$ and the address. The top row is compared with $`y_{\mathrm{top}}`$, and ladder rows as described above. A head row is compared with nothing, since it is bound by the pattern that its output chooses. Every other row is compared with the selected slot of the previous row.

With one call for the digest and one per row, verification takes

```math
2+L+\sum_k(s_k+1+n)
```

calls. Honest signatures pass, by item 3 of Lemma 1.

### Parameter sets

In a list of parameters, an exponent means repetition.

| Set | $d$ | Heights | Ladder | $(w,L,g_0)$ | Calls to verify |
| --- | --- | --- | --- | --- | --- |
| Main set (C640) | 11 | $(10,5^{10})$ | coded, $(1,2,4^{11};2)$ | $(4,75,8)$ | 640 |
| Main set with shared roots | 11 | $(10,5^{10})$ | the same, with shared roots and $g=3$ on levels 1 to 10 | $(4,75,8)$ | 630 |
| Skip set | 9 | $(10,7,7,6^6)$ | skip, $(60,146)$ | $(4,74,10)$ | 656 |

The main set's count is $2+75+53+10\cdot 51=640$. Its top tree can be the tallest because it is built once and cached, while the others are rebuilt for every signature.

Shared roots save one row on each of the ten levels of height 5, which gives 630, and double the tries for the heads that those levels sign. Theorems 6 and 7 cover both forms. The sharper additive term of Theorem 6, Proposition 10(b) on faults and the Lean files, whose reach Section K gives, leave out shared roots. The form with 640 calls is the one that we call the main set.

All three sets have $H=60$, $N\le 2^{74.195}$, $`N_{\mathrm{hd}}\le 2^{60.05}`$ and $\pi\le 2^{-128}$. For random functions, each of their counter searches fails with probability below $\exp(-2^{21})$.

### Encoding

Let $idx$ be the index bits read above a node, with the unread bits zero.

| Value | Fields, with their bits |
| --- | --- |
| Public key | root label (128), $pid$ (88), role (8), set identifier (32) |
| Key slot of a node | $x$ (136), low bits of $idx$ (32), $pid$ (88) |
| Tweak of an upper node | tag (4), the bit 0, level (4), node number (9), high bits of $idx$ (40) |
| Tweak of a bottom node | tag (4), the bit 1, layer (7), window (8), high bits of $idx$ (38) |

For node $e$ of layer $j$, the node number is $16j+e$ in a coded ladder and $4j+e$ in an uncoded one. In a skip ladder it is the node's position, and in a selector tree it is 256 plus the depth. Ladder numbers therefore have to be less than 256, which requires $J\le 15$, $J\le 63$ or $\Lambda\le 255$. A shared root uses the index of the first of its two ladders, and a node of layer 1 beneath it uses its slot in the root as $e$. Each remaining part of a node's name occupies a separate field, and with this, addresses are distinct for $H\le 70$, $d\le 16$, $w\le 4$ and $L\le 127$. No two sets that circuits accept may share a set identifier.

The digest $G$ has $R$ and $c$ in its key slot, $ak$ and $m$ in its block, and a tweak that holds only its tag. The tags of $F$, of $G$ and of the calls that make up $K$ must be distinct. The fields of $D$ must fit in it, so $g_0+H+2L\le 256$, which allows $L\le 94$ at $H=60$ and $g_0=8$.

The fields of $D$ and $Y$ are read from the lowest bit: zeros, then the index, then the digits in row order. The field polynomial is $\mathsf{x}^{64}+\mathsf{x}^4+\mathsf{x}^3+\mathsf{x}+1$, and $Z$ is the SHA-512 initial value. We leave the remaining bit order free, and Sections E and H state the conditions on how $K_u$ is built from subkeys.

### Interpolating in a circuit

The digits of a layer must be distinct. If one were repeated, too few shares would be opened to fix the polynomial, and a forger could choose the labels below. The circuit gets this check almost for free. It takes the interpolation weights from the witness, and no weights can pass its test unless the digits are distinct.

**Lemma 2 (circuit form).** Let $e_1,\ldots,e_b\in\mathbb{K}$ and $`e_0\in\mathbb{K}\setminus\{e_1,\ldots,e_b\}`$. Let the witnesses $\lambda_1,\ldots,\lambda_b\in\mathbb{K}$ satisfy $`\sum_r\lambda_re_r^{\,j}=e_0^{\,j}`$ for $`0\le j<b`$. Then $e_1,\ldots,e_b$ are distinct, and $\sum_r\lambda_rf(e_r)=f(e_0)$ for every $f$ of degree below $b$.

*Proof.* The identity follows by linearity. If two of the $e_r$ coincide, take the monic $f$ that has their distinct values as simple roots. It has degree below $b$, and it vanishes at $e_1,\ldots,e_b$ but not at $e_0$, which contradicts the identity. ∎

Digits are below 16 and $e_0=16+p$, so the lemma applies to every layer that has another beneath it. The circuit checks distinctness explicitly only in layer $J$.

## C. The cover term

A forger needs no weakness in the node hash if it can find a covered digest. We bound the fraction of digests that are covered, first in one walk and then in the worst of many keys.

### One walk

Suppose that a walk has signed $r$ random paths. A covered path need not be one of them, since it can follow one for a while and then hop to another. At each layer it stays with its current path with probability $1/4$. To hop, it must leave that path, with probability $3/4$, and agree with one of the other $r-1$ on a whole window, with probability $4^{-w}$ each. At $w=4$ and $r=16$ the two options add up to about 0.29, not much more than $1/4$, and that factor is paid again at layer after layer.

To make this precise, say that a string $s\in[4]^L$ *covers* layer $j$ of a target $a\in[4]^L$ if the two agree on $I_j$, so that they name the same node. Let $s^1,\ldots,s^r$ be independent and uniform. Let $\chi_r$ be the fraction of targets in which every layer $1,\ldots,L$ is covered by some $s^i$, with $\chi_0=0$.

A *route* is a sequence $\iota=(i_w,\ldots,i_L)$ that says which string the target follows at each layer. A layer $j>w$ is a *hop* if $`i_j\ne i_{j-1}`$. The event $`E_{\iota}(a)`$, that the target follows the route, has three conditions.

- The string $s^{i_w}$ agrees with $a$ on $I_w$.
- If $j>w$ is not a hop, then $s^{i_j}$ agrees with $a$ at position $j$.
- If $j$ is a hop, then $s^{i_j}$ agrees with $a$ on $I_j$, and $`s^{i_{j-1}}`$ disagrees at position $j$.

So a string can be constrained at a position $p$ in two *roles*. String $`i_{\max(w,p-1)}`$ is *current*. For each hop $j$ with $p\in I_j$, string $i_j$ is *entering*, with *count* $j-p+1$. A route is *proper* if no string has two roles at one position.

**Lemma 3 (moments of the covered fraction).** We have

```math
\mathbb{E}[\chi_r]\le P(r):=r\,4^{-w}\Big(\frac{1}{4}+\frac{3}{4}(r-1)4^{-w}\Big)^{L-w},
```

```math
\mathbb{E}[\chi_r^2]\le m_2(r):=\sum_{\iota,\iota'}\Pr[E_{\iota}(a)\wedge E_{\iota'}(a')],
```

where the sum is over pairs of proper routes, and $a,a'$ are independent and uniform. The recursion in the proof gives $m_2(r)$ exactly.

*Proof.* Let $a$ be covered, and choose a route greedily. Start with any string that covers layer $w$. At each $j>w$, keep the string if it agrees at $j$, and otherwise take any string that covers layer $j$. Then $`E_{\iota}(a)`$ holds.

This route is proper. If not, some string enters for a hop $j$, and at a position $p\in I_j$ it is also current, or entering for an earlier hop $j'\ge p$. Either way it is current at some position in $[p,j]$. It is not string $`i_{j-1}`$, so the route leaves it at a hop in $[p,j-1]$, where it disagrees with $a$. But that position lies in $I_j$, where it agrees.

For a proper route, the conditions at position $p$ say that every string with a role agrees with $a$, except that the current one disagrees at a hop. They constrain distinct digits of the strings, so a route with $\nu$ hops has

```math
\Pr[E_{\iota}(a)]=4^{-w}\,4^{-(L-w-\nu)}\Big(\frac{3}{4}4^{-w}\Big)^{\nu}.
```

Summing over $r$ starts and, at each later layer, over one stay and at most $r-1$ hops gives $P(r)$. The second moment is the probability that $a$ and $a'$ are both covered, and a union bound gives $m_2(r)$.

It remains to compute $m_2(r)$. Positions are independent, so each term is a product of factors $\Phi_p$, one per position. The factor $\Phi_p$ is an average over $`(a_p,a'_p)`$ of a product, over the strings with a role at $p$, of the fraction of digits that meet that string's conditions. It depends only on the multiset of those strings' role pairs (role for $a$, role for $a'$). So we can sum from left to right, taking as the *state* before $p$ this multiset without the roles that start at $p$.

Initially either one string is current for both targets, with weight $r$, or two strings are current for one each, with weight $r(r-1)$. At each position $p$:

1. If $p\ge 2$, each target in turn gives the role "entering with count $w$" to nobody, or to a string in the state that has no role for this target, or to one of the $r-z$ other strings, where $z$ is the number in the state.
2. The weight is multiplied by $\Phi_p$.
3. Counts drop by one. A string whose count was 1 becomes current, and the string that it replaces loses that role.

Pairs of proper routes correspond one to one to the sequences of choices that leave no entering role after position $L$, and strings outside the state are interchangeable for all later factors. ∎

At $w=4$ the recursion is small, with 1,430 reachable states and 8,190 transitions.

### The worst of many keys

A digest query names one public key, so the best that a forger can do with it is to name the key with the most covered digests. A union bound over $2^{30}$ keys would cost 30 bits. But a key's covered fraction is an average over $2^{60}$ walks, so it should hardly vary from key to key, and the second moment lets us prove that.

For key $u$, let $`D_{u,1},\ldots,D_{u,q}`$ be independent uniform accepted values, and let $`\mathrm{Rev}_u`$, the revealed nodes, be the union of their paths. Let $`\mathrm{Cov}_u`$ be the set of accepted $D$ whose path lies in $`\mathrm{Rev}_u`$, and let $`p_u=|\mathrm{Cov}_u|/2^{256}`$. Fix any $\epsilon_0>0$, let $\psi_r$ be the Poisson probabilities with mean $(1+\epsilon_0)q/M$, and put

```math
\bar{p}=2^{-g_0}\sum_{r\ge 1}\psi_r\min(1,P(r)),\qquad\sigma_2=\sum_{r\ge 1}\psi_r\min(1,P(r),m_2(r)),
```

```math
\Delta=2^{-g_0}\Big(\sqrt{U\sigma_2/M}+U\,e^{-\epsilon_0^2q/(2+2\epsilon_0)}\Big).
```

Think of $\bar{p}$ as the bound for one key, and of $\Delta$ as the price of taking the worst of $U$. We take $\epsilon_0=2^{-24}$ for $q\ge 2^{64}$. A smaller $q$ needs a larger value: with this one and $U=2^{30}$, the last term of $\Delta$ [exceeds](../../code/signing/ladder-hypertree-signatures/counts/cover.out) $2^{-128}$ once $q\le 2^{55}$. Section J gives a value for such sets.

**Theorem 4 (cover over many keys).** Whether or not the keys are independent,

```math
\mathbb{E}\big[\max(0,\max_up_u-\bar{p})\big]\le\Delta.
```

*Proof.* We first make the number of signatures Poisson, so that the walks become independent. Extend each list to an infinite one, draw a Poisson number $q_u$ with mean $\theta=(1+\epsilon_0)q$, and define $`p'_u`$ from the first $q_u$ values. More signatures cover more, so $`p_u\le p'_u`$ if $q_u\ge q$. We have $\mathbb{E}[e^{-tq_u}]=e^{\theta(e^{-t}-1)}\le e^{-\theta t+\theta t^2/2}$, so Markov's inequality with $t=\epsilon_0q/\theta$ gives $`\Pr[q_u<q]\le e^{-(\epsilon_0q)^2/2\theta}`$. Since $p_u\le 2^{-g_0}$, these events cost the last term of $\Delta$.

By Poisson splitting, the $M$ walks now receive independent Poisson numbers of uniform strings. So $`2^{g_0}p'_u`$ is the mean of $M$ independent copies of $\chi_r$, with $r$ drawn from $\psi$. Lemma 3 and $\chi^2\le\chi\le 1$ give $`\mathbb{E}[p'_u]\le\bar{p}`$ and $`\mathrm{Var}(2^{g_0}p'_u)\le\sigma_2/M`$. Finally, Jensen's inequality gives $`\mathbb{E}\max_u|p'_u-\mathbb{E}p'_u|\le\big(\sum_u\mathrm{Var}(p'_u)\big)^{1/2}`$. ∎

We [compute](../../code/signing/ladder-hypertree-signatures/counts/cover.py) the following at $H=60$ and $U=2^{30}$. Each entry is $-\log_2$ of the quantity, rounded down.

| Quantity | $q$ | Main set, $(w,L,g_0)=(4,75,8)$ | Skip set, $(4,74,10)$ | A longer walk, $(4,92,10)$ |
| --- | --- | --- | --- | --- |
| One key, $\bar{p}$ | $2^{64}$ | 130.25 | 130.68 | 158.56 |
| Union bound, $U\bar{p}$ | $2^{64}$ | 100.2 | 100.6 | 128.5 |
| $\Delta$ | $2^{64}$ | 137.7 | 138.3 | 162.2 |
| Worst key, $\bar{p}+\Delta$ | $2^{64}$ | 130.2 | 130.6 | 158.4 |
| Worst key | $2^{65}$ | 111.9 | 112.6 | 135.2 |
| Worst key | $2^{66}$ | 84.8 | 85.9 | 101.8 |
| Worst key | $2^{67}$ | 47.8 | 49.4 | 56.5 |

Taking the worst key costs almost nothing, and the main set still has 130.0 bits at $U=2^{40}$ and $q=2^{64}$. Signing past $2^{64}$ messages costs a great deal. The longer walk shows the price of doing without the second moment: it reaches 128 bits by the union bound alone, for 17 more calls, or 657 in all. A different argument, Lemma 2 of [the quantum bounds on spend authority](device-authority-quantum.md), improves the main set's 130.2 bits to 130.8.

## D. The critical row

A forgery whose digest is not covered must go beyond what honest signatures have revealed. We read it from the top and stop at the first row that does. Every row before that one is honest, so its hash has to hit a target that the honest key fixed. The forger has then found a second preimage of a label, or an unopened secret, or another head with the honest pattern.

The security proofs need to locate this row without knowing the unopened secrets, and in games where labels are sampled rather than hashed. So fix, for one key, arbitrary labels and secrets. For each head fix either a counter with a valid value $Y_v$, or none, in which case the head has no honest point and an empty honest pattern. Define the blocks, honest points, honest patterns and $ak$ from these. Fix also a set $\mathrm{Rev}$ of bottom secret nodes. A node is *opened* if it is public, lies on an honest pattern, or is in $\mathrm{Rev}$.

Given a signature with digest $D$, let $`k^{*}`$ be the least level whose head row is not the honest point, if there is one. A ladder's rows are assigned to nodes by the output of the head that it signs. For this we use $Y_v$ at the heads of levels $`k<k^{*}`$, or at all heads if there is no $`k^{*}`$, and we use $F$ of the head row at level $`k^{*}`$.

The *critical row* is the first row in verification order, and no later than that head row, whose node is unopened or whose point is not honest. Finding it takes only $D$, the public data, the secrets of opened nodes, and one evaluation of $F$.

**Lemma 5 (the critical row).** Let $F(\alpha_v)=Y_v$ at every head that has an honest point. If verification accepts and the path of $D$ does not lie in $\mathrm{Rev}$, then the critical row exists. Let $v$ be its node and $\xi$ its point, which has identifier $pid$ and address $a_v$. Then one of the following holds.

- (a) The node $v$ is not a head, $`\mathrm{lab}\,F(\xi)=y_v`$, and either $\xi\ne\alpha_v$ or $v$ is unopened.
- (b) The node $v$ is a head with an honest point, $\xi\ne\alpha_v$, and $F(\xi)$ is valid with $S(F(\xi))=S(Y_v)$.

*Proof.* Our assignment of rows to nodes agrees with the verifier's. If $`k^{*}`$ exists then its head row qualifies, and otherwise an unopened bottom row does. So the critical row exists, and all earlier rows are honest points of opened nodes.

If $v$ is not a head, its row is compared with $y_v$. That happens directly at the top, by item 3 of Lemma 1 inside a ladder, and through a slot of an honest block for selector rows, ladder roots and bottom rows.

If $v$ is a head, it has level $`k^{*}`$. The $n\ge 1$ nodes of $S(F(\xi))$ come earlier, so they are opened secret nodes of the ladder above $v$, and lie in its honest pattern. That pattern is therefore nonempty, so it too has size $n$, and the two are equal. ∎

## E. Security with random oracles

In this section $K$, $F$ and $G$ are independent random functions. The adversary has unlimited computation and makes $Q$ queries, possibly in superposition, while its device calls stay classical. It may be given the answers to all Up calls at once.

One computation of the fingerprint counts in $Q$. The value $par$ is then independent of the tables $K(sk,\cdot)$ of Step 1 below, and only says where in them $K_u$ lies. That computation has four counter searches, so its length depends on the oracles, and the adversary loses if the total exceeds $Q$.

We assume that $\pi,\bar{p}\le 2^{-128}$ and $`N_{\mathrm{hd}}\pi/\mathrm{acc}\le N2^{-127}`$, which hold for the three sets of Section B at $q=2^{64}$. Let

```math
\bar{\mu}=1+U^22^{-\ell-1},\quad\varepsilon=\bar{\mu}\,(2^{-128}+2^{-136})+\Delta,\quad\beta=U^2N2^{-\ell-127},\quad C=4(Q+3)(Q+4).
```

A query to $F$ names an identifier and an address, so it aims at one node of each key with that identifier, and $\bar{\mu}$ bounds the expected size of the largest such group of keys. Then $\varepsilon$ bounds what one query can achieve against a label, a pattern, a secret or the covered digests. The term $\beta$ pays for two keys that share an identifier and also collide at some node. The factor $C$ is the quadratic gain of quantum search.

**Theorem 6 (unforgeability with random oracles).** In the game $\mathrm{Forge}(U,q,V)$, with adaptive corruption, an adversary with classical queries has

```math
\mathrm{Adv}^{\mathrm{forge}}\le(Q+3)\big(U2^{-256}+2^{-224}+\varepsilon\big)+\beta+V2^{-256}+U^22^{-257},
```

and one with quantum queries has

```math
\mathrm{Adv}^{\mathrm{forge}}\le\Big(\sqrt{CU2^{-256}}+\sqrt{C2^{-224}}+\sqrt{C\varepsilon}+\sqrt{\beta+V2^{-256}}\Big)^2+U^22^{-257}.
```

Suppose further that the queries are classical, that the set is the main set without shared roots, that $U\le 2^{40}$, and that the adversary gets Up data only through calls counted in $V$. Then $\beta$ may be replaced by

```math
U^22^{-\ell}\big(Q+3+(V+1)2^{22}\big)(2^{-224}+\varepsilon)+2^{-400}.
```

For the main set at $U=2^{30}$ and $q=2^{64}$, we [compute](../../code/signing/ladder-hypertree-signatures/counts/cover.py) $\varepsilon\le 1.006\cdot 2^{-128}$ and $\beta\le 2^{-80.8}$. The replacement for $\beta$ costs $(V+1)2^{-133.9}$. For $V\le 2^{128}$ everything else fits within the rounding of these figures, which gives the theorem at the top of the page. At $U=2^{40}$ the factor 1.006 becomes 1.05, and the additive term is the smaller of $2^{-60.8}$ and $(V+1)2^{-113.9}$.

If $\bar{p}>2^{-128}$, as for keys that sign past their limit, the theorem holds with $\bar{p}-2^{-128}$ added to $\varepsilon$. Indeed, in Step 5 below $\max_up_u$ exceeds $2^{-128}$ by at most that amount plus $\max(0,\max_up_u-\bar{p})$. So for the main and skip sets, the last three rows of Section C's table give the price of a classical query at $q=2^{65}$ to $2^{67}$.

The quantum bound keeps $\beta$, as does Proposition 8, so with this many keys neither falls to $2^{-128}$, however few the queries. At $H=60$ a row has room for ten more bits of identifier, and $\ell=98$ would lower $\beta$ from $2^{-80.8}$ to $2^{-90.8}$. The seed needs its length too: with 128 bits, the first term would be $2^{-98}$ per query at $U=2^{30}$.

### One tool for classical and quantum queries

The proof repeatedly swaps an oracle for another that differs only on inputs that are hard to find. A classical adversary cannot notice until it asks one of those inputs. The semi-classical one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) gives the quantum counterpart, so one sequence of games serves for both.

**Switching lemma.** Let $O_L$ and $O_R$ be random functions that agree outside a random set $\mathcal{S}$, and let $z$ be a random string, with any joint distribution. Let $\mathcal{A}(z)$ make $\zeta$ queries and output a bit. The *punctured* oracle $O_R\setminus\mathcal{S}$ first measures whether its input is in $\mathcal{S}$, raising the flag Find if so, and then applies $O_R$. Put

```math
P_L=\Pr[1:\mathcal{A}^{O_L}],\qquad P_R=\Pr[1\wedge\neg\mathrm{Find}:\mathcal{A}^{O_R\setminus\mathcal{S}}].
```

Suppose that for every $j$, measuring the input of the $j$-th query of $\mathcal{A}^{O_R}(z)$ gives an element of $\mathcal{S}$ with probability at most $\varrho$. Then $P_L\le P_R+\zeta\varrho$ for classical $\mathcal{A}$, and $\sqrt{P_L}\le\sqrt{P_R}+\sqrt{4\zeta(\zeta+1)\varrho}$ for quantum $\mathcal{A}$.

*Proof.* Classically, the runs agree up to the first query in $\mathcal{S}$, and we take a union bound. In the quantum case, variant (4) of Ambainis, Hamburg and Unruh's Theorem 1 gives $\sqrt{P_L}\le\sqrt{P_R}+\sqrt{(\zeta+1)\Pr[\mathrm{Find}]}$, and their Theorem 2 gives $\Pr[\mathrm{Find}]\le 4\zeta\varrho$. ∎

When we use the lemma, $\mathcal{A}$ is the adversary together with the challenger, and $z$ may hold whole tables. Some inputs become known legitimately, as a seed does when its device is corrupted, and asking those must not raise the flag. So a *wrapper* answers them from $z$. The set that it answers is fixed by $z$ and the classical history. On such an input it coherently sends the oracle a dummy in its place, and adds the table's value to the answer. The dummy is a new input, outside $\mathcal{S}$, with value 0.

Each of the adversary's queries still costs one oracle query. We append at most three more, so $\zeta\le Q+3$ and $4\zeta(\zeta+1)\le C$.

### Proof of Theorem 6

*Proof.* Steps 1 to 4 make the seeds, tokens, labels and signed digests independent of what the adversary can query. Step 5 shows that winning is then a search for a rare input. Let $\Omega_j$ be the probability of winning game $j$.

**Step 1 (seeds).** Game 0 conditions on distinct seeds, at a cost of $U^22^{-257}$. In game 1 the $K_u$ are independent random functions, and Corrupt returns the device's table.

To compare them, let $\mathcal{S}$ be the inputs of $K$ keyed by a seed, let $O_L=K$, and let $O_R$ be $K$ resampled on $\mathcal{S}$. The string $z$ holds $F$, $G$, the seeds and the tables $K(sk,\cdot)$, and the wrapper answers for corrupted seeds. With $O_R$, a seed is read only at its corruption. After $j$ corruptions the other seeds are uniform among the unused values, so $\varrho\le(U-j)/(2^{256}-j)\le U2^{-256}$. The seeds and $O_R$ are independent of the tables, so an adversary in game 1 can sample them and simulate the punctured run. Hence $P_L=\Omega_0$ and $P_R\le\Omega_1$.

**Step 2 (tokens).** Game 2 refuses every device call with $ak'\ne ak_u$. In that game the token of such an $ak'$ stays unread for as long as calls for $u$ are answered, so $\Omega_1\le\Omega_2+V2^{-256}$. From now on we write $`R_{u,m}`$ for the randomizer of message $m$ under key $u$.

**Step 3 (outputs first).** Game 3 samples the keys first and makes $F$ fit them afterward. It samples, independently, all identifiers and secrets, a uniform 256-bit value for every node that is not a head, and for every head a table of $2^{32}$ uniform values, truncated after its first valid entry. These fix the labels, blocks, counters, values $Y_v$ and patterns. The *programmed* points are the honest points, and the points $(pid,a_v,c,B_v)$ of each head up to the end of its table. Then $F$ is a uniform function, overwritten at those points.

This can go wrong only if two keys program the same point. Let Bad be the event that two keys have equal identifiers and, at some address, have equal labels or equal honest points (if it is not a head), or equal blocks or equal nonempty patterns (if it is a head). Game 3 is won only without Bad. It stops with a loss if two public keys are equal, which implies Bad.

A public node's block contains an independent uniform label, and a secret is uniform. So for a pair of keys, one address contributes at most $2^{-127}$, plus $\pi/\mathrm{acc}$ at a head, and

```math
\Pr[\mathrm{Bad}]\le U^22^{-\ell-1}(N2^{-127}+N_{\mathrm{hd}}\pi/\mathrm{acc})\le\beta.
```

In game 2, sample $F$ lazily from the same fresh values, key by key and from the bottom up. The two games agree until a programmed point repeats. Within a key the addresses or counters differ, so a repeat implies Bad, and $\Omega_2\le\Omega_3+\beta$.

**Step 4 (randomizers).** Sample a uniform function $G_0$, and for every pair $(u,m)$ a table $`T_{u,m}`$ of $2^{32}$ uniform values. Let $\mathcal{S}$ be the inputs $`(R_{u,m},c,ak_u,m)`$, which are distinct. Let $O_L=G$ be $G_0$ overwritten on $\mathcal{S}$ by the tables, and let $O_R=G_0$. Run reads only the table. A pair is *listed* once it is released or its device is corrupted, and the wrapper answers the inputs in $\mathcal{S}$ of listed pairs. We append a classical query at the forgery's digest input $`\xi_G=(R^{*},c^{*},ak_{u^{*}},m^{*})`$, and use its answer $`D^{*}`$ to verify. With $O_R$, the value $`R_{u,m}`$ is unread while its pair is unlisted, and an input names only one pair, so $\varrho=2^{-224}$.

Game 4 is the punctured run, with the flag ignored. In it, a table is unread until its pair is first submitted or listed. So the $j$-th message submitted for $u$ can use the $j$-th of $q$ tables sampled in advance. The first accepted entries of these tables, or fresh accepted values where there is none, are the $`D_{u,j}`$ of Section C. Every released path lies in $`\mathrm{Rev}_u`$, whatever rule the adversary used to choose them.

**Step 5 (search).** We mark the inputs that would help a forger, show that they are hard to find, and show that a winner finds one.

*The setup.* Let $z_0$ hold everything sampled so far, except $G_0$, the unprogrammed part of $F$ and the secrets of unopened nodes. Here "opened" is as in Section D, with $`\mathrm{Rev}_u`$ for key $u$, and a key's unopened secrets are read only at its corruption. The wrapper answers the programmed points of opened nodes and of corrupted keys. The wrapper and the measurement of Step 4 remain, and read only $z_0$. After $\xi_G$ we append two more classical queries: the head row of level $`k^{*}`$, and the critical row $\xi$ for $`\mathrm{Rev}_{u^{*}}`$. A dummy replaces either one if it does not exist.

*The marks.* Give each input a set of target values, fixed by $z_0$. For a digest input that names $ak_u$, it is $`\mathrm{Cov}_u`$. For a point it is a union, over the keys with the point's identifier, of the following values for the node $v$ at the point's address.

- If $v$ is not a head, the values whose label part is $y_v$.
- If $v$ is a head with an honest point, the valid values with pattern $S(Y_v)$.
- If $v$ is a head without one, nothing.

Let $\mu$ be the largest number of keys that share an identifier. A target set has density at most $\max_up_u$ for a digest input, and at most $\mu 2^{-128}$ for a point. For each input, sample a mark with probability equal to its set's density, one value inside the set, and one value outside it. Choosing between the two values by the mark gives a uniform function, independent of $z_0$ and the secrets.

Let $O_L$ be this function, overwritten at the honest points of unopened nodes. Let $O_R$ always give the outside value. Let $\mathcal{S}$ be the marked inputs together with those honest points. Without Bad, $O_L$ with the wrapper is game 4. With $O_R$, the run is independent of the marks and of the unread secrets, so

```math
\varrho\le\mathbb{E}\max\big(\mu(2^{-128}+2^{-136}),\max_up_u\big)\le\varepsilon,
```

by $\mathbb{E}[\mu]\le\bar{\mu}$, $\bar{p}\le 2^{-128}$ and Theorem 4. The marks and secrets are in $z$, and are otherwise read only for the output bit. That bit is 1 if $\xi_G$ or $\xi$ went to the oracle and lies in $\mathcal{S}$. Such a query raises the flag, so $P_R=0$.

*A winner finds one.* Take a win in game 4. The pair $`(u^{*},m^{*})`$ is unlisted, so $\xi_G$ went to the oracle, and it is marked if $`D^{*}\in\mathrm{Cov}_{u^{*}}`$. Otherwise Lemma 5 applies, and there are two cases.

- If $\xi=\alpha_v$, then $v$ is unopened, its key is uncorrupted, and no other key shares the point. So $\xi$ went to the oracle, and is in $\mathcal{S}$.
- If $\xi\ne\alpha_v$, then $\xi$ is not programmed. It is not a head's rejected try, because those are invalid. Nor is it an honest point of another key, because that key would share the label or pattern of $v$, which is Bad. So $\xi$ went to the oracle, its value lies in its target set, and it is marked.

Hence $\Omega_4\le P_L$.

**Adding up.** For classical queries, the losses of the five steps add. For quantum queries we chain

```math
\sqrt{\Omega_0}\le\sqrt{\Omega_1}+\sqrt{CU2^{-256}},\qquad\sqrt{\Omega_1}\le\sqrt{\Omega_3}+\sqrt{\beta+V2^{-256}},\qquad\sqrt{\Omega_3}\le\sqrt{\Omega_4}+\sqrt{C2^{-224}}
```

with $\Omega_4\le C\varepsilon$.

**Replacing $\beta$.** The term $\beta$ charges for a collision at any of a key's $N$ nodes, although an adversary with few calls sees few of them. To avoid that, we treat the keys with shared identifiers one at a time, and let the adversary simulate their partners.

In game 2, fix all identifiers, and let $n_u$ be the number of other keys with the identifier of $u$, so that $\mathbb{E}[n_u]\le U2^{-\ell}$. Steps 3 to 5 use the distribution of the identifiers only through Bad and $\mu$. Every input of $F$ and $G$ names an identifier, so both functions split into independent parts, one per identifier.

For wins with $`n_{u^{*}}=0`$, let the adversary itself sample the tables of all keys with $n_u>0$, and the parts for their identifiers. Among the other keys Bad is impossible and $\mu=1$, so Steps 3 to 5 give $(Q+3)(2^{-224}+\varepsilon)$ on average.

For wins with $`u^{*}=u`$ and $n_u>0$, play the one-key game for $u$. The adversary samples the other tables and parts, and runs the $n_u$ partner keys by making queries, giving up at any counter above $2^{18}$. A key generation or device call then needs at most $`231{,}005+12\cdot 2^{18}<2^{22}`$ queries, so the one-key bound holds with $Q+(V+n_u)2^{22}$ queries. Sum over $u$, using $\Pr[n_u>0]\le\mathbb{E}[n_u]$. Finally, for one key alone, a counter exceeds $2^{18}$ with probability at most $2^{-503}$ per head and $2^{-1480}$ per message, which is below $2^{-400}$ over all keys. ∎

### Subkeys

In practice $K_u$ is a cascade, in which each 256-bit subkey derives the next ones, and secrets are cut from 512-bit outputs. The proof survives if the input of every call keyed by a subkey names that subkey within its key: its depth in the cascade, purpose, level and index prefix. One query then fits at most $U$ subkeys, whereas a constant input would fit every subkey of its depth under every key.

With such names, Step 1 repeats once per depth, and its term for guessing a seed appears again each time. There are fewer subkeys than nodes, so equal subkeys under one name add at most $U^2N2^{-257}$ in all, which is at most $2^{-122}$ for our sets at $U=2^{30}$. The reference signer's cascade has this form, with depth 13. Its names also contain $pid$ for all but at most four subkeys per key, which lowers that term to $`U^2(4+N2^{-\ell})2^{-257}<2^{-194}`$. That fits within the rounding of the theorem at the top of the page, and $2^{-122}$ would not.

## F. Security without oracles

A circuit computes $F$ and $G$ step by step, so inside a proof they cannot be random oracles. Here we fix them, and ask which of their properties the scheme needs.

By Section D, a forger has to find a covered digest, a second preimage of a label or pattern, or an unopened secret. The last of these can be charged to the second. A secret has 136 bits and a label only 128, so we expect about 256 secrets to fit each label. A forger who has never seen a node opened cannot know which of them the device holds, and any of the others is a second preimage. The argument is that of [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256).

Let $\mathrm{Keys}(U)$ be $U$ keys with independent uniform identifiers and secrets. They are given through a classical oracle that returns any honest point, secret included, and its value under $F$. We need four quantities to be small.

- **Pseudorandomness.** $\mathrm{Adv}^{\mathrm{prf}}$ is the advantage in telling $K$ under $U$ uniform seeds from random functions, with classical access.
- **The second-preimage game.** Given $\mathrm{Keys}(U)$, output a node $v$ and a point $\xi\ne\alpha_v$ with its identifier and address. The point wins if $`\mathrm{lab}\,F(\xi)=y_v`$ or, at a head with an honest point, if $F(\xi)$ is valid with pattern $S(Y_v)$. The probability of winning is $\mathrm{Adv}^{\mathrm{spr}}$.
- **The cover game.** Each pair $(u,m)$ has a uniform randomizer $`R_{u,m}`$. The adversary has $\mathrm{Keys}(U)$ and two more oracles, which it may use on at most $q$ messages per key. Draw returns the pair's $(D,c)$, or a refusal if no counter is accepted, and Open returns $`R_{u,m}`$. An output $(u,R,c,m)$ wins if $(u,m)$ never went to Open, and $G(R,c,ak_u,m)$ is accepted with a path inside the paths of the pairs of $u$ that did. The probability of winning is $\mathrm{Adv}^{\mathrm{cov}}$.
- **The sibling game.** Let $`\Gamma_v=\{x\in X:\mathrm{lab}\,F(pid,a_v,x,B_v)=y_v\}`$ be the secrets that fit a secret node $v$. The node is *lonely* if there is only one, and $\delta$ is the probability that $\mathrm{Keys}(U)$ has a lonely node.

The last three are specific to this scheme, and we assume that they are small for BLAKE3. They adapt the multi-target second-preimage resistance and interleaved target subset resilience of [SPHINCS+](https://eprint.iacr.org/2019/1086) to honestly generated keys. The clause for heads, the cover game and $\delta$ are not standard, and the cover game in effect restates that the bottom level's digest is secure.

**Theorem 7 (unforgeability with fixed functions).** In the static game, for every classical or quantum adversary there are reductions, each of which runs it once and answers its device calls, with

```math
\mathrm{Adv}^{\mathrm{forge}}\le\mathrm{Adv}^{\mathrm{prf}}+\mathrm{Adv}^{\mathrm{cov}}+2\,\mathrm{Adv}^{\mathrm{spr}}+\delta+V2^{-256}.
```

*Proof.* Replacing $K$ by random functions costs $\mathrm{Adv}^{\mathrm{prf}}$. That reduction generates $U$ keys, and spends at most one key generation and one signature on each device call. Refusing every $ak'\ne ak_u$ costs $V2^{-256}$, as in Step 2 of Section E. What remains can be simulated from $\mathrm{Keys}(U)$, with uniform tokens and randomizers.

Let $\mathrm{Rev}$ be the union of the released paths of $`u^{*}`$. A forgery whose path lies in $\mathrm{Rev}$ wins the cover game. The reduction answers Run by Draw. It answers Release by Draw and a check of the heads on the index, and calls Open only if the device would sign. Let $E$ be the event that there is any other forgery and no node is lonely. The last reduction outputs the critical row $(v,\xi)$, and by Lemma 5 it wins the second-preimage game if $\xi\ne\alpha_v$. We show that this has probability at least $1/2$ given $E$.

Fix the identifiers, tokens and randomizers, and let $\omega$ be the uniform vector of secrets. Let the transcript $\vartheta$ list the adversary's input, device calls, answers and output, together with all Up data of all keys. The challenger is classical, and deterministic given $\omega$. So $\Pr[\vartheta\mid\omega]$ is the same for every $\omega$ consistent with $\vartheta$, even if the adversary is quantum, and is 0 for the others. Given $\vartheta$, then, $\omega$ is uniform on the consistent set.

That set is a product. The labels fix all blocks, and hence all counters, patterns and sets $`\Gamma_{v'}`$. By induction from the last layer of each segment, $\omega$ yields these labels exactly when $`x_{v'}\in\Gamma_{v'}`$ at every secret node $v'$. And the answers depend on $\omega$ only through the labels and the opened secrets, since the second half of a secret node's output is never used. So each unopened $`x_{v'}`$ is uniform on $`\Gamma_{v'}`$.

The transcript fixes $E$ and $(v,\xi)$. If $v$ is opened, then $\xi\ne\alpha_v$. If not, $\xi=\alpha_v$ has probability at most $1/|\Gamma_v|\le 1/2$. ∎

Adaptive corruption costs a factor of the number of devices. For each device, a reduction plays the static game for that device's keys, draws the other seeds itself, and stops if the device is corrupted. Every win concerns a device that is uncorrupted when it happens, so $\mathrm{Adv}^{\mathrm{forge}}$ is at most the sum of these static advantages. With random oracles, Theorem 6 has no such loss.

The assumption on $\delta$ cannot be tested efficiently, and for a fixed $F$ counting shows only that a given node is lonely with probability at most $2^{-8}$. The surplus of 8 bits comes from Theorem 11 of [Bernstein and Hülsing](https://eprint.iacr.org/2019/492). Their decisional second-preimage resistance is a weaker candidate for this assumption, and we leave open whether Theorem 7 can rest on it.

To see what to expect of a good hash, we evaluate the games for random functions, as [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) do for theirs. The notation and the conditions on the parameters are those of Section E.

**Proposition 8 (calibration).** Let $F$ and $G$ be independent random functions.

1. With $Q$ queries to $F$ and any number to $G$, we have $\mathrm{Adv}^{\mathrm{spr}}\le\beta+(Q+3)\bar{\mu}2^{-128}$. For quantum queries the bound is $\beta+C\bar{\mu}2^{-128}$.
2. With $Q$ queries to $G$ and any number to $F$, we have $\mathrm{Adv}^{\mathrm{cov}}\le\beta+(Q+3)(2^{-224}+\bar{p}+\Delta)$. For quantum queries the bound is $\beta+C(2^{-112}+\sqrt{\bar{p}+\Delta})^2$.
3. We have $\delta\le UN\exp(-(2^{136}-1)/2^{128})$, which is below $2^{-265}$ for the sets of Section B at $U=2^{30}$.

*Proof.* We reuse the steps of Theorem 6. For (1), take Step 3, and then Step 5 with every node opened, with $G$ in $z_0$, and with the output appended as a query. For (2), the coupling of Step 3 shows that two public keys are equal with probability at most $\beta$. Otherwise apply Step 4, listing a pair when it goes to Open, and then Step 5 with $F$ and all secrets in $z_0$, where now $\varrho\le\mathbb{E}\max_up_u\le\bar{p}+\Delta$. For (3), the block $B_v$ depends on $F$ only at other addresses, so the other $2^{136}-1$ values of $x$ miss $y_v$ independently. ∎

These proofs append only one query, so $Q+3$ also covers the evaluation that finds the critical row. For the main set at $U=2^{30}$ and $q=2^{64}$, the three games contribute $2.22\cdot 2^{-128}$ per classical query to Theorem 7, against $1.006\cdot 2^{-128}$ in Theorem 6, plus $3\beta\le 2^{-79.2}$. With quantum queries their sum stays below 1 up to $Q=2^{62.4}$.

With adaptive corruption and one key on each of $2^{30}$ devices, the classical figure [becomes](../../code/signing/ladder-hypertree-signatures/counts/cover.out) $2^{-96.8}$ per query. The queries then include about $2^{47.5}$ for generating the other keys, and those for answering their calls. The quantum sum reaches 1 near $Q=2^{47.4}$, about what generating those keys takes, so counted this way it says nothing.

The term $\mathrm{Adv}^{\mathrm{prf}}$ comes on top. Its reduction adds up to about $2^{48}+V2^{18.4}$ calls to the adversary's, which is $2^{112.4}$ if all $2^{30}$ keys sign $2^{64}$ messages. For an independent random $K$, Step 1 of Section E bounds the term by $(Q+3)2^{-226}+2^{-197}$ for $Q$ classical queries to $K$. For quantum queries the first term becomes $2\sqrt{CU2^{-256}}\le(Q+4)2^{-111}$, because a difference of two probabilities is at most twice the difference of their square roots. Our cascade of subkeys multiplies these first terms by 14, once for the seed and once for each depth, and adds $2^{-194}$. For such a $K$, none of this moves the figures above.

## G. Use inside a proof, and quorums

In Zcash a coin is called a *note*. The ledger holds a commitment to it, and spending it publishes a *nullifier*, which the ledger accepts only once. The host's *wallet proof* must show that the note's owner approved the spend, without revealing the note or the owner.

We make the owner a policy, such as "two of these seven devices". The devices sign a transaction that contains a salted hash of the notes to be spent. The circuit opens that hash, follows each note down to its policy, and checks signatures under enough of the policy's keys.

### Policies and transactions

Let the $`\mathsf{h}_{\mathrm{tag}}`$ be tagged hashes. A *collision* is two distinct pairs (tag, input) with one output.

A circuit has $\rho$ signature checks. A policy has eight leaves, under a hash tree of depth 3 with root $pol$. A leaf is either a filler, hashed under another tag, or a hash of $(t,ak_1,\ldots,ak_7)$. This is a threshold $1\le t\le\rho$ and seven *seats* for keys, of which the unused ones are invalid. The leaf's *tuples* are the sequences of $\rho$ valid seats whose first $t$ indices increase strictly. So at $\rho=2$, a leaf with $t=2$ needs two different seats, while a single signer repeats one signature in both checks.

A note has the owner $`pk=\mathsf{h}_{\mathrm{pk}}(nk,pol)`$, where $nk$ is the account's nullifier key. Its commitment is $`cm=\mathsf{h}_{\mathrm{cm}}(o,pk)`$, where $o$ holds its value and a salt. At ledger position $pos$ its *reference* is $`\mathsf{h}_{\mathrm{pin}}(cm,pos)`$. Its nullifiers come from a key that is a function of $nk$, $o$ and the reference.

A transaction has *parts* $i=0,1,\ldots$, each with its own wallet proof. What a part spends is described by its *effect* $e$, which stays private. This holds one $pol$, the references of the notes spent, a salt, a fee cap $\kappa\le 8$, and a range $lo,hi$ of parts that one signature covers.

The cap lets the host raise the fee without returning to the device, by [a *fee ladder*](../recursion/subset-closed-stamps.md), which despite its name is a plain hash chain. Hash the effect, continue for $\kappa$ steps down the chain, and have the device sign the value at the bottom. Publishing the value $j$ steps above the bottom then offers *fee level* $j$. In symbols, put

```math
\mathrm{dn}(0,w)=w,\qquad\mathrm{dn}(j+1,w)=\mathrm{dn}(j,\mathsf{h}_{\mathrm{ch}}(j,w)),
```

and say that $e$ *opens* $w$ if $`\mathrm{dn}(\kappa,\mathsf{h}_{\mathrm{eff}}(e))=w`$. The fee grows with the level, and the ledger deducts it from the part's first output.

Part $i$ publishes a fee level $j_i\le 8$ and a 32-byte value $`w'_i`$, which take 33 bytes on chain and determine $`w_i=\mathrm{dn}(j_i,w'_i)`$. It also has public fields $\omega_i$: its output commitments, public value, base fee and memo, and a commitment to the value that it passes to the next part. The signed data $tx$ is the transaction's common fields and all the $(\omega_i,w_i)$, and $`s=\mathsf{h}_{\mathrm{sig}}(tx)`$.

### What the circuit and the device check

The statement for part $i$ holds its outputs and nullifiers, and $(s,i,w_i)$, which the verifier recomputes. A valid witness has three things.

1. An effect $e$ that opens $w_i$, with $lo\le i\le hi$.
2. Openings of its references, down to $pol$. Each reference must be on the ledger, and the nullifiers must be those of the references. We say that their commitments are *spent*.
3. A leaf of $pol$, one of its tuples, and in signature check $j$ a signature on $`m=\mathsf{h}_{\mathrm{msg}}(s,lo,hi)`$ under the tuple's $j$-th key.

A device releases a signature only after it recomputes $m$ and checks, for every part $i$ with $lo\le i\le hi$, an effect $e_i$ that opens $w_i$. It recomputes the references and outputs from the openings that it displays. Each $(tx,i,e_i)$ is then *approved* by its key.

### Spend authority

The adversary plays Forge, with Release carrying this data and making these checks. It also *registers* the notes that it might steal, by giving their commitments with openings and policies, including the fillers' preimages. It ends with a transaction $`tx^{*}`$ and a proof for part $`i^{*}`$. An extractor, which makes no device calls, then outputs a witness with an effect $`e^{*}`$. *Theft* means that the proof is accepted and one of the following holds.

1. The witness is invalid. We write $\mathrm{Adv}^{\mathrm{ext}}$ for the probability of this kind of theft.
2. The fee level exceeds the cap of $`e^{*}`$, or of an effect approved for $`(tx^{*},i^{*})`$.
3. The part spends a registered commitment with another opening. Or it spends one in whose policy every tuple has an uncorrupted key, among the $U$, that did not approve $`(tx^{*},i^{*},e^{*})`$.

**Proposition 9 (spend authority).** Let $\mathrm{Adv}^{\mathrm{cr}}$ be the probability of finding a collision. Then

```math
\Pr[\mathrm{theft}]\le\mathrm{Adv}^{\mathrm{ext}}+\mathrm{Adv}^{\mathrm{cr}}+\mathrm{Adv}^{\mathrm{forge}},
```

where the last two terms are for the adversary and extractor together. Anyone can lower the fee level, and a holder of $e_i$ can raise it to the cap, without changing $s$, the signature or the statement. The circuit and the format of the statement are the same for every policy and tuple.

*Proof.* Take a valid witness, and suppose that there is no collision among the inputs hashed in the witness, the registrations, the approvals and the transaction.

If $\mathrm{dn}(a,x)=\mathrm{dn}(b,x')$ with $a\le b$, then by induction from the bottom the two chains agree at fee levels 0 to $a$. If $`a<b`$, this makes $x$ an output of $`\mathsf{h}_{\mathrm{ch}}`$, which for $`x=\mathsf{h}_{\mathrm{eff}}(e)`$ is a collision across tags. That excludes case 2. It also shows that two effects that open one value have equal caps, and so are equal.

Comparing openings from the commitment down gives the registered $o$, $nk$ and $pol$, and a tuple of the registered policy. So in case 3 the witness has a valid signature on its message $`m^{*}`$ under an uncorrupted key $u$ that did not approve $`(tx^{*},i^{*},e^{*})`$. Had $`(u,m^{*})`$ been released, the device would have seen the same $tx$, $lo$ and $hi$. It would have checked part $`i^{*}`$ with an effect that opens $`w_{i^{*}}`$, which can only be $`e^{*}`$, and that is an approval. So the signature is a forgery.

To set the fee level to any $j\le\kappa$, publish the chain's value at that level. ∎

For example, take a policy with one leaf of keys, in which $`f<t`$ seats are corrupt or outside the $U$ keys. A spend that is not a theft was approved in at least $t-f$ honest seats. The members sign alone, once each and in any order. An approved effect fixes the references, and so the keys from which the nullifiers come. Replaying it is therefore a double spend, for the ledger to refuse.

### What else a wallet needs

Since the circuit computes $F$ and $G$, the bound on $\mathrm{Adv}^{\mathrm{forge}}$ must come from Theorem 7, and the game is static. For $\mathrm{Adv}^{\mathrm{ext}}$, we assume that the wallet proof has an extractor that works without rewinding, even when the prover makes device calls. This is an assumption with or without recursion. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study extraction beside signing oracles, and show that without random oracles it fails for some signers.

Proposition 9 is about authority alone. That values balance, and that the fee is deducted and funded, are properties of the rest of the relation. Theft is defined by the registered policy and the displayed data, so the device must get both right.

- Enrollment must put distinct devices in distinct seats and show all eight leaves. The device should bind the result with a second token, on $pol$.
- An output, including the one that pays the fee, may be shown as change only if it has such a policy and an $nk$ derived from the seed. These checks read the seed, so they belong inside the passes of Section H, although Proposition 10 does not treat them.
- The display must show the amounts, the caps, and any value passed out of the signed range of parts.

Hiding a 2-of-7 policy charges everyone for two signature checks. A threshold above $\rho$ needs a second circuit, whose use is visible, as are the number of parts and the fee levels. Two owners, or two policies of one owner, take two parts and two proofs, each made after signing. A signature for each spend, checked outside the proof, would not force that split. Whoever makes the proof sees $ak$, and unlinkability on chain would also need zero knowledge and a hiding $`\mathsf{h}_{\mathrm{eff}}`$.

[The circuit that we measure](../../code/shared/blake3-proof/payment/src/leaf.rs) in Section J has more features than Proposition 9 treats, and we have not proved that it enforces this relation. It adds validity times, assets, further kinds of input, and delegation to keys of a second role, much as in Section 6 of [the registry design's specification](../systems/registry-specification.md). It also has a [simulation trapdoor](../../08-zero-knowledge.md), after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a branch that accepts a preimage of a public constant. Nobody generates such a preimage, and whoever found one could forge proofs.

## H. Faults

### What a second pattern gives away

Suppose that a glitch changes one label while the device builds a segment below the top. The segment's head changes, so the ladder above it opens a second pattern. Verifying the signature seldom helps, since it still verifies unless the glitch hit one of the few calls that the verifier repeats.

A forger can now graft a tree of its own under our ladder, which is the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). It tries heads until one decodes into nodes that either pattern has opened. If $o_j$ nodes are open in layer $j$ of a coded ladder, counting strings of digits shows that a try succeeds with probability

```math
2^{-g}\prod_j\frac{o_j(o_j-1)\cdots(o_j-b_j+1)}{W_j^{b_j}}.
```

[Groot Bruinderink and Hülsing](https://eprint.iacr.org/2016/1042) make such a count for Lamport and Winternitz keys that sign twice. For ladders we [compute](../../code/signing/ladder-hypertree-signatures/counts/cover.py) the mean over independent patterns, and give $-\log_2$ of it in the last three columns. The skip ladder's last two figures are sampled.

| Ladder | Rows | Nodes | Mean tries to sign | One pattern | Two | Three |
| --- | --- | --- | --- | --- | --- | --- |
| Coded, $(1,2,4^{11};2)$ | 48 | 177 | 752 | 128.5 | 68.9 | 46.6 |
| The same with a shared root, $g=3$ | 48 | 174.5 | 1,503 | 128.5 | 69.1 | 47.0 |
| Skip, $(60,146)$ | 61 | 147 | 746 | 128 | 51.5 | 30.5 |
| Uncoded, $(1^{59};10)$ | 60 | 237 | 1,024 | 128 | 80.3 | 56.6 |

So one extra pattern leaves the coded ladder about 69 bits, and four patterns in all leave 34.3. A forger who has two patterns on each of many ladders takes the weakest, whose [median](../../code/signing/ladder-hypertree-signatures/counts/reuse.py) is 62.8 bits among $2^{10}$ ladders and 59.6 among $2^{20}$. Two patterns never leave less than 57.5. Quantum search halves all these figures.

One graft serves every message, since the forger can try digests until the index passes through it. That takes about $2^{18}$ tries at level 0, and at most about $2^{H+g_0}$ lower down.

### Two passes and a gate

The defense is redundancy, as [Genêt](https://eprint.iacr.org/2023/042) recommends for SPHINCS+. The device computes its reply twice, in chunks. From the first pass it keeps only a short tag for each chunk, so it never stores the whole reply. In the second it sends a chunk only if the tag matches.

Every operation that reads the seed, including key generation and exporting the cache, is a *session* with one approval. A session has a *builder*, which runs twice after the approval, and a *gate*, which guards the output. When the data is displayed, the gate wipes its store and records the *request* $m_0$: the derivation path, $ak'$, $\tau'$, the message and the level at which to stop.

In each pass the builder wipes its memory and recomputes $par$. It recomputes $m$ from the displayed openings, with the checks of Section G. It reads the seed again, derives all keys again, and evaluates each input of $K_u$ and each node once. It hands the gate a sequence of *pairs* (context, chunk).

- In pass 1 the gate stores the 128-bit tag $\mathcal{T}(j,\text{context},\text{chunk})$ of pair $j$, and emits nothing.
- In pass 2 it emits chunk $j$ if the request is $m_0$ and the tag matches. It stops at the first failure, and a missing tag is a failure.

The *context* holds the request as the builder read it, $par$, $pid$, and the counter and value of every search finished so far. A *chunk* holds whole *items*, at most 512 bytes of them, in the order in which they are built. A signature has these items.

- The randomizer $R$.
- For each bottom or selector row, the labels of its children off the path, and its secret or counter.
- For a ladder on the path, one item for each secret node: its secret if it is on the pattern, and otherwise its label. Under a shared root, one more item holds the sibling's two labels.

The items of key generation are the labels of the ladder roots, $ak$ and $\tau$.

A fault can also change how long a search takes, which padding hides. A session is *padded* if a pass hands over no further pair once its searches have used $T_0$ tries, each pass makes a fixed number of hash calls, and the adversary sees only the emitted chunks and the call numbers at which they leave.

### What the gate guarantees

We allow each session at most one fault, of one of three kinds.

- (i) The pairs of one pass are replaced by any function of that pass's memory.
- (ii) The builder's copy of the request changes once, after the display.
- (iii) The adversary picks the outcomes of the gate's comparisons.

The code, the stored seed and parameters, the display, the approval and the copy from gate to wire are free of faults. The tag function $\mathcal{T}$ is a random function that neither the builder nor the adversary reads.

Kind (i) may depend on secrets, which is too much for unforgeability. So we single out milder faults. A *flip* is a fault of kind (iii), or one of kind (ii) that happens outside the passes with a change that the adversary chooses, or the following case of kind (i). In one pass, strings that the adversary chose before the session are XORed into one answer of $F$, $G$ or a hash of public data, or else into any number of answers of $K_u$. Uniform strings model random faults.

**Proposition 10 (faults).**

- (a) Over $V$ sessions, except with probability $V2^{-128}$, every session emits a prefix of the honest output for $m_0$.
- (b) In the static game, with padded sessions, no shared roots and flips only, the probability of a signature on an unapproved message is at most $`\mathrm{Adv}^{\mathrm{prf}}+\mathrm{Adv}^{\mathrm{cov}}+3\,\mathrm{Adv}^{\mathrm{spr}}+\delta+V(2^{-128}+2^{-256})`$.
- (c) Theorems 6 and 7 still hold if the adversary may also run, on any device, programs that read the seed only through $K(sk,path,par',\cdot)$ with $par'\ne par$, and may see all that they compute.

*Proof.* (a) Let an *ideal* gate compare the pairs themselves, so that it never reads $\mathcal{T}$. Under a fault of kind (i) or (ii), a session compares at most one unequal pair, whose tags agree with probability $2^{-128}$. The real and ideal runs agree until that happens.

With the ideal gate and kind (i), an emitted chunk equals that of the clean pass. With kind (ii), a change during pass 2 is a fault of kind (i). Otherwise pass 2 is an honest run on some request, and emits only if that request is $m_0$. With kind (iii), pass 2 is clean.

(b) By (a), all that a fault can reveal is where the output stops. We show that the adversary could have predicted this.

Take the ideal gate, and replace $K$ by random functions. Whenever the token check and the digest search succeed, let Release return at least $R$ and the bottom rows, and count the message as released. This does not affect the proof of Theorem 7. Let $j_0$ be the number of the faulty pass's first unequal or missing pair. Let Dev be the event that a faulty pass, before that pair, evaluates $F$ at a point that wins the second-preimage game. A reduction with $\mathrm{Keys}(U)$ knows all secrets and can run the faulty passes, so $\Pr[\mathrm{Dev}]\le\mathrm{Adv}^{\mathrm{spr}}$.

We claim that without Dev, $j_0$ follows from the flip, Up and one Release. Emitted chunks leave at their honest call numbers, because the count can deviate only in a search, whose counter enters the context. So an adversary in Forge can simulate the sessions until Dev, and the proof of Theorem 7 bounds its success.

The claim is immediate for kinds (ii) and (iii). For kind (i), if the clean pass stops early, which is public, we cut the session there. Call numbers are honest up to the first deviation, so $D$ and the counters tell the simulator what the flipped call computes. It can itself run, with the flip, the hashes of public data, the digest search, and any head search on an honest block. A changed $m$, $par$, $pid$, $R$, token, counter or search value makes the next pair, or its own item, unequal or missing.

It remains to follow changed secrets and labels. The flip's strings say which secrets, or which one label, change first. Without Dev, a changed point gives a changed label at every node other than a head. Bottom, selector and skip nodes list labels directly in their blocks, so there the changed nodes are known by induction. In a coded ladder there are two cases.

- *Off the path*, only the root matters. A changed label in layer $j$ gives a polynomial $`f'_j\ne f_j`$. The two agree on fewer than $`b_{j-1}`$ points, so some block of layer $j-1$ changes, and in the end so does the root.
- *On the path*, the first node with a changed secret has an unequal item, and so does a node off the pattern whose label is flipped. A flipped label on the pattern is the only change in its layer $j$. Then $`f'_j-f_j`$ is a multiple of one Lagrange polynomial, which is nonzero at all digits, so every block of layer $j-1$ changes. Either $j=1$ and the root changes, or the first node of that layer off the pattern has an unequal item.

Finally, without Dev, a head with a changed block ends its search with a value other than $Y_v$, or not at all. So pair $j_0$ is the first that has a changed item or follows such a search.

(c) Once $K$ is replaced, the function $K(sk,path,par',\cdot)$ is independent of every $K_u$, so the adversary can simulate it. The programs' calls to $F$ and $G$ count in $Q$. With a cascade of subkeys, the one call keyed by the seed must take the path and a digest of $par$, and the condition is on that digest. ∎

For random functions and the main set, at $U=2^{30}$ and $q=2^{64}$, the three games in (b) come to [at most](../../code/signing/ladder-hypertree-signatures/counts/cover.out) $3.22\cdot 2^{-128}$ per classical query, plus $2^{-78.8}$. The queries include the faulty calls: a reduction may have to run a whole pass, of fewer than $2^{18}$ calls, for each session with a fault. That adds at most $V2^{-108.3}$, far above the $V2^{-128}$ in the statement. Part (b) also holds for a quantum adversary, since sessions are classical, and the sum of the three games then stays below 1 while $Q+V2^{18}\le 2^{62.1}$.

A random fault in a subkey counts as a flip, at the cost of one more PRF term. A chosen change to a seed or subkey is a related-key query, which (b) does not cover.

For the main set, padding to $T_0=26{,}210$ adds [17,700 calls](../../code/signing/ladder-hypertree-signatures/counts/cover.py) to the mean pass. It refuses a message with probability $2^{-20}$, and the host then tries again with a new salt. [Our signer](../../code/signing/ladder-hypertree-signatures/reference/src/guarded.rs) replaces the ideal tags by tags under a key that the gate draws afresh in each session, which costs a random source and one more PRF term.

### What gets through

**Faults that depend on secrets.** Part (a) alone does not give unforgeability, because the length of the prefix is itself a channel. A fault of kind (i) can choose which pair to spoil from bits of the seed. Our reply has 76 chunks, so its 77 possible lengths carry 6.27 bits, and 41 sessions give the seed.

A simpler attack on our signer is the safe-error attack of [Yen and Joye](https://doi.org/10.1109/12.869328) (IEEE Transactions on Computers, 2000). Force one bit of the seed to 0 in one pass, and see whether there is any output. In [a test](../../code/signing/ladder-hypertree-signatures/reference/tests/guarded.rs) on short trees this reads all 256 bits, with one approved session for each.

**The same deviation in both passes.** The gate cannot see a stuck memory bit, or a firmware build that differs slightly from the one that made the key. We [tried two such builds](../../code/signing/ladder-hypertree-signatures/reference/src/builds.rs) of our main set, without the fingerprint of Section B.

- One forgets to reset the head counter between levels. It has the same public key, and its signatures all verify. Yet in one run some ladder of level 0 had three patterns after 321 signatures. After 1,000 there were 170 ladders with two patterns, 42 with three and 7 with four.
- The other has a different tag in its node hash. It accepts the existing token, and on a single approval it releases 30 to 40 new secrets per level.

This is what the fingerprint is for. With it, both builds derive unrelated keys and refuse the token, as in part (c). A host could also catch the first build by checking that every counter is the least valid one, which repeats the searches in $11\cdot 752+256\approx 8{,}500$ calls, though only once the extra pattern is out.

The fingerprint sees only what its self-test exercises. The first build behaves honestly unless some counter is smaller than the one before it, so we selected a public seed whose counters fall from each search to the next. With one bit stuck in the root of the path's ladder, the fingerprint notices 46 of the 64 positions in one word. And it does not stop an attacker who can repeat a fault at will.

**Power analysis** is outside our model. One bottom subkey is used on about 4,900 inputs in each pass. [Kannwischer et al.](https://eprint.iacr.org/2018/673) study such attacks on XMSS and SPHINCS, and [Fluhrer](https://eprint.iacr.org/2024/500) designs a SPHINCS+ signer to resist them.

## I. Lower bounds

How much of the cost is our own doing? For schemes of this general shape, three counting arguments each force a part of it. A one-time key needs about one secret node per bit of security, so a device with limited time can build only small trees, and needs many levels. A row can vouch for only a few labels, so each level needs many rows. And each member of a quorum must be safe from all the others, so without a dealer each needs rows of its own.

### The model

A fixed quorum of $t\ge 1$ devices signs with black-box access to a random oracle. The key is a tree of disjoint *modules*, in $h\ge 2$ levels that we call *stages*. A module is a set of named oracle calls, its nodes, as one of our segments is. A module of stage $`k<h-1`$ has $r_k$ children.

- **Digests name sets.** Each child has a digest, which is valid with probability at least $2^{-\gamma}$. By a fixed map, a valid digest $y$ of child $e$ names a set $S_e(y)$ of the parent's nodes. A valid message digest names a set in one bottom module. One query samples a digest for a new message, again valid with probability at least $2^{-\gamma}$. Honest digests, and a forger's when they are valid, are independent and uniform among the valid ones.
- **Signing opens them.** All the honest upper sets are opened, as in Forge, and $q$ messages are signed. The verifier accepts the honest inputs of a named set over any child that has the right digest.
- **Some nodes are private.** A node is *private* to device $i$ if the host and the other members do not know its input before the first opening in its module. The protocol fixes which nodes these are, and a module of stage $k$ has at most $N_k$ of them.
- **A forger can graft.** With $J_0\le 2^{\lambda}/(16t)$ queries and probability at least 0.6, whatever the key and its openings, a forger gets a new message's digest that is routed to a module of its choice, and modules of its own from there down. Each further query resamples the digest of its topmost module.

The scheme is *$`\lambda`$-secure* if, for each $i$, the host and the other members together forge with probability at most $Q2^{-\lambda}$, given any number $Q\ge 2^{\lambda}/(16t)$ of queries and unlimited computation. Put $\lambda'=\lambda-\gamma-4$. Results 11 to 14 hold for every $\lambda$-secure scheme with $\lambda'>0$ and $t\le 2^{\lambda-11}$.

Our scheme fits with $t=1$, $h=d+1$, $J_0\approx 2^{H+g_0}$ and $\gamma\le 10$, or 11 with shared roots. The figures below take $\lambda=128$ and $\gamma=10$, so $\lambda'=114$. Theorem 6 gives the main set $\lambda\ge 127.99$, at which the counts of stages and rows are the same. The model leaves out signers that prove statements about the hash or the pseudorandom function, and rows that are chosen by a digest two stages down.

Fix a device $i$. For a child, or for the messages, let $\phi$ be the probability that a uniform valid digest names only nodes that are opened or are not private to $i$. Such a digest gives a forgery, so $\phi$ must usually be small.

**Lemma 11 (few digests are covered).** Let $2^a\le 16t$. The probability that $\phi>2^{\gamma+a-\lambda}$ for some child of a given module, or for the messages, is at most $5.3\cdot 2^{-a}$.

*Proof.* The forger grafts where $\phi$ is largest, and resamples $\lceil 2^{\lambda-a}\rceil$ times. If the event holds, each try succeeds with probability above $2^{a-\lambda}$, so it wins with probability at least $0.6(1-1/e)>0.379$. It makes at least $2^{\lambda-a}$ and at most $2^{\lambda-a+1}+1$ queries, so $\lambda$-security bounds the event's probability by $(2^{1-a}+2^{-\lambda})/0.379$. Since $2^a\le 16t\le 2^{\lambda-7}$, this is below $5.3\cdot 2^{-a}$. ∎

### Nodes and stages

The opened nodes of a module must single out the honest digest of every child, which is about $\lambda'$ bits each. But a private node is either open or closed, so it records only one bit.

**Theorem 12 (nodes and stages).** At every upper stage, $r_k\lambda'\le N_k+1$. Suppose that $N_0\le K_0$, the number of calls in setup, and that $`\sum_{k\ge 1}N_k\le S_0`$, as when device $i$ rebuilds its nodes below the top in $S_0$ calls for each signature. Then

```math
q\le\frac{K_0+1}{\lambda'}\Big(\frac{S_0/(h-1)+1}{\lambda'}\Big)^{h-1}.
```

*Proof.* By Lemma 11 with $a=4$, all the children of a module have $\phi\le 2^{-\lambda'}$ with probability at least $1/2$. Fix a set $T$ of private nodes whose opening would leave every $\phi$ that small. The $r_k$ honest digests name no private node outside $T$ with probability at most $2^{-r_k\lambda'}$. Summing over at most $2^{N_k}$ sets $T$ gives $1/2\le 2^{N_k-r_k\lambda'}$.

The same count for the $q$ message digests, over all $\prod_k r_k$ bottom modules at once, gives $`q\lambda'\le N_{h-1}\prod_k r_k+1`$. So $q\le\prod_k\big((N_k+1)/\lambda'\big)$, and the inequality of arithmetic and geometric means finishes the proof. ∎

So the least that a child can cost is about 114 nodes, where our ladders have 177 and 147. At the work of one of our passes, $K_0=231{,}000$ and $S_0=105{,}000$, the bound on $q$ is $2^{65.8}$ for nine stages, and at most $2^{60.3}$ for fewer. Signing $2^{64}$ messages therefore takes 9 stages, where the main set has 12. A scheme that spent the work of both our passes on one computation would still need 8. For a single one-time key, [Barak and Mahmoody](https://eprint.iacr.org/2008/033) bound the security of every black-box scheme with $N$ queries by about $2^N$.

### Rows

If a row can vouch for $A$ new labels, then the rows of a set can be arranged as a tree in which each row has at most $A$ below it. So digests can name no more sets than there are such trees.

**Theorem 13 (rows).** Let every set of an upper stage have $n'$ nodes, starting with one fixed node. Let the other nodes have independent uniform 128-bit labels, and let each node's input carry $128A$ designated bits. Let each later row be compared with a function of those bits in earlier rows that always equals its label. Then

```math
2^{\lambda'-1}\le\frac{1}{(A-1)n'+1}\binom{An'}{n'}.
```

*Proof.* The *mass* of a set is the probability that a valid digest names it. The honest set's mass is at most $\phi$, and so at most $2^{-\lambda'}$ with probability at least $1/2$. Hence there are at least $2^{\lambda'-1}$ sets.

To count them, let $\mathrm{det}(T)$ hold the fixed node and every node whose label is a function of the bits that the nodes of $T$ carry. It grows with $T$. It has at most $1+A|T|$ elements, since a function of $128A|T|$ bits must reach all values of those labels.

Given a set $S$, scan a list that starts with the fixed node. Whenever an entry is in $S$, mark it, and append in a fixed order the new elements of $\mathrm{det}$ of the marked nodes. All of $S$ gets marked, since its first unmarked row would lie in $\mathrm{det}$ of the marked ones. The marked positions determine $S$, and the $j$-th is at most $1+A(j-1)$. Such increasing sequences are counted by the Fuss–Catalan number on the right. ∎

With four labels in a row, an upper stage needs 39 rows, where most of ours have 51. Our rows could carry a fifth label in place of the secret, and $A=5$ gives 35. Using all their 648 free bits does no better: the same proof caps the $j$-th position at $1+\lfloor 648(j-1)/128\rfloor$, and 34 rows then give $2^{112.4}$ sets, short of $2^{113}$. With the key slot and block wholly free, $A=6$ gives 32.

So eight upper stages need at least 280 rows of our size, and the seven that both passes' work would allow need 245. The main set spends 563 on its eleven. Theorem 13 is a bound at a given width of row. For hash chains, [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) bound the verifier's cost from below at a given signature size.

### Quorums

Section G pays for a separate signature from each of $t$ members. In this model, devices that build their key without a dealer need a number of rows that grows linearly with $t$.

**Theorem 14 (factor $t$).** Take an upper module whose nodes are all evaluated, before the first opening in that module, by members of the quorum or by the host. Take a child whose sets reach, between them, at most $N'$ nodes private to each member. If $`\sum_{j\le n_0}\binom{N'}{j}\le 2^{\lambda-\gamma}/(32t^2)`$, then some valid digest names a set of at least $t(n_0+1)$ nodes.

*Proof.* A node private to $i$ is evaluated by $i$, so it is private to nobody else. Let $S^{(i)}$ be the part of the honest set that is private to $i$. Its mass, the probability that a valid digest has the same part, is at most $\phi$ for device $i$.

By Lemma 11 with $2^a=16t$, this mass exceeds $16t2^{\gamma-\lambda}$ with probability at most $5.3/(16t)$. The probability that it does not, and that $|S^{(i)}|\le n_0$, is at most $`16t2^{\gamma-\lambda}\sum_{j\le n_0}\binom{N'}{j}\le 1/(2t)`$. Summed over $i$, the two are below 1, so some outcome has $|S^{(i)}|>n_0$ for every $i$. ∎

Suppose that the devices rebuild every module below the top while they sign, as in Theorem 12. Then the theorem applies with $N'=2^{17}$ at the work of one pass. For $t\le 8$ it gives $8t$ rows per stage. Honest digests are independent, so the large sets can all occur on one path, and a fixed circuit must have room for them.

At that work Theorem 12 forces nine stages, so at least seven lie between the top and the bottom. That makes at least $56t$ rows on those stages. We spend $51t$ on each of them, and $640t$ in all. At the work of both passes it forces only eight, and the six inner ones give $42t$ with $N'=2^{18}$. For $t\le 8$ these bounds are below the 640 rows of one of our signatures, so they show the growth in $t$ without ruling out a small quorum at that price. The best constant is open. If a child reaches only 177 nodes per member, as with our ladder, the bound rises to $28t$ per stage, against our $51t$.

At $t=1$ the binomial is that of Barak and Mahmoody's Theorem 6.11, and [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) find a similar linear growth for distributed provers with a random oracle. [Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241) and [Boneh et al.](https://eprint.iacr.org/2026/2142), in PRAWNS, do build threshold hash-based signatures without the factor $t$. Both rely on a dealer, and their keys are much smaller than a hypertree for $2^{64}$ messages.

### Detecting faults

Could a cheaper check replace the second pass? A wrong answer from a random oracle looks just like a right one, unless the same point is asked again.

**Proposition 15 (factor 2).** Let a signer always make $n_s$ oracle calls, padding with repeats of one dummy point, and release its output when there is no fault, except with probability $\epsilon$. Replace the answer to one uniformly chosen call by a uniform value, and let $f$ be the probability that it still releases. Then in a run without faults, the expected number of calls at points that are asked only once, and were not asked in making the key or any input that the signer is given, is at most $(f+\epsilon)n_s$.

*Proof.* Fix the number of the call, and sample the oracle lazily, with the key and the inputs first. If the call's point is new, its answer is a fresh uniform value with or without the fault, and the two runs agree until that point is asked again. So the event that the point is new, is never asked again, and the output is released has the same probability in both. Averaged over the number of the call, that is at most $f$, and the run without a fault releases nothing with probability at most $\epsilon$. ∎

A host can withhold caches, so a black-box signer that catches almost all such faults, and spends most of its calls on real work as our padded sessions do, repeats almost every call that setup did not make. For our scheme, those are the calls below the top level. This is the price of detection. Safety might cost less, since some undetected faults are harmless.

## J. Costs

### On the device

Building a coded ladder takes 225 hash calls: 177 for its nodes, 47 for their secrets and one for its subkey. A signature of the main set builds 321 ladders and one walk of 18,517 nodes. Over 200 messages, [the reference signer](../../code/signing/ladder-hypertree-signatures/reference/counts.out) averages 104,887 calls per pass, with a 99th percentile of 112,649.

The table shows how other sets trade the device's work against the verifier's. The last column is Section C's [cover bound](../../code/signing/ladder-hypertree-signatures/counts/cover.out) for the worst of $2^{30}$ keys at $q=2^{64}$.

| Ladder, heights and $(w,L,g_0)$ | Calls to verify | Calls per pass: signing; setup | Reply (kB) | Million cycles for two passes: signing; setup | Cover (bits) |
| --- | --- | --- | --- | --- | --- |
| Main set (C640) | 640 | 105,000; 231,000 | 37.6 | 249; 562 | 130.2 |
| Main set with shared roots | 630 | 111,500; 231,000 | 37.4 | 263; 563 | 130.2 |
| Coded, $(10,6^6,5^3)$, $(4,66,10)$ | 580 | 138,000; 231,000 | 34.2 | 332; 570 | 128.0 |
| Coded, $(12,8^5,7)$, $(4,86,10)$ | 454 | 351,000; 924,000 | 26.8 | 857; 2,278 | 127.8 |
| Skip set | 656 | 151,000; 192,000 | 27.6 | 324; 409 | 130.6 |
| Uncoded set, $(9,5^{11})$, $(3,89,8)$ | 849 | 127,000; 154,000 | 53.1 | 274; 333 | 146.5 |

All these sets meet the conditions of Section E, so Theorems 6 and 7 hold for each, with its own constants. The closest are the sets of 580 and 454 calls, where $\bar{p}$ is $2^{-128.08}$ and $2^{-128.03}$. For these two the factor 2.22 of Section F [becomes](../../code/signing/ladder-hypertree-signatures/counts/cover.out) 2.95 and 3.08, and for the second the factor 1.006 of Section E becomes 1.102. Across the table $\beta$ lies between $2^{-81.7}$ and $2^{-78.4}$. The uncoded set has the ladder $(1^{59};10)$, and its walk is long enough to keep 128 bits by the union bound alone, so its coded counterpart is the 657-call set of Section C. Shared roots cost the main set about 6,600 calls per pass. They also take the 454-call set to 453.

For the first two rows, the cycle counts come from running [the whole signer](../../code/signing/ladder-hypertree-signatures/device) on an emulated Cortex-M4 with no wait states. For the remaining rows we sum the cycles of [kernels run on an emulator](../../code/signing/ladder-hypertree-signatures/cortex-m/cycles.py). On the main set this method yields 250 and 570 million. All of this code is unmasked.

The table's figures exclude both the fingerprint and padding. Once both are included, each signing pass of the main set makes 127,953 calls and the two passes need 295 million cycles, all of them after the user's approval. At 64 MHz and with [a margin of 12%](../../conventions.md#timings), that is 5.2 s. With the fingerprint, the two passes of setup [take](../../code/signing/ladder-hypertree-signatures/device/run.out) 574 million cycles, or 10 s. The emulator's two models of flash with wait states multiply the signing cycles by 1.01 and 1.44. None of these counts includes recomputing $m$ from the displayed openings, with the checks of Section G, which Section H asks of each pass.

Padding makes the number of calls constant, as Section H requires. Cycle counts nonetheless vary, with a standard deviation of 1 million, because a try in a search is more expensive than a padding call. So an adversary who times the device sees more than a padded session allows. Over USB at 10 to 64 kB per second the reply is sent in 0.6 to 4 s. Over animated QR codes at 1 to 3 kB per second it needs 12 to 38 s.

The device needs little memory. In a walk, the four nodes that differ only in their oldest digit share their children, so each layer can overwrite the one below it, in 256 labels, or 4 kB. With the gate's tags, one chunk, two copies of the request, the subkeys and the stack, the signer takes 8.8 kB of RAM besides the transaction, and 21 kB of flash. The host's cache has 16 kB.

Restoring from the seed costs one setup for each account tried. A part that spends nothing still needs a valid signature, but it can use a *filler key*, whose seed is public. That key needs no protection, so it is enough to build the rows on the path, in [about 9,400 calls](../../code/signing/ladder-hypertree-signatures/reference/src/builds.rs).

### In the wallet proof

We put the verifier into [a hash-based proof system for BLAKE3 calls](../short-proofs/blake3-leaf-proof.md), with a soundness error of at most $2^{-132}$ per round. Besides its 640 calls, [a signature check](../../code/signing/ladder-hypertree-signatures/circuit_tests.out) takes 1,224 products, 2,369 dot gates (sums of eight products), 652 adders and 6,562 auxiliary 64-bit words, all of which fit in the space that the calls leave free. The interpolation is this cheap because the prover stores its witness in $\mathbb{K}$ and multiplies in a cubic extension of it. A prover over another field would have to emulate those multiplications. The skip set, with 16 more calls, needs no interpolation.

The table is for the whole wallet proof of a payment with two inputs and two outputs, [timed](../../code/signing/ladder-hypertree-signatures/payment_times.sh) on one core of an Intel Xeon 8375C. A pair of figures is for ledgers sized for 100 and for 50,000 transactions per second. The last column is what a recursive circuit spends to verify the proof. The baseline is two [walk signatures](walk-signatures.md) of 97 calls, whose keys may sign only $2^{12}$ times. The rows for the main set have the policy leaves of Section G, with seven seats, and the other rows have leaves of two keys. Sizes vary by about 1 kB from proof to proof. At the smaller scale each shape has room for 14 more calls than its circuit needs. In the tightest shape, and on a newer Xeon, the proof system's page gets 0.12 s and 1,228 calls for the first row.

| Signature checks | Calls in the circuit | Proving (ms) | Proof (kB) | Verifying (ms) | Memory (MB) | Calls to verify the proof |
| --- | --- | --- | --- | --- | --- | --- |
| Two walks | 681; 777 | 152; 159 | 72; 74 | 2.2; 2.5 | 50; 55 | 1,230; 1,253 |
| One, main set | 1,127; 1,223 | 198; 204 | 78; 80 | 3.5; 3.7 | 79; 83 | 1,350; 1,373 |
| Two, main set | 1,769; 1,865 | 242; 232 | 88; 89 | 4.8; 4.6 | 108; 109 | 1,509; 1,516 |
| One, shared roots (630 calls) | 1,115; 1,211 | 197; 206 | 79; 80 | 3.7; 3.5 | 79; 82 | 1,348; 1,372 |
| Two, shared roots (630 calls) | 1,745; 1,841 | 229; 230 | 87; 89 | 4.6; 4.2 | 106; 110 | 1,490; 1,515 |
| Two, 453 calls | 1,391; 1,487 | 204; 209 | 82; 84 | 3.7; 3.6 | 92; 91 | 1,407; 1,447 |
| One, uncoded set | 1,334; 1,430 | 196; 201 | 82; 83 | 3.0; 3.1 | 81; 84 | 1,402; 1,426 |
| Two, uncoded set | 2,183; 2,279 | 347; 324 | 88; 89 | 3.9; 3.7 | 129; 117 | 1,527; 1,534 |

So freeing the keys from a signing budget has a moderate price. A payment with two signatures of the main set takes about 1.5 times as long to prove as one with two walks, and about twice the memory.

Fewer calls buy little time within one size of this prover's tables. Two checks of 453 calls are only a tenth quicker than two of 630. But above 1,983 calls the tables and the code double in length. The circuit with two checks of the main set takes 230 ms in the largest shape below that step, and 320 ms in the smallest above it. Two such checks stay under the step, while two uncoded checks are past it, as are three checks, or two checks with four inputs and four outputs (2,228 calls, 337 ms). So coding saves proving time only for two signers, and the proofs with uncoded ladders are quicker to verify.

The signatures weigh less on recursion. Compared with the walks, verifying a wallet proof needs roughly 10% more calls with one check and 22% more with two. Using [merge proofs](../../code/shared/blake3-proof/stamp/src/lib.rs) similar to those in Section F of [the proof system's page](../short-proofs/blake3-leaf-proof.md), we merged 128 payments, first 16 proofs at a time and then 8. Per payment, merging occupies one core for 103 to 108 ms with walks, 106 to 108 ms with one check, 111 to 116 ms with two, and 115 to 116 ms with two uncoded checks. In every case the final proof for the block comes out at 67 kB, or 52 kB after an additional wrap.

### Against other hash-based signatures

All these schemes sign $2^{64}$ messages. The first four lines are from [Qin and Sun](https://eprint.iacr.org/2025/2236), who count hash evaluations, with every chain of SLH-DSA at full length. That is the case that a fixed circuit pays for, and [Setty](https://eprint.iacr.org/2026/1656) likewise puts SLH-DSA-128s at about 4,000 compressions. In our prover one SHA-256 compression costs about two calls.

| Scheme | Hashes to sign | Hashes to verify | Bytes |
| --- | --- | --- | --- |
| SLH-DSA-128s | 2,186,000 | 3,928 | 7,856 |
| SLH-DSA-128f | 105,000 | 11,870 | 17,088 |
| SPHINCS+C-128f | 123,000 | 5,315 | 14,904 |
| Qin and Sun's CEDRUS+C, two sets | 122,000; 245,000 | 2,605; 3,493 | 14,612; 10,476 |
| SPHINCS+C parts, tuned by us | 105,000; 134,000 | 1,037; 943 | not computed |
| The same, with a top-layer encoding | 104,000; 138,000 | 987; 899 | not computed |
| Coded ladders, one pass | 105,000; 138,000 | 640; 580 | 37,564; 34,192 |

The published sets also keep their signatures short, which we do not try to do, so the tuned lines are the fairer comparison. For these we [searched](../../code/signing/ladder-hypertree-signatures/counts/baseline.py) over WOTS+C and FORS+C, the one-time and few-time signatures of SPHINCS+C, with four-child trees and at most 231,000 calls of setup. The first tuned line has Winternitz parameter 2, and the second uses the top-layer encoding of [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889). We count in our own unit, use the textbook formulas for one key, and ignore the gates that route values. These sets need 1.5 to 1.6 times as many calls as ladders do, though one such check also stays under our prover's step.

On a Cortex-M4, the pqm4 benchmarks that [Saarinen](https://eprint.iacr.org/2024/367) quotes for SHA-2 come to about 7,500 million cycles for a signature of SLH-DSA-128s. For 128f they come to about 380 million, after a setup of only 15 million. They are for one pass at about 3,500 cycles per hash, against 1,180 per call in our emulation.

A key that signs fewer messages can be verified sooner. With our coded ladder we compute the following sets, each with 128 bits of cover by the union bound over $2^{30}$ keys. For them we take $\epsilon_0=16/\sqrt{q}$ in Section C, which keeps those 128 bits and [gives](../../code/signing/ladder-hypertree-signatures/counts/cover.out) $\Delta\le 2^{-152}$. Theorem 6 then holds with $\varepsilon\le 1.004\cdot 2^{-128}$ and $\beta\le 2^{-100.7}$. For comparison, the sets of [Kudinov and Nick](https://eprint.iacr.org/2025/2203) for $2^{20}$ to $2^{40}$ messages are tuned for size, and at Winternitz parameter 16 take 752 to 1,357 compressions.

| Messages | Heights | $(w,L,g_0)$ | Calls to verify |
| --- | --- | --- | --- |
| $2^{24}$ | $(10,7,7)$ | $(4,76,8)$ | 235 |
| $2^{32}$ | $(10,7,7,6)$ | $(4,80,8)$ | 290 |
| $2^{40}$ | $(10,6^5)$ | $(4,76,8)$ | 386 |

An error near $2^{-256}$ per query would need longer labels, seeds and randomizers, and a row would no longer fit in one call. Section 6 of [the quantum bounds on spend authority](device-authority-quantum.md) sizes sets with labels of 256 to 260 bits, at 1,195 to 2,143 rows of about 3.1 calls each.

## K. Lean and code

[The Lean files](../../lean/signing/ladder-hypertree-signatures) cover the following, without shared roots. Addresses are abstract, one label pads all unused slots, and the digest is any function that returns an index and digits.

- **Theorem 7** for coded ladders and classical adversaries, from the point where $K$ has been replaced by random functions and calls with foreign keys are refused (`CodedHypertree.Scheme.forge_le`). The game has Run, Release and all Up data, each head takes its least valid counter, and each reduction runs the forger once. The terms $\mathrm{Adv}^{\mathrm{prf}}$ and $V2^{-256}$ and the quantum case are argued on paper, as are Theorem 6 and Propositions 8 to 10, except for item 3 of Proposition 8 (`lonely_random`, and `main_lonely` for the bound $2^{-265}$ at the main set).
- **The scheme.** Honest signatures on coded ladders verify if the digest returns only indices that avoid the unused slots (`sign_verifies`), and a signature accepted under an honestly computed root falls into the cases behind Lemma 5, for coded and for skip ladders (`CodedHypertree.forge`, `SkipHypertree.forge`). Lemma 2 is `circuit_form`.
- **The main set** meets the hypotheses for any hash and any 20 distinct points (`main_shape`), such as those of the reference code (`main_words`), and takes 640 calls (`main_rows`). Its decoder has $\pi\le 2^{-128}$ and accepts at least one output in 752 (`main_pattern`, `main_valid`). The game can be lost: if the digest depends on the message alone, the device signs, and the paths of two messages cover that of a third, their signatures give a forgery (`splice_forges`, for messages on one index, with `main_splice` as an instance at the main set).
- **The cover term.** The first bound of Lemma 3 is `cover_bound_all`, in [the Lean for walks](../../lean/signing/walk-signatures). Numerical certificates bound the cover of one key before the $g_0$ zero bits, such as 122 bits for the main set (`main_cover`). The last two steps of Theorem 4 are `mean_variance` and `worst_key`, on finite probability spaces. The second moment, and with it the figure for the worst of many keys, is argued on paper and computed by a script.
- **Counts.** The counting step of Theorem 12 is `good_set_bound_nodes`. The count $t-f$ of Section G is `quorum`: given $t$ valid signatures on one message under strictly increasing seats, either at least $t-f$ honest seats approved, or one of the signatures in the witness is under an honest seat that did not.

[The code](../../code/signing/ladder-hypertree-signatures) has a reference signer and verifier in the format of Section B, and the scripts that evaluate our bounds. The reference signatures of the main set verify in real proofs, under [the circuit](../../code/shared/blake3-proof/auth/src/quorum.rs) of Section J. That circuit relies on the proof system's types to keep the weights of Lemma 2 in $\mathbb{K}$. The circuits for shared roots and for uncoded ladders serve to compare costs, and have their own bit layouts.

The signer comes in two versions with a common reply format. The first contains the two passes and a gate and nothing more, and it produces the counts with none of the other defenses in place. It does not ask for approval to generate a key, and it derives its tag key inside each pass, where the builder has access to it. [The second](../../code/signing/ladder-hypertree-signatures/reference/src/guarded.rs) implements Section H. It asks for approval of each session, records the request, puts the fingerprint in $par$, uses whole items, leaves the tag key with the gate and nobody else, and adds padding. It takes the approval, the gate's fresh key and the function that recomputes $m$ as arguments, so the display, the checks of Section G and the secret draw of that key belong to the device's firmware around it. [Its tests](../../code/signing/ladder-hypertree-signatures/reference/tests.out) inject over 32,000 single faults, on full ladders in each of the four forms, with short trees. Each session outputs a prefix of the honest output, at the honest call numbers. A fault that is the same in both passes is invisible to the gate, and faults of that kind changed what was released in 446 of 1,672 trials. [The firmware](../../code/signing/ladder-hypertree-signatures/device) returns the same replies, down to the byte. No part of this code runs in constant time.
