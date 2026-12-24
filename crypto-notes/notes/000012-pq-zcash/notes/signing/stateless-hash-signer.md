# A stateless hash-based signer built to be checked inside a proof

Tachyon authorizes each spend with a 64-byte signature under a rerandomized key, so that nobody can link two spends by one owner. An ordinary hash-based key cannot be rerandomized, but it can be hidden. A *device* holds the seed and signs when its user approves. A *host*, the untrusted computer that drives the device, then proves in zero knowledge that it has a valid signature under the key that owns the *note*, or coin, being spent. Neither key nor signature is published. [The chapter on signing](../../04-signing.md) sets this route beside the others.

That changes what makes a signature good. Its bytes never reach the ledger, but every hash that its verifier makes has to be proved. Here we tune a hash-based signer for that setting. It keeps nothing but a seed, its signatures have 17 kB, and a fixed circuit verifies one in 1,348 *hash calls*, or compressions of BLAKE3. The standard SLH-DSA-128s has signatures of 7.9 kB, but [Setty](https://eprint.iacr.org/2026/1656) counts about 4,000 compressions in a circuit for it.

We bound the probability of forgery in two ways: by a reduction to properties of the hash function (Theorem A), and directly, with the hash modeled as a random function (Theorem B). Both cover quantum attackers whose signing queries are classical, and who may clone devices and steal other users' seeds as they go. For $2^{30}$ keys that each sign $2^{64}$ times, Theorem B gives 126.99 bits against classical attackers and 62.49 against quantum ones, close to the 128 and 64 of a brute-force search for one hash value. (On this page, *bits* are $\log_2$ of the work at which a bound reaches 1, rounded down.)

Only Theorem B reaches that load. Theorem A gives 124.4 classical bits for one key, if BLAKE3's properties are as strong as a random function's. But it loses a factor of the number of keys, and it counts honest signing as the attacker's work, so against quantum attackers it is vacuous at $2^{64}$ signatures even for one key. Section 8 asks how much of the loss over keys can go without a random oracle.

## 1. The idea

We start from the SPHINCS+ scheme of [Bernstein et al.](https://eprint.iacr.org/2019/1086), in which a key is made of layers of Merkle trees, whose leaves are one-time keys. Each one-time key signs the root of one tree in the layer below. Those of the last layer sign *FORS keys*, which sign messages. A FORS key is a group of small Merkle trees over secrets, and it signs a digest by opening one secret in each tree, which it can safely do a few times. The message's digest also picks the FORS key, one of $2^{64}$ in our case, so the signer need not remember which it has used.

Most of the verifier's work is in the one-time keys. Here is a small one. Take four secrets and hash each three times, making four *chains* $x_3\to x_2\to x_1\to x_0$. The four *ends* $x_0$ are the public key. A message is four digits from 0 to 3, and to sign the digit $a$ we reveal $x_a$ of its chain. The verifier hashes it $a$ times and expects the end.

Anyone can hash a revealed value onward, and so lower a digit. SPHINCS+C, by [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), takes up a neat answer that goes back to Bos and Chaum and to Vaudenay (Section 10): accept only digits with a fixed sum, say 4. Then lowering one digit means raising another, which means hashing backward. The signer gets such digits by hashing the message with a counter, and trying counters until the sum comes out right.

A fixed sum also means that the verifier always makes exactly four steps. But they fall on different chains each time, and a circuit is fixed in advance. The plain circuit therefore lays out all twelve steps, and wastes eight. We lay out just four hash calls, which we call *rows*, and let the prover *route* the steps into them, chain by chain:

| Digits | Row 0 | Row 1 | Row 2 | Row 3 |
|-|-|-|-|-|
| (2, 0, 1, 1) | chain 0, $x_2\to x_1$ | chain 0, $x_1\to x_0$ | chain 2, $x_1\to x_0$ | chain 3, $x_1\to x_0$ |
| (0, 3, 0, 1) | chain 1, $x_3\to x_2$ | chain 1, $x_2\to x_1$ | chain 1, $x_1\to x_0$ | chain 3, $x_1\to x_0$ |

A row's output either feeds the next row or is the end of some chain, and the circuit pays for every choice that it offers. Our one-time keys have 64 chains, which would be a lot of choices. But early rows tend to finish early chains, and late rows late ones. So we wire each row to a *window* of only 15 ends. The signer, who is searching anyway, also skips the digests that do not fit the windows. Four in five of those with the right sum do fit.

The 64 digits of a random digest sum to 96 on average. We ask for 71, so that a layer needs only 71 rows. The signer takes about 1,400 tries to meet both the sum and the windows. Over twelve layers, routing cuts the verifier from 2,800 hash calls to 1,348. In exchange, each of the 852 rows makes a sixteen-way selection, among its 15 ends and the next row.

### What it costs and where it stops

Signing takes about $2^{17.2}$ calls. Our device computes each signature three times, as a check against faults, and the three *passes* take [334 million cycles](../../code/signing/stateless-hash-signer/device.out) on average, in 4.5 kB of RAM, on an emulated Cortex-M4. The ledger's proof of two signatures has 72 kB (Section 7). These are the parameters of [the tower design](../systems/tower-specification.md), which stacks four fixed levels of proof, and "the ledger" below means that design's. [The recursive design](../systems/recursive-design-specification.md), whose proofs anyone can merge, uses [a wider set](recursive-hash-signer.md), whose signatures have 29 kB and whose three passes take 451 million cycles.

In the ledger, an account has up to 16 *seats*, each holding a key, and a spend needs one or two of them. (One device may fill two.) To spend an honest note when too few seats have approved or been corrupted, a thief needs a forgery, or else a collision or a preimage in the ledger's hash. That is Proposition 1. Among its assumptions are that every accepted proof comes with its witness, and that seeds are derived and used as in Section 7. A circuit contains BLAKE3's code, so applying Theorem B inside a proof is a heuristic. Even with it, we have no usable quantum bound on theft from a busy ledger.

All the theorems need each one-time key to sign just one value. A fault during signing can break this, as [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) showed for the SPHINCS framework, and so can two builds of the firmware that sign differently under one seed, as [note 000011](../../../000011-bitcoin-upgrade/13-signing-devices.md#one-seed-pruned-in-two-ways) shows for two SHRINCS wallets of which only one prunes. Once one of our one-time keys has signed two values, an attacker can sign a third with it, such as the root of a tree of its own, which can then sign messages. [We compute](../../code/shared/one-time-key-reuse/two_uses.py) that signing the third value takes a median of about $2^{54}$ tries, and far fewer if many one-time keys have signed twice and the attacker picks the weakest. The three passes catch only some faults, and a single one can make our firmware send its seed (Section 9).

## 2. The scheme

A *word* has 64 bits and is little-endian. The table gives our parameters, though the proofs treat $n,n',v,d,h_l,k,t$ as symbols.

| Parameter | Value |
|-|-|
| Hash values and secrets | $n=128$ bits |
| Chains in a one-time key | $v=64$, each with positions 0 to 3 |
| Digest that a one-time key signs | $n'=2v=128$ bits, with digit sum $d=71$ |
| Heights of layers $l=0,\dots,11$, top first | $h_l=4,6,6,6,6,6,5,5,5,5,5,5$, with sum $h=64$ |
| A FORS key | $k=23$ trees of $t=256$ leaves |

### Functions

The constant $\mathsf{id}$ ties every hash to one parameter set and one ledger. It is the BLAKE3 hash of the following, in order:

1. The text "pq-sig128", which names this encoding, padded to 16 bytes.
2. The 32-byte *ledger identifier* $\mathsf{chain}$.
3. The bytes $`v,15,d,\log_2t,k,12,h_0,\dots,h_{11}`$, where 15 is the width of a window and 12 the number of layers, and then zeros up to byte 70.
4. The bytes $`b_0,\dots,b_{d-1}`$, where $b_j=\min(\max(\lfloor 64(2j+1)/(2d)\rfloor-7,0),49)$ is the first chain in the window of row $j$.

The scheme uses a hash function $H$ and a pseudorandom function $\Lambda$. For a 32-byte string $P$ and at most 120 words $w$, we put $H(P,w)=\mathrm{BLAKE3}(P\Vert\mathsf{id}\Vert w)$, with 32 bytes of output. For a 32-byte key $K$, $\Lambda(K;w)$ is the output stream of keyed BLAKE3 under $K$. Its input is $w$, padded to 8 words, and then the word 1.

### Addresses

Each hash in a key has its own address, so that one guess by an attacker can be aimed at only one target.

Layer $l$ has one-time keys $(l,\alpha)$ for $`\alpha<2^{h_0+\dots+h_l}`$. Each has $v$ chains, which run from a secret *start* $x_3$ down to an end $x_0$. The FORS keys have indices $`I<2^h`$, and $(I,i,J)$ is leaf $`J<t`$ of tree $`i<k`$ at index $I$.

Put $\mathsf{ad}(s,l,r)=s+16l+2^{14}r$, and call $s$ the *type*. An *address* $T$ is a pair of words $(\alpha,\mathsf{ad}(s,l,r))$ with $1\le s\le 7$. At type 1 it also has a chain index $`i<v`$. We define $\mathsf{Th}(P,T,M)$ as the first $n$ bits of $H(P,\alpha\Vert\mathsf{ad}\Vert M)$, with two exceptions: type 1 appends the word $2^i$ to the input, and type 4 keeps $n'$ bits. In the list of types, $\gg$ is a right shift.

| Type | Object | First word | $l,r$ | Honest message $M_T$ | Bytes |
|-|-|-|-|-|-|
| 1 | chain value $x_p$, for $p\le 2$ | $\alpha$ | $l,p$ | $`x_{p+1}`$ | 16 |
| 2 | first hash of the ends of key $(l,\alpha)$ | $\alpha$ | $l,0$ | the ends of chains 0 to 58 | 944 |
| 2 | leaf of key $(l,\alpha)$ | $\alpha$ | $l,1$ | that first hash, and the ends of chains 59 to 63 | 96 |
| 3 | tree node of height $j$ | $\alpha\gg j$ | $l,j$ | its children | 32 |
| 4 | digest $y$ that key $(l,\alpha)$ signs | $\alpha$ | $l,0$ | $(M,\gamma)$: the root below, and a counter word | 24 |
| 5 | FORS leaf $(I,i,J)$ | $I$ | $0,512i+J$ | its secret | 16 |
| 6 | FORS node of height $j$ | $I$ | $j,512i+(J\gg j)$ | its children | 32 |
| 7 | FORS key | $I$ | $0,0$ | the $k$ roots | 368 |

### Keys

A key comes from a 32-byte seed and a word $\mathsf{acct}$, which is 0 in the ledger. The subkeys $(K_1,K_2)$ are 64 bytes of $\Lambda(\mathsf{seed};\mathsf{acct},\mathsf{ad}(11,0,0),0,0,\mathsf{id})$. The public parameter $P$ is 32 bytes of the same expression with $\mathsf{ad}(11,0,1)$.

One-time key $(l,\alpha)$ cuts its $v$ starts from the stream $\Lambda(K_1;\alpha,\mathsf{ad}(9,l,0))$, and FORS tree $(I,i)$ cuts its $t$ secrets from $\Lambda(K_1;I,\mathsf{ad}(10,0,512i))$. The public key $\mathsf{vk}$ is the output of $H$ at the top node of layer 0. We keep all 32 bytes of it, so that it also commits to $P$.

One-time key $(l,\alpha)$ only ever signs one message $M$. That is the root of tree $\alpha$ of layer $l+1$ or, for $l=11$, the FORS key of index $\alpha$.

### Digits

A digest $y$ has two words $y_0,y_1$, and digit $i$ takes one bit from each: $a_i=y_0[i]+2y_1[i]$. It is the number of steps that the verifier makes on chain $i$. Let $\mathcal D$ be the set of digests with $\sum_ia_i=d$.

**Fact 1.** If $y,y'\in\mathcal D$ and their digits satisfy $`a'_i\le a_i`$ for all $i$, then $y'=y$, since the sums are equal.

When the steps are listed chain by chain, a chain $i$ with $a_i>0$ finishes in row $j=(a_0+\dots+a_i)-1$. The *windowed* set $\mathcal W\subset\mathcal D$ consists of the digests for which $`0\le i-b_j<15`$ for every such chain. We compute that a uniform digest lies in $\mathcal W$ with probability $\pi=2^{-10.46}$. This and the other computed figures of Sections 2 to 6 come from [one script](../../code/signing/stateless-hash-signer/figures.py).

The signer's counter $`\gamma^{*}(P,T,M)`$ is the least $`\gamma<2^{24}`$ with $\mathsf{Th}(P,T,(M,\gamma))\in\mathcal W$. If there is none, signing through that one-time key fails, and we take all its digits to be 0. For a random function this has probability below $2^{-17000}$. The cap of $2^{24}$ is not among the bytes that $\mathsf{id}$ hashes.

### Signing and verifying

$\mathsf{Sign}(o,m)$ takes a 32-byte message $m$ and a word $o$ of optional randomness. The ledger always uses $o=0$.

1. Take the randomizer $R$ as 32 bytes of $\Lambda(K_2;o,12,0,0,m)$, and compute the message's digest $\Delta=H(P,0\Vert 8\Vert R\Vert\mathsf{vk}\Vert m)$. We say that this input has *type 8*.
2. Read the index $I$ from word 0 of $\Delta$, and the leaves $`J_0,\dots,J_{k-1}`$ from the next $k$ bytes. In layer $l$, the one-time key above $I$ has number $`\alpha_l=I\gg(h_{l+1}+\dots+h_{11})`$.
3. Output $P$, $R$, and the secret and Merkle path of each leaf $(I,i,J_i)$. Then, for $l=11,\dots,0$, output the counter $`\gamma^{*}`$ in 4 bytes, the values $`x_{a_i}`$ and the Merkle path of key $(l,\alpha_l)$. That makes 16,736 bytes.

$\mathsf{Vf}(\mathsf{vk},m,\sigma)$ works upward.

1. Read $P$ from $\sigma$, and recompute $\Delta$ and the FORS key.
2. In each layer, compute $y$ from the root below and the counter, and require $y\in\mathcal D$. Walk each chain $i$ through positions $a_i-1,\dots,0$, hash the ends to a leaf, and climb to the root.
3. Accept if the last output of $H$ is $\mathsf{vk}$.

This takes 1,161 evaluations of $H$, which come to 1,348 calls when their common first block $P\Vert\mathsf{id}$ is compressed once. The verifier allows any word as a counter, as the circuit does, and it does not test the windows, which are there only so that honest signatures fit the circuit.

### The table of a key

A key fixes, for each address $T$ in range, an honest message $M_T$ and a value $V_T=\mathsf{Th}(P,T,M_T)$. We call all of these the key's *table*. At type 4 the message is $`M_T=(M,\gamma^{*})`$, and from now on $a_i$ means a digit of that $V_T$. (If $`\gamma^{*}`$ does not exist, we put $M_T=(M,0)$ and keep $a_i=0$.) The table has $2^{77.55}$ addresses, and computing it all, with the searches for counters, would take $2^{77.7}$ evaluations on average.

We give the attacker most of it for free. The *public* values are $P$, $\mathsf{vk}$, the counters, every $V_T$ of types 2 to 7, and every chain value $x_p$ with $p\le a_i$. A signature holds only $R$, public values and $k$ FORS secrets. We say that it *opens* those leaves, and we count them as opened even if $\mathsf{Sign}$ fails.

An *edge* is an address where the public part stops, so that $V_T$ is public and $M_T$ is not. It is either a chain address with $p=a_i$ or an unopened FORS leaf.

**Lemma 1 (encodings).** The map from $(T,M)$ to the input of $H$ is injective, and never gives an input of type 8. Distinct objects in the list of types have distinct addresses. The inputs of $\Lambda$ have type 11 under the seed, 9 or 10 under $K_1$, and 12 under $K_2$, and they are distinct for distinct uses.

*Proof.* Since $`s<16`$, $`l<2^{10}`$ and $`r<2^{50}`$, the second word determines $(s,l,r)$, and $s$ says whether the last word is $2^i$. In a FORS tree $`J<512`$, so $r$ determines $(i,J\gg j)$. At type 3, $(l,j,\alpha\gg j)$ names one node of layer $l$. ∎

## 3. Games

### Forgery

There are $N$ keys, with independent uniform seeds, and each seed serves one value of $\mathsf{acct}$. The attacker $\mathcal A$ gets $`(\mathsf{vk}_u,P_u)`$ for every key $u$. It may ask for $\mathsf{Sign}(u,o,m)$ on at most $Q$ distinct pairs $(o,m)$ per key. At any time it may also ask for $\mathsf{Corrupt}(u)$, which returns the seed. It wins with $(u,m',\sigma')$ if $\mathsf{Vf}$ accepts, and $u$ was never corrupted and never asked to sign $m'$. We write $\mathsf{Adv}$ for the probability that it wins.

This game already covers cloned and rolled-back devices. $\mathsf{Sign}$ is a function of the seed, $o$ and $m$ alone, so all exact copies of a device are the same oracle.

Our figures take $Q=2^{64}$, and *full load* means that every key signs that often. A device keeps no count, so nothing enforces this limit, but a signer that stores nothing would need $2^{81.2}$ calls to pass it. The *time* $\xi$ counts the calls of $\mathcal A$ and of the game together, at $2^{17.2}$ for each signature.

### Standard games

We use the games of the SPHINCS+ proof, from [Bernstein et al.](https://eprint.iacr.org/2019/1086) and [Hülsing and Kudinov](https://eprint.iacr.org/2022/346). A *tweakable hash function* maps $`\mathcal P\times\mathcal T\times\{0,1\}^{\mu}`$ to $`\{0,1\}^n`$, and its arguments are called the parameter, the tweak and the message.

Four of the games share a shape, marked SM for "single function, multiple targets". The game draws $P\in\mathcal P$ and keeps it hidden. A first stage $\mathcal B_1$ sets up the targets, by making $\nu$ classical queries to a challenge oracle on distinct tweaks $`T_1,\dots,T_{\nu}`$. A second stage $\mathcal B_2$, which may be quantum, then gets $P$, the queries and the first stage's state.

- **SM-TCR (target collisions).** The oracle is $\mathsf{Th}(P,\cdot,\cdot)$, and query $j$ is $(T_j,M_j)$. The goal is a pair $(j,M)$ with $M\ne M_j$ and $\mathsf{Th}(P,T_j,M)=\mathsf{Th}(P,T_j,M_j)$.
- **SM-PRE (preimages).** The oracle returns $\mathsf{Th}(P,T_j,x_j)$ for a uniform, hidden $x_j$. The goal is a pair $(j,M)$ such that $M$ has the same value under $T_j$.
- **SM-UD (undetectability).** The oracle is either that of SM-PRE or one that returns uniform $n$-bit strings. The advantage is that of telling which.
- **SM-DSPR (deciding whether a second preimage exists).** The oracle is that of SM-TCR. Let $`\mathsf{SP}_j`$ be 1 if $M_j$ has a second preimage under $T_j$, and 0 otherwise. The output is a guess $(j,b)$, and its advantage is how much it gains over always saying 1: $`\max(0,\Pr[\mathsf{SP}_j=b]-\Pr[\mathsf{SP}_j=1])`$.

A *collection* has one such function, or member, for each message length. In a game on one member, $\mathcal B_1$ also has a collection oracle, which evaluates any member at tweaks outside $`\{T_j\}`$. We also take SM-TCR for several members jointly. Our collection is $\mathsf{Th}$, read on the pairs $(T,M)$ whose length fits the type, and $\mathsf F$ is its member on 16 bytes.

There are three more games.

- **ITSR (interleaved target subset resilience)** says that it is hard to find a new message whose FORS leaves are all open. A keyed map $\mathsf{Map}$ sends messages to sets of leaves $`\{(I,i,J_i)\}`$. For each of $Q$ messages $M_j$, an oracle draws a key $R_j$ and returns it. The goal is a new pair $(R,M)$ with $\mathsf{Map}(R,M)\subseteq\bigcup_j\mathsf{Map}(R_j,M_j)$. For us the map is given by $\Delta$, the message is $(\mathsf{vk},m)$, and $P$ is uniform and given first.
- **PRF** is to tell $\Lambda(K;\cdot)$, cut to the length used, from a uniform function, by classical queries.
- **CR** is for a named algorithm to output a collision of BLAKE3.

### Swapping the counter

One of our targets does not fit these games. The signer finds a digest of type 4 by trying many counters under one tweak, and the challenge oracle allows only one query per tweak.

So we renumber the counters, making the right one always come first. If the search for $M$ would stop at counter 917, let 0 and 917 trade places. In general, let $\tau_M$ swap 0 and $`\gamma^{*}(P,T,M)`$ if that counter exists, and be the identity otherwise. The *swapped collection* $`\mathsf{Th}^{*}`$ is $\mathsf{Th}$, except that at type 4

```math
\mathsf{Th}^{*}(P,T,(M,\gamma))=\mathsf{Th}(P,T,(M,\tau_M(\gamma))).
```

This is again a collection, and a single query now gives the target: $`V_T=\mathsf{Th}^{*}(P,T,(M,0))`$. We write $`\mathsf{TCR}^{*}`$ for the advantage in joint SM-TCR on its six members, which is at most the sum for six single games.

The game is standard, but the function is our own. The swap moves the search into the function, so for our reduction it restates resistance to target collisions with a searched counter, and assumes no less than that.

## 4. Following a forgery down the tree

A forgery agrees with the key's table at the very top, since it ends in $\mathsf{vk}$. Follow it downward. If it ever parts from the table, it has either a second preimage of a public value or a preimage of an edge. If it stays with the table all the way to the FORS leaves, then either it has a preimage of an unopened leaf, or its digest selects only leaves that were already open.

**Lemma 2 (descent).** Let $\mathsf{Vf}$ accept $(m',\sigma')$ under the key $(\mathsf{vk},P)$. A procedure that reads only $\sigma'$, $m'$, public values and the digests $\Delta$ signed so far ends in one of four cases.

- *Top:* $\sigma'$ holds a parameter $P'\ne P$, and its last evaluation gives $\mathsf{vk}$.
- *Inner:* $\mathsf{Vf}$ evaluates $(P,T,M')$ to $V_T$, where $M_T$ is public and $M'\ne M_T$. At type 4, the two messages differ in their first parts, the roots.
- *Edge:* $\mathsf{Vf}$ evaluates $(P,T,z)$ to $V_T$ at an edge $T$.
- *Cover:* all $k$ leaves that the digest $\Delta'$ of $(m',\sigma')$ selects are opened.

*Proof.* Let $P'=P$, and suppose that we meet no Inner on the way. We show for $l=0,1,\dots$ that the root that $\mathsf{Vf}$ computes in layer $l$ is the table's, unless we stop at an Edge. For $l=0$ this is the verifier's last test.

An evaluation of type 3 or 2 with value $V_T$ has input $M_T$, as there is no Inner. So we descend from the root to the leaf of key $(l,\alpha_l)$, and find that all $v$ ends are the table's. Let $(M',\gamma')$ be the input from which $\mathsf{Vf}$ computed this layer's digest $y'\in\mathcal D$. If $M'=M$, the root below is the table's too, and we go on to the next layer.

Otherwise $y'\ne V_T$, and Fact 1 gives a least $i$ with $`a'_i>a_i`$. (If $`\gamma^{*}`$ does not exist, there is such an $i$ because all $a_i$ are 0 and $d>0$.) Now follow chain $i$ backward from its end. The verifier's step $p=0$ outputs $x_0$. If a step $`p<a_i`$ outputs $x_p$, then its input is the public $`x_{p+1}`$, and this is the output of the verifier's step $`p+1\le a'_i-1`$. So step $a_i$ outputs $`x_{a_i}`$, which is an Edge.

Below layer 11, types 7 and 6 lead in the same way to the table's values at the $k$ leaves $`(I',i,J'_i)`$. Either all are opened, which is Cover, or the least unopened one gives an Edge. ∎

Now split Edge into $\mathsf{Edge}^{\ne}$, where $z\ne M_T$, and $\mathsf{Edge}^{=}$, where $z=M_T$. *Hit* is Inner or $\mathsf{Edge}^{\ne}$: the forger has a second preimage. In $\mathsf{Edge}^{=}$ it has the secret itself, and we call this *Chain* or *Leaf* according to the type. A subscript $u$ adds that $\mathcal A$ wins on key $u$. So $\mathsf{Adv}$ is the probability of a win by Top, plus the sum over $u$ of the probabilities of $`\mathsf{Hit}_u`$, $`\mathsf{Cover}_u`$, $`\mathsf{Chain}_u`$ and $`\mathsf{Leaf}_u`$.

## 5. Fixed functions

Our first bound leaves BLAKE3 as it is, and charges each of these events to the games of Section 3. In a formula, the name of a game stands for the largest advantage among the algorithms that the proof builds for it. Each of them runs $\mathcal A$ once, with no rewinding, so $\mathcal A$ may be quantum. The first stages are fixed classical programs, and a second stage takes time about $\xi$. It adds to $\xi$ at most the work of about one signature, to rebuild the table along the forgery, and for $`\mathsf{TCR}^{*}`$ one more search of at most $2^{24}$ calls.

In the four games on $\mathsf F$, the second stage reads a table of up to $2^{82}$ bytes per key, which the first has stored. Once $R$ is uniform, a reduction also stores each pair $(o,m)$ with its randomizer, in under $2^{71}$ bytes. The number of targets $\nu$ is $2^{77.55}$ for $`\mathsf{TCR}^{*}`$, $kt2^h=2^{76.52}$ for SM-TCR and SM-DSPR on $\mathsf F$, and at most $2^{70.05}$, the number of chains, for SM-UD and SM-PRE. The generic values below do not depend on $\nu$, and taking them for BLAKE3 assumes the same of it.

**Theorem A (fixed functions).** Fix $\mathsf{id}$, and take $P$ as the parameter and $T$ as the tweak. With first stages that evaluate one key's table at most once,

```math
\mathsf{Adv}\le\mathsf{CR}+N(3\mathsf{PRF}+\mathsf{ITSR}+\mathsf{TCR}^{*}+2\mathsf{UD}_{\mathsf F}+\mathsf{PRE}_{\mathsf F}+\mathsf{DSPR}_{\mathsf F}+2\mathsf{TCR}_{\mathsf F}).
```

*Proof.* For Top, run the game from all the seeds. The last input of $\mathsf{Vf}$ and the top input of key $u$ differ in $P$, and both hash to $`\mathsf{vk}_u`$, so they are a collision. For the other events, fix $u$, stop if $u$ is corrupted, and run the other keys from their seeds. The sum over $u$ gives the factor $N$.

*Three PRF hops.* In game $G_1$ we make $(K_1,K_2,P)$ uniform. In $G_2$ we also make $R$ uniform for each pair $(o,m)$, and in $G_3$ all starts and FORS secrets. The inputs of $\Lambda$ are distinct by Lemma 1. A distinguisher can sign with its oracle and recompute the table along the forgery, so it can decide which of the four events occurred. The events are disjoint. Each hop tests the union of those that are left, and we then set one aside to be bounded in the new game. Writing $\Pr_i$ for probability in $G_i$, their total is at most

```math
3\mathsf{PRF}+\Pr\nolimits_1[\mathsf{Hit}]+\Pr\nolimits_2[\mathsf{Cover}]+\Pr\nolimits_3[\mathsf{Leaf}]+\Pr\nolimits_3[\mathsf{Chain}].
```

*Hit.* We make the whole table into targets for $`\mathsf{TCR}^{*}`$. The first stage draws $K_1$ and $K_2$ and asks $(T,M_T)$ at every address, from the bottom up, except that it asks $(T,(M,0))$ at type 4. Each message is a secret or is made of earlier answers, and the tweaks are distinct. The second stage runs $G_1$ from $K_1$, $K_2$ and $P$, and outputs the colliding input. At type 4 it outputs $`(M',\tau_{M'}(\gamma'))`$. Since $`\tau_{M'}`$ is its own inverse, $`\mathsf{Th}^{*}`$ maps this to $y'=V_T$, and $M'\ne M$.

*Cover.* Take $R$ from the ITSR oracle, once for each pair $(o,m)$. A leaf is opened exactly when it lies in some $\mathsf{Map}(R_j,M_j)$. The forger's pair $(R',(\mathsf{vk},m'))$ is new because $m'$ is.

*Leaf.* Here the reduction must know every secret, since any may have to be opened, so the forger only tells it what it already knows. We follow Theorem 38 of [Bernstein and Hülsing](https://eprint.iacr.org/2019/492), who saw how to use that: a forger that returns the very same preimage is evidence that there is no other.

Two reductions draw all the secrets, ask $(T,M_T)$ at the FORS leaves, and run $G_3$. Let $E^{=}$ and $E^{\ne}$ be the two kinds of Edge at a leaf. The first reduction outputs $(T,z)$, and wins SM-TCR on $E^{\ne}$. The second plays SM-DSPR. It outputs $(T,0)$ on $E^{=}$, and otherwise $(T_1,1)$, which neither gains nor loses. Its advantage is therefore at least $`\Pr[E^{=}]-2\Pr[E^{=},\mathsf{SP}_T]`$.

To bound the last term, fix a leaf $T$, its value $V_T$, everything else that is drawn, and a history that ends at $(T,z)$. The unopened $M_T$ entered that history only through $V_T$, so it is uniform on the preimages of $V_T$. If there are two or more, $z=M_T$ is no likelier than $z\ne M_T$. So $`\Pr[E^{=},\mathsf{SP}_T]\le\Pr[E^{\ne}]`$, and $`\Pr[E^{=}]\le\mathsf{DSPR}_{\mathsf F}+2\mathsf{TCR}_{\mathsf F}`$.

*Chain.* We would like to plant a preimage challenge at every chain edge, but SM-PRE needs a uniform input, and an edge's input may itself be a hash. As in [Barbosa et al.](https://eprint.iacr.org/2023/408), further hops make it uniform. Let $E\supseteq\mathsf{Chain}$ be the event of an Edge at a chain, which public values decide.

The digits of a one-time key depend only on the layers below it, so we may define games from the bottom up. In $G_4$, chains with $a_i\le 1$ start from a uniform $x_2$. In $G_5$, those with $a_i=0$ start from a uniform $x_1$ instead. Signing still works, as it needs no value above $`x_{a_i}`$. For the hop from $G_3$ to $G_4$, the first stage takes $x_2$ of these chains from the SM-UD oracle at position 2. It takes everything else, the searches included, from the collection oracle of $\mathsf{Th}$. The hop to $G_5$ does the same at position 1.

In $G_5$, each chain edge has a uniform $M_T$ that is used nowhere else. So we take its $V_T$ from the SM-PRE oracle, and $E$ yields a preimage. In each of these reductions the second stage, which has $P$, computes $\mathsf{vk}$ and every $\Delta$ itself. ∎

### Generic values

To get a number from Theorem A, we assume that each game is as hard for BLAKE3 as it is for a random function. We call these the *generic values*. The one for ITSR depends on the probability $X$ that $Q$ signatures have opened all the leaves of a fresh digest. If $g$ of them fell on its index, each of its $k$ leaves is open with probability $1-(1-1/t)^g$. So, with $\mathrm{Bin}$ for the binomial distribution,

```math
X=\sum_g\mathrm{Bin}(g;Q,2^{-h})\,(1-(1-1/t)^g)^k=2^{-129.29}.
```

| Game | Classical, in time $\xi$ | Quantum, with $q$ queries |
|-|-|-|
| SM-TCR, single or joint | $\xi/2^n$ | $32(q+\frac12)^2/2^n+16q^2/\vert\mathcal P\vert$ |
| SM-UD | $\xi/2^n$ | $12q/2^{n/2}$ |
| SM-DSPR | $\xi/2^n$ | $32q^2/2^n$ |
| SM-PRE | $2\xi/2^n$ | $3\mathsf{TCR}+\mathsf{DSPR}$ |
| ITSR | $\xi X$ | $q^2X$ |
| PRF | $\xi/2^{128}$, from BLAKE3's 128-bit security target | $12q/2^{128}$, from its 256-bit key |

For collisions we take $\mathsf{CR}=\xi^2/2^{257}$ in every classical figure.

The classical values agree, up to constants, with Table 2 of [Bernstein et al.](https://eprint.iacr.org/2019/1086), Section 8 of [Hülsing and Kudinov](https://eprint.iacr.org/2022/346) and Table 1 of [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055). Those tables cover all algorithms, and some entries are conjectured or are for one target. For the algorithms built here, whose first stages reach $H$ only through their oracles, the values have a short proof.

**Fact 2.** Let $H$ be a uniform function, let $n'=n$, and let $\mathcal A$ be classical. Then the algorithms in the proof of Theorem A have at most the classical values in the five games on $H$, with $\xi Q2^{-256}$ added for ITSR.

*Proof.* The attacker and $\mathsf{Vf}$ make fewer than $\xi$ evaluations of $H$ in all. In SM-TCR, SM-PRE and ITSR, whether a second stage wins is decided by one of them, which $\mathsf{Vf}$ made on the forgery. (At type 4 it is the evaluation at $(M',\gamma')$. Finding $`\tau_{M'}`$ only renames it.) An input names one tweak. Given $P$ and the first stage's queries and answers, $H$ is uniform at every input that the oracles did not read.

- *SM-TCR.* Under a tweak $T$ the oracles read only $M_T$ or, at type 4, pairs with first part $M$. A winning input is none of these, since at type 4 it has another first part. So each evaluation wins with probability at most $2^{-n}$.
- *SM-UD.* Draw the uniform strings, the $x_j$ and $H$ independently. The other oracle is the same with $H$ overwritten at the points $(T_j,x_j)$. The run with uniform strings never reads the $x_j$, so each of its evaluations meets such a point with probability at most $2^{-n}$, and until then the two runs agree.
- *SM-PRE.* Pass to uniform strings in the same way. They are independent of $H$, so each evaluation then hits its target with probability $2^{-n}$.
- *SM-DSPR.* This is the classical half of [the theorem in note 000011](../../../000011-bitcoin-upgrade/appendices/h-second-preimages.md), which holds for any number of targets.
- *ITSR.* Unless a pair $(R_j,M_j)$ was evaluated before $R_j$ was drawn, which has probability at most $\xi Q2^{-256}$, the $Q$ digests are a uniform list that can be drawn in advance. The digest of any other pair is independent of the list, and is covered with probability $X$. ∎

With these values, the bracket in Theorem A is $`11.4\,\xi/2^{128}`$. That gives **124.4 bits for one key, and 94.4 for any of $2^{30}$ keys**. The drop of 30 bits is the proof's price for treating each key separately, and is not an attack. The figures would be 0.3 lower with the constant 2 that Drake et al. have for SM-TCR, or 0.5 lower with six single games in place of the joint one.

These figures do not charge for the first stages. Counted as time, those would add about $2^{-46}$ per key to the bound. Honest signing does count in $\xi$, so every $2^{64}$ signatures, under whichever keys, add about $2^{-43}$ to the bracket, which is then multiplied by $N$. That is harmless for one key, but the bound for $2^{30}$ keys is vacuous past $2^{77}$ signatures in all, well short of full load.

The quantum values are from Table 1 and Lemmas 3 and 5 of Hülsing and Kudinov, and from [Bernstein and Hülsing](https://eprint.iacr.org/2019/492). They are stated for a random $\mathsf{Th}$, and count queries to the function rather than to the challenge oracle. Note 000011 proves the one for SM-DSPR for many targets, and the one for ITSR is a conjectured order of growth.

Our $`\mathsf{Th}^{*}`$ is not a random function even if $H$ is. At type 4 and counter 0 its values lie in $\mathcal W$, so one query to it there meets the target $1/\pi=2^{10.46}$ times as often. For the algorithm built here, the value for SM-TCR still holds for queries to a random $H$. Fix all that the first stage's oracles read, and mark each other input whose output starts with the target of its tweak, as in the proof of Theorem B. With $n'=n$, an input is marked with probability at most $2^{-n}$, and a win needs $\mathsf{Vf}$ to evaluate a marked one, as in Fact 2. So Lemma 3 of Section 6 gives $4q^2/2^n$, with the classical evaluations counted in $q$.

If we carry the values over, counting calls of $H$ and neglecting $\mathsf{CR}$, which for a random function is of order $q^3/2^{256}$, we get 58.9 bits for one key. For $2^{30}$ keys we get only 29.4, because the value for SM-UD is linear in $q$. Honest calls count in $q$ too, so the first bound is vacuous near $2^{42}$ signatures, and the second at once. For quantum attackers at full load we need another argument.

## 6. Random functions

Now let $H$ and $\Lambda$ be independent uniform functions of their whole inputs. To apply the result to the real signer, one must assume that our unkeyed and keyed uses of BLAKE3 behave this way, as [the page on hash modes](../systems/hash-modes.md) discusses.

The attacker has unlimited time, and makes $q$ quantum *queries* and $c$ classical *evaluations* of the two functions. The count $c$ includes the 1,161 evaluations that verify the forgery. It omits *free* evaluations, which repeat one that $\mathsf{Vf}$ makes on an answer of $\mathsf{Sign}$, with that answer's key and message.

By Lemma 2, a forger has to find a special input: a secret that it has not been shown, or a new input whose output lands on a target. Such inputs are rare, and since every input of $H$ carries $P$ and an address or type, they stay rare as keys are added. So we quietly take them out of the functions. After that no forgery can succeed, and the attacker notices the change only by touching one of them. When it corrupts a key, we put that key's secrets back, and so we never have to guess which key it will attack.

This extends the work of [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115), who study tight classical security of hash-based signatures under adaptive corruption, to FORS and to quantum queries.

### Hiding a set of inputs

We need two lemmas. The first says that an attacker barely notices a change to inputs that it cannot find. Its quantum term is the one-way to hiding theorem (Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904)), which bounds the effect of the change by the probability that a measured query lies in the changed set. Our set moves as the game goes on, so we keep the game's state in registers, as in Theorem 1 of [Jaeger](https://eprint.iacr.org/2024/797). [Pan and Zeng](https://eprint.iacr.org/2023/1682) and [Cojocaru, Garay and Song](https://eprint.iacr.org/2023/798) give related bounds.

**Lemma 3 (hidden sets).** A game draws its randomness $\omega$ at the start, and a run has a classical history $\theta$ that only grows. In worlds 0 and 1, the game's own answers are the same function of $(\omega,\theta)$. The oracles are also functions of $(\omega,\theta)$, and the two worlds' oracles agree outside a set $S(\omega,\theta)$. Suppose that free evaluations miss $S$. Suppose also that in world 1, for each $j$, the $j$-th query lies in $S$ with probability at most $\lambda$ if it is measured, and so does the $j$-th evaluation that is not free. Then for every event $E$,

```math
\sqrt{\Pr\nolimits_0[E]}\le 2q\sqrt{\lambda}+\sqrt{\Pr\nolimits_1[E,\text{ no evaluation in }S]+c\lambda}.
```

*Proof.* Halt both runs at the first evaluation in $S$, and let $E'$ be the event "$`E`$ or halt", so that $\Pr_0[E]\le\Pr_0[E']$. Keep $\omega$ and $\theta$ in registers. The two halting runs now differ only in their queries. Let $\psi_j$ be the state of run 1 before query $j$, and let $\Pi_S$ project onto queries in $S$. On $\psi_j$, the two query operators differ by a vector of norm at most $2\Vert\Pi_S\psi_j\Vert$. This is at most $2\sqrt{\lambda}$, since halting only removes branches. Replacing the queries one by one, we find that the final states are within $2q\sqrt{\lambda}$ of each other. Finally, run 1 halts with probability at most $c\lambda$. ∎

### The unluckiest key

The second lemma concerns Cover. A list of digests *covers* a digest if it opens all of that digest's leaves. A key's signatures cover a share $X$ of all digests on average. But $\mathcal A$ sees the digests before it picks a key, and it will pick the one with the largest share. So we need the shares to be concentrated, and they are, because each is an average over $2^h$ FORS keys.

**Lemma 4 (cover).** For each $u\le N$, let $f_u$ be the share of digests covered by a list of $Q$ uniform digests. Put $\eta_1=1-(1-1/t)^g$ and $\eta_2=1-2(1-1/t)^g+(1-2/t)^g$, and let

```math
X_2=\sum_g\mathrm{Bin}(g;Q,2^{-h})\,(\eta_1/t+(1-1/t)\eta_2)^k.
```

Then for every $\vartheta>X$,

```math
\mathbb E\max(\vartheta,\max_uf_u)\le\vartheta+\frac{N2^{-h}X_2}{4(\vartheta-X)}.
```

*Proof.* One list's share is $f=2^{-h}\sum_IY_I$, where $Y_I$ is the product, over the trees of index $I$, of the share of opened leaves. Given the number $g_I$ of digests on each index, all trees are independent. With $g=g_I$, one leaf is opened with probability $\eta_1$, and two given leaves of a tree with probability $\eta_2$. So $\mathbb EY_I=X$ and $\mathbb EY_I^2=X_2$.

Two indices compete for the same digests. The mean of $Y_I$ given $g_I$ rises with $g_I$, while that of $`Y_{I'}`$ falls, because $`g_{I'}`$ is then binomial with $Q-g_I$ trials. By Chebyshev's sum inequality their covariance is at most 0, and so $`\mathrm{Var}\,f\le 2^{-h}X_2`$. Now use $\max(f-\vartheta,0)\le(f-X)^2/(4(\vartheta-X))$, take means, and sum over $u$. ∎

For our parameters, $X_2=2^{-229.2}$.

### The bound

Roughly, $\varepsilon_1$ is the probability that one guess finds a key of $\Lambda$ or an unused randomizer, $\varepsilon_2$ is the probability that one input of $H$ holds a secret or lands on a target, and $\varphi$ allows for two keys that coincide in some part.

**Theorem B (random functions).** Fix $\mathsf{id}$, and put

```math
\varepsilon_1=\max(2^{-192},N2^{-256}),\qquad\varepsilon_2=\mathbb E\max(2^{1-n},2^{-n'},N2^{-256},\max_uf_u),\qquad\varphi=5N^22^{-257}.
```

Then in the forgery game, with its adaptive corruptions,

```math
\sqrt{\mathsf{Adv}}\le 2q(\sqrt{\varepsilon_1}+\sqrt{\varepsilon_2})+\sqrt{c(\varepsilon_1+\varepsilon_2)+\varphi}.
```

*Proof.* We rewrite the game with its randomness drawn in advance, and then use Lemma 3 twice.

*World 0: the real game.* Call an input an *honest point* if some key may use it. For $\Lambda$, these are the inputs of Lemma 1 under $`\mathsf{seed}_u`$, $`K_{1u}`$ and $`K_{2u}`$. For $H$ at types 1 to 7, they are the $(P_u,T,M_T)$, and at type 4 we include $(M,\gamma)$ for every counter $\gamma$. At type 8, they are the $`(P_u,R_u(o,m),\mathsf{vk}_u,m)`$ for all $o$ and $m$. Let $\omega$ consist of these independent draws:

- the seeds;
- an output for each honest point of $\Lambda$, which fixes the subkeys, the $P_u$, the secrets and the randomizers $R_u(o,m)$;
- an output for each honest point of $H$ of types 1 to 7;
- uniform functions $\Lambda_0$, $H_0$ and $H'$, of which $H'$ gives the outputs at honest points of type 8.

Let $\Lambda$ and $H$ be $\Lambda_0$ and $H_0$ overwritten at the honest points, with ties going to the least $u$.

To compare this with the real game, evaluate the real functions in the same order. As long as the points are new, their values are fresh. By Lemma 1 they are new if the seeds are distinct, and likewise the $K_1$, the $K_2$ and the $P$. At type 8, $H$ is uniform because the choice of honest points does not depend on $H_0$ or $H'$. So world 0 is the real game unless two keys share one of those four values or their $\mathsf{vk}$. That has probability at most $\varphi$, and we halt if it happens.

*World 1: hiding the seeds, subkeys and randomizers.* This world overwrites $\Lambda_0$ only for corrupt keys. At type 8 it overwrites $H_0$ only at *released* points, which are those that have been signed and all those of corrupt keys. $\mathsf{Sign}$ and $\mathsf{Corrupt}$ still answer from $\omega$. The two worlds agree outside the set $S_1$ of the remaining honest points of $\Lambda$ and of type 8.

The halt on equal seeds or subkeys only removes branches, so we may ignore it in bounding $\lambda$. Run 1 then reads the seed and subkeys of $u$ only once $u$ is corrupted, and reads $R_u(o,m)$ only once its point is released. Until then they are uniform, given the history and the point asked. A point of $\Lambda$ is in $S_1$ only if its key is one of the $N$ that go with its type. A point of type 8 fixes $u$ and $m$, and its 256-bit randomizer must match one of $2^{64}$ values, one for each $o$. So Lemma 3 applies with $\lambda=\varepsilon_1$.

*Lists of digests.* Until $u$ is corrupted, only $\mathsf{Sign}$ reads new values of $H'$ under $P_u$, at no more than $Q$ points. So we may draw a list of $Q$ digests for each $u$ in advance, give the $j$-th new point the $j$-th entry, and draw the rest at corruption. Let $\mathsf{pub}$ consist of these lists, the public values, and the outputs at all honest points of type 4.

*World 2: hiding the secrets and the targets' preimages.* Give each input $\mathbf x$ of $H$ a *target set* $Y(\mathbf x)$, of the outputs that would help a forger.

- At the top address, under any $P$, it is the set of all the $`\mathsf{vk}_u`$.
- At another address of key $u$ where $V_T$ is public, it is the set of outputs that start with $V_T$.
- At type 8 under $P_u$, it is the set of digests that list $u$ covers.
- Everywhere else it is empty.

These sets depend only on $\mathsf{pub}$. We now draw $H_0(\mathbf x)$ in two steps, which leave it uniform. First *mark* $\mathbf x$ with probability $\vert Y(\mathbf x)\vert2^{-256}$. If it is marked, draw its output uniformly from $Y(\mathbf x)$. Otherwise give it the output $Z(\mathbf x)$, where $Z(\mathbf x)$ is uniform outside $Y(\mathbf x)$ and is drawn for every $\mathbf x$, marked or not. Since $Z$ avoids the targets, it gives them away, and that is why they may depend only on $\mathsf{pub}$, which holds no secret.

An honest point of types 1 to 7 is *released* if its message is public or opened, if it has type 4, or if its key is corrupt. World 2 answers released points as world 1 does, and all other points by $Z$. The two worlds agree outside the set $S_2$ of unreleased points that are marked or are honest points of types 1 to 7. Free evaluations are at released points, so they miss both $S_1$ and $S_2$.

Run 2 never reads a mark. Nor does it read a FORS secret, or a chain value above $`x_{a_i}`$, before its release, and these are independent of $\mathsf{pub}$ and $Z$. So, given $\mathsf{pub}$, the history and $\mathbf x$, the probability that $\mathbf x\in S_2$ is at most $2\cdot2^{-n}$ at types 1 and 5, where it may be marked or may hold the secret. Elsewhere it is at most $\vert Y(\mathbf x)\vert2^{-256}$. Taking the mean, Lemma 3 applies with $\lambda=\varepsilon_2$.

*No forgery is left.* Suppose that $\mathcal A$ wins in run 2 with no evaluation in $S_2$. Then $\mathsf{Vf}$ got the answers of world 1, whose $H$ has the table's values at all honest points of types 1 to 7, so Lemma 2 applies. Each of Top, Inner, $\mathsf{Edge}^{\ne}$ and Cover gives an evaluation at an unreleased point $\mathbf x$ with output in $Y(\mathbf x)$, so that point is marked. (For Top it is unreleased because the $`\mathsf{vk}_u`$ are distinct, and for Cover because $m'$ was not signed.) $\mathsf{Edge}^{=}$ gives an evaluation at an unreleased honest point. All of these lie in $S_2$, so there is no such win.

Write $\Pr_i$ for the probability of a win in world $i$. Lemma 3, for worlds 1 and 2 and then for worlds 0 and 1, gives

```math
\sqrt{\Pr\nolimits_1}\le 2q\sqrt{\varepsilon_2}+\sqrt{c\varepsilon_2},\qquad\sqrt{\Pr\nolimits_0}\le 2q\sqrt{\varepsilon_1}+\sqrt{\Pr\nolimits_1+c\varepsilon_1}.
```

We also have $\mathsf{Adv}\le\Pr_0+\varphi$. The theorem follows by using $\sqrt{(a+b)^2+z}\le a+\sqrt{b^2+z}$ twice. ∎

### What the bound gives

Take $N=2^{30}$ and $Q=2^{64}$. Then $\varepsilon_1=2^{-192}$ and $`\varphi<2^{-194}`$, and Lemma 4 with $\vartheta=2^{-127}$ gives $\varepsilon_2\le 2^{-127}+2^{-137.8}$. So the bound gives **126.99 classical and 62.49 quantum bits**, and it reaches 1/2 at 125.99 and 61.99. The number of keys has almost no effect, and honest signing is not charged at all. [Note 000011](../../../000011-bitcoin-upgrade/appendices/g-many-keys.md) bounds forgery for SHRINCS by the same method and with the same reading of bits. It proves strong unforgeability, also under corruptions, and gets 127.0 and 61.7 for $2^{27}$ keys. The quantum figure is lower because the secret seeds there have 128 bits, with each guess tied to one key by a public seed.

Past $2^{64}$ signatures per key, the FORS keys fill up and the bound decays.

| Signatures per key | $2^{64}$ | $2^{65}$ | $2^{66}$ | $2^{68}$ | $2^{70}$ |
|-|-|-|-|-|-|
| Classical bits | 126.99 | 119.5 | 108.2 | 80.3 | 46.4 |
| Quantum bits | 62.49 | 58.7 | 53.1 | 39.1 | 22.2 |

The seeds need to be longer than the hash values, because a guess at a seed carries no $P$ and so tests all $N$ keys at once. With 128-bit seeds, $\varepsilon_1$ becomes $N2^{-128}$, the probability of a generic guess at any one of them. A single key would still have 126.4 classical and 61.7 quantum bits. For $2^{30}$ keys the figures would fall to 97.99 and 47.99, with $\varphi$ about $2^{-69}$.

## 7. Inside the proof

The device only signs. The host then proves a statement $\mathsf S$, whose witness holds $r_0=2$ signatures. We want a false spend under $\mathsf S$ to give a win in the forgery game, although the verifier is now a circuit, an account may have several keys, and a device derives many keys from one secret.

### Routing

Each row makes one chain step. The prover names the chain $i$ by a *tag* $2^i$, and says where the output goes by a four-bit *selector*. The step's position then comes for free: a row that finishes a chain has position 0, a row that feeds it has position 1, and one that feeds that has position 2.

We still have to force the right steps. For the digits (2, 0, 1, 1) of Section 1, chains 0, 2 and 3 need a step to position 0, only chain 0 needs one to position 1, and none needs one to position 2. As bit masks, these three sets are simple functions of the digest. So three XORs of tags check all the chains at once.

In full, a layer has wires for the digest $y$ and for the values $`\mathsf{end}_0,\dots,\mathsf{end}_{63}`$ that enter its leaf. Each row $j=0,\dots,d-1$ has a value $`\mathsf{in}_j`$, a word $`\mathsf{tag}_j`$ and four bits $`\mathsf{sel}_j`$. Let $\chi_j$ be 1 if $`\mathsf{sel}_j=15`$, which means "feed the next row", and 0 otherwise. Put $`\zeta_j=\chi_j\chi_{j+1}`$, with $\chi_d=\zeta_d=1$. The row's position is $p_j=\chi_j+\zeta_j$, and its one call gives $`\mathsf{out}_j`$, the first $n$ bits of $`H(P,\alpha\Vert\mathsf{ad}(1,l,p_j)\Vert\mathsf{in}_j\Vert\mathsf{tag}_j)`$. The constraints are these.

1. $`\chi_j\zeta_{j+1}=0`$.
2. If $\chi_j=1$, then $`(\mathsf{out}_j,\mathsf{tag}_j)=(\mathsf{in}_{j+1},\mathsf{tag}_{j+1})`$. Otherwise $`(\mathsf{out}_j,\mathsf{tag}_j)=(\mathsf{end}_i,2^i)`$, where $`i=b_j+\mathsf{sel}_j`$.
3. The XORs of the tags with $p_j=0$, 1 and 2 are $y_0\vee y_1$, $y_1$ and $y_0\wedge y_1$ respectively.
4. $y\in\mathcal D$.

**Lemma 5 (routing).** Every solution of the constraints gives chain values from which $\mathsf{Vf}$, on the digest $y$, computes these ends. Conversely, if $y\in\mathcal W$, then any chain values give a solution, with the ends that $\mathsf{Vf}$ computes from them.

*Proof.* By (1), $`\chi_{d-1}=0`$, and no three consecutive rows have $\chi=1$. So row $j+p_j$ is the first from $j$ on with $\chi=0$, and positions fall by one on the way to it. By (2), these rows share one tag $2^i$, and they walk $`\mathsf{in}_j`$ through positions $p_j,\dots,0$ of chain $i$ to $`\mathsf{end}_i`$.

The mask for position $p$ in (3) has bit $i$ set exactly when $a_i>p$. All tags are powers of 2, so if $a_i>0$, some row has tag $2^i$ and position $a_i-1$. Take its input as the value for chain $i$. If $a_i=0$, take $`\mathsf{end}_i`$.

For the converse, list the verifier's $d$ steps chain by chain. A chain with $a_i>0$ finishes in row $j=a_0+\dots+a_i-1$, and $i-b_j$ lies between 0 and 14 because $y\in\mathcal W$. ∎

The verifier's other calls need no routing, since they are fixed up to index bits and the order of siblings. This is the ledger's circuit. Lemma E.1 of [the page on the tower's block proof](../short-proofs/short-tower-block.md) covers a plainer one, in which the prover also supplies the positions.

One could also do without routing, and choose other one-time keys to suit a plain circuit. [We compute](../../code/signing/stateless-hash-signer/figures.py) the costs of two such choices, though better ones may exist. Against the first, which signs as fast as ours, routing saves a third of the calls.

| One-time keys | Calls in the circuit | Signature | Relative signing work |
|-|-|-|-|
| Ours, routed | 1,348 | 17 kB | 1 |
| Ours, unrouted | 2,800 | 17 kB | about 1 |
| 122 chains of one step, in eleven layers | 1,985 | 26 kB | about 1 |
| Groups of four secrets, opening one in each | 1,744 | 50 kB | 1.4 |

The 852 selections are missing from these counts. To see what they cost, [our program](../../code/signing/stateless-hash-signer/circuit/) builds the complete statement $\mathsf S$ with routing and without, on [our proof system for BLAKE3](../short-proofs/blake3-leaf-proof.md), with hiding proofs and a soundness error below $2^{-132}$ per round. Once the selections are added, the circuit's products other than its calls triple, yet routing still cuts the proving time in half. We timed on one core of a Xeon 8375C.

| Circuit for $\mathsf S$ | Calls | Fastest proof | Time for a proof of 96 kB |
|-|-|-|-|
| Routed | 2,720 | 104 kB in 0.27 s | 0.40 s |
| Unrouted | 5,624 | 112 kB in 0.51 s | 1.26 s |

The ledger has a proof system of its own, in which [the proof of $\mathsf S$](../short-proofs/short-tower-block.md) has 72 kB and [takes 0.1 s](../../code/systems/tower-specification/times.out) on the same processor. It is sized for a soundness error of $2^{-132}$ per round by [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). With published bounds in place of Theorem 1(b) there, the wallet's proofs have a weaker guarantee, of 37 to 46 bits per round (Section 6 of [the page on folded openings](../short-proofs/folded-tower-openings.md)).

### Quorums

Since the signatures are hidden anyway, a threshold needs no special signature scheme. An account commits to a small Merkle tree of keys, and $\mathsf S$ checks signatures from enough different leaves.

The ledger's hashes are $`\Psi_j(w)=\mathrm{BLAKE3}(\mathsf{name}_j\Vert\mathsf{chain}\Vert w)`$, for distinct 32-byte constants $`\mathsf{name}_j`$. As $\mathsf{chain}\ne\mathsf{id}$, they share no input with $H$. An account's key is $\mathsf{avk}=\Psi_1(\mathsf{thr},\mathsf{root},\mathsf{aux})$, which hashes a threshold, the root of the tree of seats, and the account's other fields. The tree has depth 4 and uses $\Psi_0$, with 0 standing for an empty subtree. The leaf at a seat is $\Psi_2(\mathsf{vk},\mathsf{uw})$. Here $\mathsf{uw}$ is the *upgrade word*, a field reserved for a later change of signature scheme, on which $\mathsf S$ puts no other constraint. We call $\mathsf{avk}$ *honestly made* if an honest party computed it from all its leaves.

The statement $\mathsf S$ has $r_0$ *slots*, and requires that:

- $\mathsf{avk}$ opens as above, with $\mathsf{thr}\le r_0$;
- each slot has a valid signature on the same message $\mathsf{msg}$, under a key whose leaf has a path to $\mathsf{root}$;
- the seat numbers rise strictly over the first $\mathsf{thr}$ slots.

So quorums are at most 2 of 16, and every proof pays for two signatures. When an account is enrolled, equal keys and thresholds above $r_0$ are refused.

**Lemma 6 (quorums).** A witness of $\mathsf S$ for an honestly made $\mathsf{avk}$ holds valid signatures on $\mathsf{msg}$ under the keys of $\max(1,\mathsf{thr})$ distinct seats, or gives a collision or a preimage of 0. Conversely, any set of between $\max(1,\mathsf{thr})$ and $r_0$ members can fill the slots.

*Proof.* Compare each hash input with the honest one, from $\mathsf{avk}$ down. Unless we find a collision, $\mathsf{thr}$ and $\mathsf{root}$ agree, and each path follows the honest tree. If a path enters an empty subtree, some hash has output 0. Otherwise each slot ends at the leaf of its seat, with that seat's key. The first $\mathsf{thr}$ slots exist and have distinct seats. For the converse, sort the members by seat and repeat the last. ∎

The threshold, seats and keys appear only in the witness, whose shape is fixed. To hide them, the commitments must be hiding and the proof [zero-knowledge](../zero-knowledge/masked-proof-hiding.md). Our results here are about theft, and use neither property.

### Derived seeds

The forgery game gives each key an independent seed, but a real device derives all of its seeds from one 32-byte *master* $s_0$. The account with label $\ell$ has the secret $\mathsf{sk}=\Psi_3(s_0,\ell)$, and signs with $\mathsf{seed}=\Psi_4(\mathsf{sk},5,1)$. We assume that $s_0$ enters only $\Psi_3$, that $\mathsf{sk}$ enters only $\Psi_4$, and that $\mathsf{seed}$ enters only $\Lambda$. In the ledger, $s_0$ is itself derived from the user's seed by cSHAKE256. That is one more hop of the same kind, provided that the user's seed keys nothing else.

Section 7 of [the tower design's specification](../systems/tower-specification.md) has three more uses for these secrets. It computes the upgrade word from $\mathsf{sk}$ under another tag, it computes one other field of the account from $\mathsf{sk}$, and it derives a second child from the user's seed, for the transparent pool (Zcash's public coins). The lemma on further uses in Section 5 of [the end-to-end analysis](../systems/tower-design-end-to-end.md) extends Lemma 7 to these. The specification leaves that other field to the transparent pool, so the lemma assumes that the pool reads $\mathsf{sk}$ only through hashes under those tags, and never reads the signing seed.

In the *derived game*, $N_0$ devices have independent uniform masters. The attacker opens up to $N_1$ accounts on each, by naming a device and a label. It may see $\Psi_3(s_0,\cdot)$ at arguments that are not labels, which a tag word tells apart, and $\Psi_4(\mathsf{sk},\cdot)$ anywhere but at $(5,1)$. It may corrupt a device, which gives it $s_0$, and from then on it runs that device itself. It may also corrupt any account on its own, which gives it that account's $\mathsf{sk}$. It wins by forging for an uncorrupted account on an uncorrupted device.

**Lemma 7 (derived seeds).** In the derived game:

(a) Theorem A holds with $N=N_0N_1$ and two more PRF terms per key, for $\Psi_3$ and $\Psi_4$ keyed by their secret argument.

(b) Let $\Psi_3$ and $\Psi_4$ be random functions too, and let $N$ bound the number of accounts plus devices. The masters need only have min-entropy $\kappa\le 256$, and be independent of each other, of $\mathcal A$ and of the functions. Then Theorem B holds with a third term $\varepsilon_0=N2^{-\kappa}$ beside $\varepsilon_1$ and $\varepsilon_2$, and with $\varphi$ raised by $N^2(2^{-\kappa}+2^{-256})$.

*Proof.* (a) Fix a device, and an account by its place in the order in which they are opened there. Replace that device's $\Psi_3(s_0,\cdot)$ by a uniform function, and then that account's $\Psi_4(\mathsf{sk},\cdot)$. Each reduction takes the other outputs that $\mathcal A$ may see from its oracle.

(b) First use Lemma 3 to hide $\Psi_3(s_0,\cdot)$ for every uncorrupted device. After that only the game reads those values, so the $j$-th account can take the $j$-th of $N$ values drawn in advance. World 1 then hides $\mathsf{sk}$ as a fourth kind of key, beside the seed and the two subkeys. ∎

For one key, part (a) gives 124.2 bits, or 124.1 with the hop for cSHAKE256. To allow for that hop in part (b), we take cSHAKE256 as random too. A device has 256 labels for accounts of its own, so $N=2^{30}$ allows for $2^{22}$ devices in part (a), and for 256/257 of that in part (b), which counts the devices too. Accounts shared among several devices have free labels, and for them nothing caps $N_1$.

### From theft to forgery

A transaction publishes commitments to its notes and to their *owners* $\Psi_5(\mathsf{avk},\mathsf{blind})$, where $\mathsf{blind}$ is derived from a viewing key. The wallet makes two kinds of proof. One ties each commitment to the nullifiers shown, which mark notes as spent. The other proves $\mathsf S$, which opens the commitment to one $\mathsf{avk}$ and checks signatures on a message that binds it. Wallet proofs are verified inside *batch* proofs, and batches inside the block proof. So the signatures lie three proofs deep, and we reach them through two results from elsewhere in these notes.

**(I1) Accepted proofs have witnesses.** An attacker on the ledger can be turned into an attacker $\mathcal B$ on an *ideal ledger*, which accepts a proof only if its maker or $\mathcal B$ hands over a witness. This applies to a game, such as that of theft below, in which public data and honest parties' records decide whether the attacker wins. Each level of proof costs an additive loss and one use of the random-oracle heuristic.

That is Theorem 1 and Section 5 of [the analysis of the tower](../recursion/short-proof-tower.md). For the two lower levels it uses Theorem 5 of [the page on the inner protocols](../short-proofs/tower-inner-protocols.md), which covers classical attackers. The heuristic is granted there only for the tower's own circuits, on the grounds that they interpret no program, and that neither they nor their interactive verifiers evaluate a hash on the inputs from which their own challenges are derived. The result also needs the circuits to be correct.

**Assumption (decoding).** Fix one set of circuits and verifiers. There are explicit decoders, of a given size, that turn a satisfying assignment of each circuit into what that circuit is meant to check:

- for the block proof, accepted batches that hold every listed statement, with a listed *anchor*, or state of the ledger, for each statement about nullifiers;
- for a batch, its 2,048 accepted wallet proofs;
- for a wallet proof, a witness of its statement.

Moreover, a circuit's check of a lower proof makes the tests and the tagged hash calls that the inner protocols prescribe.

This is assumption (Dec) of [the end-to-end analysis](../systems/tower-design-end-to-end.md), at these three levels. Theorem 1 of [the page on machine checks](../systems/proof-tower-machine-checks.md) derives the decoders from a mechanical check of the circuits, for Lean's versions of the relations and with no bound on size. It assumes that the check accepts the circuits, and we get that answer by running the check as compiled code.

For the second result, call a note *honest* if an honest party recorded it under an honestly made $\mathsf{avk}$.

**(I2) Signers saw the note.** Let a transaction show the nullifier of an honest note. From its witnesses and the honest records, a fixed program finds a collision or a preimage of 0, or else two things hold. One of its instances of $\mathsf S$ opens that note's $\mathsf{avk}$. And every honest key that signed that instance's $\mathsf{msg}$ did so in a run that displayed this transaction and this note, at some value.

The reason is that a nullifier hashes all of a note but its value. So it fixes the owner, and hence $\mathsf{avk}$, while $\mathsf{msg}$ fixes the commitments that the device recomputed from the notes that it displayed. Theorem 3(a) and (b) of [the base ledger](../systems/hash-signature-ledger.md), a simplified form of the tower design, prove this for accounts with one key, and Lemma 7 of the end-to-end analysis carries it to our ledger and its quorums.

Call a seat *corrupt* unless its key is that of an uncorrupted account on an uncorrupted device. A seat has *approved* if its key signed in a run that displayed this transaction and this note. A *theft* is the event that a transaction with an honest note's nullifier has been accepted although, at the end of the game, fewer than $\max(1,\mathsf{thr})$ of the account's seats are corrupt or have approved. We count seats rather than devices. One approval counts for every seat that holds the key, which is why enrollment refuses equal keys. The attacker may end the game as soon as the transaction is accepted.

**Proposition 1 (theft).** Let honest devices derive and use their secrets as in the derived game, sign only in runs whose display their user approved, and compute $\mathsf{Sign}$ exactly, on at most $Q$ messages per key. Let the witnesses in the ideal ledger of (I1) be those of the wallet's statements, as the assumption on decoding gives them. Then in that ledger, and given (I2), the probability of a theft is at most $\mathsf{Adv}$ in the derived game, plus the probability of finding a collision or a preimage of 0.

*Proof.* The forger runs $\mathcal B$, the validators, the hosts and the devices' checks, and it asks $\mathsf{Sign}$ whenever a user approves. A witness of $\mathsf S$ needs signatures, but no statement's witness holds $s_0$, $\mathsf{sk}$ or a seed, so the forger has the true witness for every honest proof. Suppose that there is a theft, and that no collision or preimage of 0 turns up. Then (I1) gives the witnesses, and (I2) an instance of $\mathsf S$ for the note's account. By Lemma 6, its witness has valid signatures on $\mathsf{msg}$ under the keys of $\max(1,\mathsf{thr})$ seats. One of these seats is not corrupt and has not approved. Had its key signed $\mathsf{msg}$, then by (I2) it did so in a run that displayed this transaction and note, and the seat would have approved. So that signature is a forgery. ∎

For the device of the specification, $\mathsf{Adv}$ is for the derived game with the further uses above. Lemma 5 is the part of decoding $\mathsf S$ that concerns the routed steps. The forger never simulates a proof, so the attacker gains nothing by copying or altering one. Whatever is accepted still has a witness.

The words "at some value" matter. Proposition 1 alone would allow a note worth 100 to be burned when its owner approved spending 1. That the displayed value is the true one follows from the uniqueness of notes, which depends on other transactions and their proofs of unspent history. For a mined note it is Lemma 8 of the end-to-end analysis, from Theorem 2(b) of the base ledger.

### Which bound applies

Theorem A bounds this forger with no further idealization, though $\xi$ now counts $\mathcal B$ and all the honest parties. Theorem B does not apply as it stands, because the forger runs circuits that contain BLAKE3's code. To use it, we assume that the forger wins no more often than Theorem B allows for its number of evaluations. This heuristic is separate from those of (I1), and the end-to-end analysis calls it H5.

With it, the three levels' losses, a generic bound on collisions and Theorem B add up to a classical bound on theft of 126.4 bits (row 4 in Section 7 of that analysis). That is for $2^{30}$ accounts and devices in all, at full load, with 256-bit seeds, and for the error of $2^{-132}$ per round that the polynomial-multiplier test and our bounds on folded openings give at each level. The sum counts all parties' calls to ideal hashes, and does not charge for the reductions' time. Each level's heuristic assumes nearly as much as it delivers, so what the sum adds is a check on the parameters: at that error, and with its hash taken as ideal, no level is weaker than the signer.

Appendix B of [the analysis of the tower](../recursion/short-proof-tower.md) extends these heuristics to quantum attackers. From proof sketches, it estimates 48 bits for theft at this depth if there are no honest payments, or up to 58 on optimistic assumptions. At 100 payments per second its bound is vacuous, or nearly so, unless every level is masked. With masking, and batches that are never published, the optimistic assumptions give 54 to 58 bits.

## 8. Many keys from fixed functions

Theorem A loses a factor $N$ because a reduction can plant its challenge in only one key, and must hope that this is the one attacked. With challenges in every key it would know no seed, and could not answer the first $\mathsf{Corrupt}$. Two changes to the scheme let the reduction know every seed. They take the factor $N$ off target collisions only, so they pay off only if the games that keep the factor are assumed to be stronger. Each reduction still runs the attacker once, so the attacker may be quantum.

### A setup value

The challenge that a reduction plants for Hit is the parameter $P$, which has to come from the seed. Suppose instead that the parameter is a public value shared by all keys.

In this variant, the text in $\mathsf{id}$ names the variant and all its widths. After $\mathsf{id}$ and the ledger identifier are fixed, an ideal source draws 32 uniform bytes $\rho$, and reveals nothing else. This *setup value* is built into the firmware, and never taken from a host. In place of $\mathsf{id}$, $H$ now reads the BLAKE3 hash of $\mathsf{id}$ and $\rho$, while $\Lambda$ is unchanged.

We take $\rho$ as the parameter and $(P,T)$ as the tweak. That gives one function for all keys, of the kind in Construction 7 of [Bernstein et al.](https://eprint.iacr.org/2019/1086) Let $\widehat{\mathsf{TCR}}$ be the advantage in joint SM-TCR for $`\mathsf{Th}^{*}`$ read in this way. It is a separate assumption from $`\mathsf{TCR}^{*}`$. The other games are averaged over $\rho$.

**Lemma 8 (second preimages).** Let $`\eta=\sum_u\Pr[\mathsf{Hit}_u]`$ in the real game, with any number of corruptions.

(a) $`\eta\le N(\mathsf{PRF}+\mathsf{TCR}^{*})`$.

(b) With a setup value, and a first stage that evaluates $N$ tables, $`\eta\le\widehat{\mathsf{TCR}}+N\,\mathsf{PRF}+N^22^{-257}`$.

*Proof.* Part (a) is in the proof of Theorem A. For (b), $\mathcal B_1$ draws all the seeds, runs $\Lambda$ itself, and asks for the targets of every key as in the step Hit. Then $\mathcal B_2$ gets $\rho$, runs the real game, and can answer every corruption. The tweaks are distinct unless two of the $P_u$ agree. A distinguisher that compares $P_u$ with the earlier ones bounds this by $\mathsf{PRF}+(u-1)2^{-256}$ for each $u$. ∎

The secrets do not depend on $\rho$, so one seed under two setup values would reuse them. A seed may therefore be used with only one. If $\mathcal A$ can choose $\rho$ among $g$ draws, all bounds grow by a factor $g$. The first stage builds every table before $\rho$ is known. With derived seeds, part (b) therefore covers only a set of accounts fixed before $\rho$, such as those under each device's own 256 labels, and not shared accounts. Then $N$ counts the whole set, opened or not, and the term $N\,\mathsf{PRF}$ triples, for distinguishers that take time about $N$ rather than $\xi$.

### Compressing chains

That leaves Chain and Leaf, where the forger returns the honest secret, and a reduction that knows every seed learns nothing. But suppose that each step of a chain sheds some bits. Then a value has many preimages, and a forger that finds one will rarely find ours. Any other is a second preimage, which is Hit again. [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) argue this way for Lamport keys with long secrets (their Corollary 5), and [Boschini, Dahari, Naor and Ronen](https://eprint.iacr.org/2023/1754) use such chains so that a signer can prove that a signature was forged.

In this variant, for some $\delta\le 64$, the value $x_p$ has $n+\delta p$ bits and a FORS secret has $n+\delta$. The step to position $p$ keeps $n+\delta p$ bits of $H$, and $V_T$ is all of them. The verifier checks the widths. Inputs are padded with zeros to 5 words, so a step is still one call. In place of $\mathsf F$ the collection has three members $\mathsf F_0,\mathsf F_1,\mathsf F_2$. The member $\mathsf F_p$ maps $n+\delta(p+1)$ bits to $n+\delta p$, under the chain addresses with position $p$ and, for $p=0$, the addresses of FORS leaves. With that change, Lemmas 1, 2 and 8 still hold. In SM-UD on a member, the uniform strings have the width of its output.

**Theorem C (compressing chains).** Allow any number of adaptive corruptions, with or without a setup value, and let $\eta$ be as in Lemma 8. Take SM-UD for $\mathsf F_1$ and $\mathsf F_2$, and SM-DSPR for $\mathsf F_0$, $\mathsf F_1$ and $\mathsf F_2$, each on one key. Then

```math
\mathsf{Adv}\le\mathsf{CR}+3\eta+N(8\mathsf{PRF}+\mathsf{ITSR}+6\mathsf{UD}+3\mathsf{DSPR}).
```

*Proof.* Top is as in Theorem A, Cover costs $2\mathsf{PRF}+\mathsf{ITSR}$ for each key by the two hops to $G_2$, and Hit costs $\eta$. It remains to bound $`\mathsf{Edge}^{=}_u`$ in terms of $`\mathsf{Edge}^{\ne}_u`$. The latter events lie in $`\mathsf{Hit}_u`$, so their probabilities sum to at most $\eta$.

Fix $u$, stop if it is corrupted, and run the other keys from their seeds. Two PRF hops make its $(K_1,K_2,P)$ and its secrets uniform, and the two SM-UD hops of Theorem A then lead to a game $G'$. Both events can be decided in every hop, because $M_T$ at an edge is an oracle's answer or is drawn by the reduction. In $G'$, every edge has a uniform $M_T$ that enters the history only through $V_T$. So we can apply the step Leaf once for each $\mathsf F_p$, with $\mathcal B_1$ building and storing the table, and get

```math
\Pr\nolimits'[\mathsf{Edge}^{=}_u]\le 3\mathsf{DSPR}+2\Pr\nolimits'[\mathsf{Edge}^{\ne}_u].
```

Each of these two probabilities is within $2\mathsf{PRF}+2\mathsf{UD}$ of the real one, and their weights are 1 and 2. ∎

### What is gained

Take $N=2^{30}$, a setup value and $\delta=64$. With every game at 128 bits, Theorem C gives 93.6 bits, against 94.4 for Theorem A, since the terms that keep $N$ dominate.

Those terms are not tied to the width $n$, though. PRF concerns $\Lambda$, which has a 256-bit key and appears in no circuit. ITSR shrinks as we add FORS trees. SM-UD generically has as many bits as the input of $\mathsf F_1$, here 256. SM-DSPR has advantage 0 when each output of a step has two or more preimages. Almost all functions that compress sufficiently have this property (Theorem 11 of [Bernstein and Hülsing](https://eprint.iacr.org/2019/492)), but for BLAKE3 no test can confirm it.

We therefore consider the *wider hypotheses*. The first is that $\mathsf{ITSR}$ is $\xi X$ for every $X$, no matter how small. The second is that $\mathsf{PRF}$, and in Theorem C also $\mathsf{UD}$ and $\mathsf{DSPR}$, are below $\xi/2^{165}$, a level low enough to absorb the factor $2^{30}$ and the constants. Both exceed BLAKE3's 128-bit target, the first once $X$ is below $2^{-128}$. For PRF, the hypothesis covers only the distinguishers in the proofs, and these query only the signer's inputs, fewer than $2^{69}$ under any single key of $\Lambda$. The limit is important because $\Lambda$ first compresses each input to a 256-bit chaining value. Below that many inputs, a generic search for any one of these values requires at least 187 bits.

We also raise $k$ from 23 to 30, which makes $X=2^{-161.4}$, so that $\Delta$ takes 38 bytes of BLAKE3's output stream. Then [we compute](../../code/signing/stateless-hash-signer/figures.py) that **Theorem C gives 126.2 bits for $2^{30}$ keys**, with independent seeds, signatures of 24,800 bytes and 1,413 calls, if $\widehat{\mathsf{TCR}}$ is $\xi/2^{128}$ for the targets of all the keys together. Without the setup value it gives 96.4. Honest signing still counts in $\xi$, and at full load it alone brings the bound to about $2^{-15}$.

Two other pages use wider values instead. [The wider set](recursive-hash-signer.md) keeps the factor $N$ and makes every term smaller, at 1,663 calls and 29 kB. For $2^{30}$ keys, its version of Theorem A gives 121.7 bits if the PRF has 165 bits on the signer's inputs, the other games have the generic values for their widths, and its search for a message digest succeeds often enough. [The page on many keys](hash-signer-many-keys.md) widens only the values that may have to stay secret.

## 9. Limits

### When a one-time key signs twice

Everything above rests on each one-time key signing a single digest. Suppose that the toy key of Section 1 signs both (2, 0, 1, 1) and (0, 3, 0, 1). Its chains are then public up to the digitwise maximum (2, 3, 1, 1), and anyone can sign (1, 2, 1, 0), which has the right sum and lies below it. Lemma 2 fails, and every theorem with it.

With 64 chains, the attacker has to search for a message whose digest lies below the maximum. It takes that message to be the root of a tree of its own, which is the *grafting* attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). They build on [Groot Bruinderink and Hülsing's](https://eprint.iacr.org/2016/1042) analysis of one-time signatures that sign two messages. [We compute](../../code/shared/one-time-key-reuse/two_uses.py) the classical cost of this search against our parameters, for two digests uniform on $\mathcal D$. The median is about $2^{54}$ tries, and for one such key in a hundred it is under $2^{46}$.

### Two builds on one seed

Every secret descends from calls that read $\mathsf{id}$. So if two parameter sets share a seed but differ in what $\mathsf{id}$ hashes, then short of a collision they call $\Lambda$ on distinct inputs, and their keys are independent after the first PRF hop. The width $n$, the length of a chain and the formats enter $\mathsf{id}$ only through its text, so changing any of them needs a new text.

But nothing binds the *code* to $\mathsf{id}$. A second build of the firmware might search for counters in another order, or compute a different root somewhere below layer 0. Its signatures would still verify, yet one-time keys in every layer could sign two digests, and an attacker who sees the signatures can pick the weakest. The same script gives the median cost of a forgery in that case, including the search for a message that lands under the weak key.

| Messages signed by both builds | 1 | $2^7$ | $2^{16}$ | $2^{32}$ | $2^{64}$ |
|-|-|-|-|-|-|
| Median classical work to forge | under $2^{49}$ | under $2^{44}$ | under $2^{40}$ | under $2^{36}$ | about $2^{35}$ |

So all builds must sign alike, bit for bit. Test vectors can catch a difference, but cannot rule one out.

### Faults

A fault can cause this damage too. If it strikes while the device is computing a sibling subtree, it alters a root that the layer above goes on to sign. $\mathsf{Vf}$ still accepts what comes out, and the device cannot catch the fault by verifying the signature it has produced. [Genêt](https://eprint.iacr.org/2023/042) examines faults like these in SPHINCS+ and advises redundancy. Our device makes three passes, compares them piece by piece, and sends only what agrees. We [injected faults](../../code/signing/stateless-hash-signer/device_faults.out) into the emulated device. Flipping one bit of a tree node in one or two of the passes made it refuse every time. When the same bit was flipped in all three, as a stuck memory bit or a changed bit of code would do, a one-time key signed a second digest each time.

The passes do not stop simpler faults in our firmware. One skipped instruction in the loop that sends the signature makes it run on and send the seed. One flipped bit of a register can put words of the seed on the screen even when the user declines, as in 24 of 19,200 runs. Redirecting one return gets the firmware to sign a request the user turned down. If a bit of the message flips after approval, the message is signed with the flipped bit. A refusal, or how long a run lasts, also gives away whether a fault was *ineffective*, one that left its target unchanged. An attacker who clears one bit of the seed in each of 256 approved runs learns the seed this way, and the same fault during 256 exports of the public key works too. This is [Clavier](https://doi.org/10.1007/978-3-540-74735-2_13)'s ineffective fault attack, and it needs a fault that reliably clears the chosen bit. [Dobraunig et al.](https://eprint.iacr.org/2018/071) show on AES that noisy ineffective faults also get past redundant computation. A run that a fault stops midway leaves the seed in RAM. This firmware has no memory protection, and a glitch at a reset gets the seed even from the guarded firmware of [our AES signer](aes-signature-residue-tail.md) (Section 7 there).

### What else the theorems need, and leave out

Our device computes $\mathsf{vk}$ and $P$ itself, in each pass. The digest $\Delta$ depends on both and the randomizer $R$ on neither, so a host that could supply them could steer the digest. For $\mathsf{vk}$, hashing it into $R$ would prevent this. But $P$ must never come from the host, because the digits that a one-time key signs depend on $P$, while the starts of its chains do not. Each false $P$ would make our one-time keys sign new digits, and every digit 3 would give away a start of the true key, until the host had enough to sign a root of its own.

Side channels are outside the theorems, and $Q$ must count every run that leaks anything about its $\Delta$. As stated, the theorems also allow the seed no other use at type 11, not even under a second $\mathsf{id}$, and the specified device makes none.

The theorems do not give strong unforgeability. Nor do they bind a signature to one message under a maliciously chosen key, one of the further properties that [Cremers et al.](https://eprint.iacr.org/2020/1525) study. And the signature is hidden from the ledger but not from whoever proves $\mathsf S$, who also sees the keys and the threshold.

## 10. The bounds side by side, Lean and related work

The table collects the bits that [we compute](../../code/signing/stateless-hash-signer/figures.py) from each bound, with $Q=2^{64}$. Except for Theorem B, the first two columns of figures take the games at about 128 bits. The last two columns are for $2^{30}$ keys.

| Bound | One key | $2^{30}$ keys | Wider hypotheses | Quantum |
|-|-|-|-|-|
| Theorem A | 124.4 | 94.4 | 94.9 | vacuous (58.9 for one key) |
| Theorem A without the swap (sketch) | 109.9 | 79.9 | | |
| Theorem B | 126.99 | 126.99 | | 62.49 |
| Theorem C, with a setup value and $k=30$ | | 93.6 | 126.2 | 60.7 |

For Theorem C, the second column takes ITSR at $\xi/2^{128}$. Its quantum figure carries over the quantum values of Section 5, with PRF and SM-UD at the length of their secret inputs, SM-DSPR at 0, and $\mathsf{CR}$ neglected.

The second line shows what it would cost to assume SM-TCR of $\mathsf{Th}$ itself. For each one-time key, the reduction guesses a uniform counter $`\gamma<2^{18}`$ and takes $(M,\gamma)$ as the target, losing a factor $2^{18}$. It also pays the probability that some $`\gamma^{*}`$ is larger, which for a random function is $2^{-204}$ per key. Guessing among all $2^{24}$ counters avoids that term, and costs 6 more bits.

Outside Theorem B, honest signing counts as work, so an entry of $b$ bits is vacuous past about $2^{b-17.2}$ signatures in all. It takes about 111 bits to reach full load on $2^{30}$ keys. The entries do not charge for first stages, which make up to $2^{108}$ calls for $2^{30}$ keys. Counted as time, these would add at most about $2^{-16}$ to a classical bound, or $2^{-2}$ without the swap.

### Lean

[The Lean development](../../lean/signing/stateless-hash-signer/) contains versions of Lemmas 1 to 8 and of Theorems A to C. The bounds on forgery are proved for general parameters, Lemma 1 for ours, and Lemma 5 for our 64 chains. It also checks every figure in the table except the quantum figure for Theorem C, evaluating the formulas with the games' values substituted (`num_forge_one`, `num_win_wide` and the like).

Theorem B is `random_fn_bound`. At our parameters, for $2^{30}$ keys and $Q=2^{64}$, it gives $\sqrt{\mathsf{Adv}}\le 2^{-62.49}q+\sqrt{2^{-126.99}(c+1161)}$ (`random_fn_bound_bits`). Here $c$ leaves out the verifier's 1,161 evaluations on the forgery, and an evaluation is free once the history shows that the verifier makes it on an answer of $\mathsf{Sign}$. The attacker has finite registers and a pure starting state.

Theorem A is `forgery_bound_case`, and `forgery_bound_ledger` applies it to the ledger's signer. The model has no running time, so the bound is a sum of the advantages of named reductions, which act on whole tables. That they are efficient rests on reading them, and that their advantages are small for a random function is Fact 2, which is proved on paper only. A quantum attacker is replaced by a mixture of classical strategies that gives each outcome at least the same probability (`forgery_bound_quantum_form`). For Theorem C the attacker is classical.

Lean's forms of Theorem A and Lemma 7(a) take $n'=n$. Its Lemma 7 omits the corruption of single accounts. Part (b) has no free evaluations, and counts only runs that use at most $N$ accounts and ask the game for no new account on a corrupted device. Its Lemma 8(b) takes the dependence on $\rho$ abstractly, and its $\eta$ counts a larger event than ours.

`theft_join_runs` handles Proposition 1. For each run separately, it shows that a theft yields a forgery, a collision or a preimage of 0, within [the Lean model of the ledger](../../lean/shared/recursive-ledger/) and the game of Section 3. Its hypotheses are that the honest records are true, that honest seats hold keys of the game, which sign only in recorded runs, and that every statement of the transaction has a witness, including the statements about unspent history. So it does not cover (I1). Its instance, `theft_happens`, is a theft from a 2-of-3 account in a small ledger whose signer has a bad compression function.

Further theorems show that the games have their usual strength. In the game of Theorem B at our parameters, $\mathsf{Sign}$ fails with probability at most $12\cdot2^{-17000}$, a corruption opens the key, checking an answer of $\mathsf{Sign}$ is free, and one quantum query runs Deutsch's algorithm on $H$. A forger wins there by reading all of $H$, or from one signature if every digest selects the same leaves. In the game of Theorem A, it wins from one signature if the digest ignores the message. And no algorithm gains anything in the games of Section 3 against suitable functions, such as permutations for SM-UD, except that for SM-PRE we treat only guessing.

### Related work

The closest work in purpose is that of [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055), who design a stateful scheme with fixed digit sums for use inside proofs, and analyze it without random oracles. They and [Bos, Hülsing, Renes and van Vredendaal](https://eprint.iacr.org/2020/898) give security notions for digests that are found by a search and carry a random salt. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) aggregate hash-based signatures and build thresholds from them inside proofs, and [Chen, Dong, Newton and Wang](https://eprint.iacr.org/2024/649) adapt SPHINCS+ to be proved in a group signature. [Boneh et al.](https://eprint.iacr.org/2026/2142) hide a threshold behind an ordinary hash-based signature.

Besides SPHINCS+C, our one-time keys are related to those in [Kudinov and Nick](https://eprint.iacr.org/2025/2203)'s study for Bitcoin. Zhang, Cui and Yu reach a fixed sum without a search, in [SPHINCS-α](https://eprint.iacr.org/2022/059) and [a later paper](https://eprint.iacr.org/2023/850). The latter traces fixed sums to [Bos and Chaum](https://doi.org/10.1007/3-540-48071-4_1) for chains of one step and to [Vaudenay](https://doi.org/10.1007/978-3-7091-2786-5_19) for longer ones. It credits a probabilistic encoding to Cruz, Yatani and Kaji, and a deterministic one, similar to its own, to Perin, Zambonin, Custódio, Moura and Panario. [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) study which encodings give the verifier the least work. A general routing network, as used by [Ben-Sasson et al.](https://eprint.iacr.org/2013/507), would also fit a layer into 71 rows.

Theorem A follows the line of proofs that runs from [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256), through the papers cited in Section 5, to the machine-checked proof of SPHINCS+ by [Barbosa et al.](https://eprint.iacr.org/2024/910), which is for one key and uses a checksum. [Do, Nguyen, Trieu and Vu](https://eprint.iacr.org/2026/632) replace SM-DSPR with SM-openPRE and SM-PRE, at a loss only in the number of targets that are revealed.

For many keys in the random-oracle model, [Fluhrer](https://eprint.iacr.org/2017/553) gives a classical bound and [Eaton](https://eprint.iacr.org/2017/607) a quantum one without corruptions. [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) allow corruptions, for a stateless tree with collision-resistant nodes, and their Remark 7 states the classical half of Theorem B for chains. [Kudinov, Wagner and Wambsgans](https://eprint.iacr.org/2026/2626) prove classical random-oracle bounds in Lean, among them a tight 127 bits of strong unforgeability for SLH-DSA-128s. [Note 000011](../../../000011-bitcoin-upgrade/appendices/g-many-keys.md) gives the argument of Theorem B for a family of schemes that includes SHRINCS and deterministic SLH-DSA, with strong unforgeability. [Hofheinz and Nguyen](https://eprint.iacr.org/2018/958) also use collision resistance to tighten a reduction for signatures. [Bader, Jager, Li and Schäge](https://eprint.iacr.org/2015/374) show that for some schemes no reduction of a broad class, from non-interactive assumptions, can avoid a loss in the number of corruptible keys. Our Theorem C keeps that loss on some of its terms.

The programs for this page are in [the code folder](../../code/signing/stateless-hash-signer/), with checks of Lemmas 4 and 5 on small cases.
