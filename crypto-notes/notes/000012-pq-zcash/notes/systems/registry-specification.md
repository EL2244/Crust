# The registry design: specification of a hash-based shielded ledger

## 1. Overview

What does a whole shielded ledger look like when it is built from hashes? This page specifies one, from the signing device to the validator that prunes old proofs. Its shielded pool needs just one other primitive, a key encapsulation mechanism (KEM), which a payer uses to open a channel to a new payee. After that the shielded part of a payment keeps 342 bytes on chain. The price of so small a payment is that wallets must keep state.

### One payment

Suppose that Alice pays Bob. Her wallet has two halves: a *device*, which holds her seed and asks for her approval, and a *host*, the untrusted computer that drives the device and makes proofs. The payment passes through five constructions, each of which has a page of its own.

1. **Delivery.** Bob gives Alice a short [handle](../delivery/sealed-address-handles.md), which leads her to his address and his KEM key. She runs the KEM once, and the two then share a key. From then on Bob finds and opens each of her notes from a 16-byte header.
2. **Approval.** The device shows the payment and signs it with a [ladder hypertree](../signing/ladder-hypertree-signatures.md), a stateless hash-based signature. The signature is 38 kB long, but it is checked inside the proof and never reaches the chain.
3. **Showing that her notes are unspent.** Validators check a spend only against recent nullifiers. Older ones are sorted into Merkle trees, and Alice proves that hers are absent from those. With [routed nullifiers](../sets/routed-nullifiers.md), seven trees span more than two years.
4. **Proving and merging.** The host proves all this with [a hiding proof system over a binary field](../zero-knowledge/hiding-binary-iop.md). Others merge her proof with many more, up a *tower* of fixed levels, until one proof covers a block. Every circuit comes from one fixed table, the *registry*, which gives the design its name.
5. **Changing things afterward.** A *stamp* is a proof together with the statements that it covers. Ours are [closed under subsets](../recursion/subset-closed-stamps.md), so a miner can drop any transaction from a stamp without proving again. If Alice's payment is stuck, she raises its fee by revealing one more link of a hash chain.

### What it costs

The table is for a payment with two inputs, a payee and change, and no memo text. Section 14 has more on costs.

| | Registry design | [Tachyon](../../conventions.md#costs) |
| --- | --- | --- |
| On chain per merged payment, with its share of the proof in a block of 910 | 0.43 kB | 0.77 kB |
| Uploaded by the wallet, in a form that can be merged | 89 kB | 7.0 kB |
| Block proof | 67 kB | 17.7 kB |

In [our prototype](../../code/systems/registry-specification/README.md), the host proves a payment in 0.23 s on one core. Opening a channel on chain takes a transaction of its own, with 0.9 to 1.7 kB of handshake, depending on the ML-KEM parameter set.

These figures leave out the device and the wallet's downloads. A signature takes 249 to 295 million cycles on an emulated Cortex-M4, and 13 to 38 s more if QR codes carry it to the host. To look for its headers privately, a wallet downloads the stream of all outputs, about 310 GB a year at 100 payments per second. Or it uses private information retrieval from several servers, of which one must be honest (Section 10), and for that we give no cost.

### What is proved

Section 13 proves that no value is created (Theorem 1) and that only approved spends pass (Theorem 2). Both rest on the collision resistance of our hashes, in the strong form of Section 2, and the second also on the security of the signature and of the pseudorandom functions. Both theorems take the witness of each accepted proof as handed over. They also assume that validators build the trees of old nullifiers themselves. Our rule for listing those trees then does what the theorems need, by two lemmas that Section 7 cites, on a chain of up to about 3,100 years whose constants and era table stay the same.

Theorem 0 carries both results to real chains, one failure event at a time. It assumes correct circuits, and the random-oracle heuristic at each level of the tower. Suppose that those heuristic steps lose nothing, and that every hash is as strong as a random oracle, which for BLAKE3 [includes its keyed and tweaked calls](hash-modes.md). Then the bound on creating value reaches 1/2 at $2^{125.6}$ classical queries (Section 13). For quantum attackers it does so at $2^{61.9}$ queries, under a stronger form of the heuristic. That count includes the work of honest miners and provers, and of extraction, which alone uses it up on a chain of $2^{27}$ wallet proofs, about 16 days at 100 payments per second. An analysis with separate budgets for quantum and classical work, sharper constants and hypotheses of its own gets $2^{63.0}$ for $2^{40}$ proofs (Section 12).

Privacy (Theorem 3) holds against attackers that are classical while they are online, for a signer without padding and under a longer list of assumptions. The two broadest are that the delivery layer is as good as an ideal one, and that wallets take only the decisions that a symbolic run can follow.

Theorem 2 needs a device to read a request, show it and sign it as one indivisible step, although the request comes in pieces from a host that may lie. Our device reads each piece once, counts a press only for the page under which it began, and reads nothing after the approval. Section 8 proves that its rules make its calls atomic, in a model without timing and with only the faults that Assumption SIG allows. The review of an ordinary payment holds 6 kB in RAM, besides the working memory of any KEM.

### Related designs

Notes, nullifiers and anchors are those of Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), as Sapling and Orchard developed them, and transaction ids are digest trees as in ZIP 244. Stamps come from [Tachyon](../../01-tachyon.md), as do the evolving nullifiers that [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose. The mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) are an earlier alternative to an ever-growing set of nullifiers, inspired by Merkle mountain ranges and Bloom filters.

This is one of [twelve designs](../../11-designs.md) in these notes. Its closest relative is [the cell design](cell-design.md), which shares the proof system and the tower and makes the opposite choice about state: its wallets are nearly stateless.

## 2. Notation, hashes and constants

The ledger runs from genesis and issues coins by coinbase. A shielded coinbase output is a *mint*. Amounts are in base units of the native coin, and heights and epochs count from genesis. We write $e(t)$ for the epoch of block $t$.

We size the design at two scales, S for 100 transactions per second and L for 50,000. A pair such as 21 / 26 gives the value at S and then at L. Widths are those of [profile P1](../../conventions.md#security-bounds), with 256-bit keys and digests.

A *hash call* is one BLAKE3 compression proved in a circuit, and is our unit of cost. A *word* has 64 bits. Every integer that a circuit hashes is one little-endian word, $[a,b,\ldots]$ is a list of words, and comparisons check their carries. The proof system reads a word as an element of $\mathbb{K}=\mathrm{GF}(2^{64})$ and draws its challenges from $\mathbb{F}=\mathrm{GF}(2^{192})$.

### Two ways to use BLAKE3

BLAKE3's compression takes a 32-byte chaining input and a 64-byte block. Normally only the block holds data. If the chaining input holds data too, one call hashes three digests into one, so Merkle trees become ternary and their paths shorter. But an attacker then chooses the chaining input, and collision resistance becomes a stronger assumption. We use both modes, and keep the cautious one for the values that define a note.

**The cautious mode** gives a hash and a pseudorandom function (PRF).

- $`H_{\mathrm{dom}}(x)`$ is BLAKE3's `keyed_hash` of $x$ under the public key $`K_{\mathrm{dom}}`$, which is `derive_key("pq shielded " || network || dom, "")`. Each domain fixes the length of $x$, and each 64 bytes or part of them costs one call.
- $`\mathrm{PRF}_k(x)`$ is `keyed_hash` of two words $x$ under $k$. The key is always an output of $H$ or PRF that the same circuit proves. No domain of $H$ has 16-byte inputs, so the two functions never share an input.

**Rule K.** Addresses $\mathsf{pk}$, policies $\mathsf{pol}$, commitments $\mathsf{cm}$, leaves $\lambda$, note keys $\mathsf{mk}$, identifiers, checkpoint strings and links (Sections 3 and 5) are computed with $H$ or PRF. So their chaining input is a constant or a proved output, and never free data.

**The fast mode** is $h_t(k;m)$, one compression from 96 bytes to 32 under a 58-bit tweak $t$, held in BLAKE3's counter. Its chaining input $k$, or *key slot*, may hold data. This mode serves for the ledger's trees and lists, which can be rebuilt, and for proofs, which are short-lived. Its one durable use is in the nodes of a signing key, where we do not rely on collision resistance.

Three longer inputs are hashed by a *chain* of tweaked calls: the effect commitment E, the statement stmt of a wallet proof and the statement agg of a merge. Each has its own $`K_{\mathrm{dom}}`$, and all the $`K_{\mathrm{dom}}`$ are distinct. The input is padded with zeros, and

```math
\mathsf{st}_0=K_{\mathrm{dom}},\qquad \mathsf{st}_{i+1}=h_{(\mathrm{dom},\,i,\,\mathrm{last})}(\mathsf{st}_i;\ \text{block}_i),
```

where "last" flags the final block. Block 0 starts with the circuit's constants $[\mathsf{class},\sigma,\omega]$ for E and stmt (Section 5), and with $[\mathsf{id},\mathsf{level}]$ for agg (Section 7). We write the last two chains as $`H_{\mathrm{stmt}}`$ and $`H_{\mathrm{agg}}`$.

### Hashes outside the circuit

- $\mathrm{B2}$ is personalized BLAKE2b-256. It makes transaction ids and the other digests of a transaction.
- $\mathrm{H2}$ is cSHAKE256, with which wallets derive keys. We write $\mathrm{F}(\text{key};\ldots)$ for its keyed form.
- $\mathrm{G}$ is cSHAKE256 under customization strings that no circuit evaluates. Wallets use it in the handshake, and consensus uses it only for tile certificates (Section 7).

Every kind of call to $\mathrm{H2}$ or $\mathrm{G}$ starts with a tag of its own, which our formulas mostly leave out, and its input is injectively encoded. So the call that gives one kind of value never gives another kind.

Account blobs, tokens, logs and memos (Sections 3 and 8) are *sealed* with $\mathrm{SIV}$, the deterministic authenticated encryption of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221), with 128-bit tags. Both of its parts come from $\mathrm{F}$. The tag is $\mathrm{F}$ of the associated data and the plaintext, and the plaintext is masked by $\mathrm{F}$ of the tag. Take $\mathrm{F}$ under a secret key to be a random function. Then a forged string passes with probability $2^{-128}$ each time a holder of the key tries it, and among $n$ different strings under one key, two share a tag, and so a mask, with probability at most $n^2/2^{129}$.

### Encodings

The PRF takes four kinds of input, told apart by their lowest byte. Here $\vee$ is a bitwise or, and $\ll$ is a left shift, which binds more tightly.

| Input | Used for | Two words |
| --- | --- | --- |
| $(\mathrm{id},j)$ | a note's identifier in era $j$ | $`[1\vee j\ll 8,\ 0]`$ |
| $(\mathrm{lab},\mathsf{pad},w,a,b)$ | a label | $`[2\vee\mathsf{pad}\ll 8\vee w\ll 12\vee a\ll 16\vee b\ll 40,\ 0]`$ |
| $(\mathrm{ck},\mathsf{ctr},c)$ | a checkpoint string | $`[3\vee\mathsf{ctr}\ll 8,\ c\vee\mathsf{ctr}'\ll 32]`$ |
| $(\mathrm{dum},l)$ | the key of a dummy input | $`[4\vee l\ll 8,\ 0]`$ |

In a checkpoint input $`\mathsf{ctr}<2^{56}`$ and $`\mathsf{ctr}',c<2^{32}`$, and a circuit decomposes these fields into bits wherever it computes one. Elsewhere we write $\mathsf{ctr}$ for the pair $(\mathsf{ctr},\mathsf{ctr}')$. For an identifier or a label the second word is 0, so the first word alone names the input. We call it the input's *PRF word*, or for a label its *label word*. Validators fix these words, in contexts and records. Their fields can be read back as long as $\mathsf{pad}$ and $w$ are below $2^4$, $a$ and $b$ below $2^{24}$, and $j$ below $2^{56}$. A leaf (Section 3) needs heights below $2^{32}$, which means at most $2^{20}$ epochs. Both limits on epochs lie beyond the 318,864 that Section 7 covers.

The top 4 bits of a tweak name its *family*, so that different uses of the compression never share an input. The other 54 bits are laid out by family, high bits first.

| Family | Use | Fields (bits) |
| --- | --- | --- |
| 0 | $H$ and PRF | $t=0$ |
| 1, 2 | nodes of a signing key; its message digest | |
| 3 | ledger structures | subtag (4), zero (42), level (8) |
| 4 | chains | domain (4), zero (33), last (1), $i$ (16) |
| 5, 6 | proofs; the fold inside a merge | in Section 1 of [the tower theorem](../recursion/tower-theorem.md) |
| 7, 8 | proofs and folds of tile certificates | as 5 and 6 |
| 9 | the prover's randomness, in 32-byte outputs only | |
| 10 | the signer's PRF | |

In family 3 the subtags 0 to 4 are forest, tl (tile leaf), tn (tile node), cov (cover step) and cn (node of the cover list), all from Section 4, and subtag 5 is kc (step of a key chain, rule C8). A tree node is $h(c_0;c_1\Vert c_2)$ on its three children. Its level is its height, which is 1 just above the leaves and runs on across the tiers of the forest. A tile leaf and a step of a key chain have level 0. A cover step is $h(\text{previous};\text{record})$, and its level is the record's number, 0 to 6. In family 4 the domains 0, 1 and 2 are E, stmt and agg.

We call the tweaks of families 5 and 6 *proof tags* and *fold tags*. A circuit range-checks any bits of a tweak that depend on the witness, and the compression's length and flag words are constants.

### Constants

| Constant | Meaning | Value |
| --- | --- | --- |
| $E_b$ | blocks per epoch; dates and costs take 75 s per block | 4,096 |
| $G_a$ | life of an anchor, the past block that a proof refers to | 512 blocks |
| grid | spacing of anchors | 8 blocks |
| $\mathsf{fin}$ | margin for finality | 128 blocks |
| $\mathsf{lag}$ | time to build a tree of old nullifiers | 896 blocks |
| $D_s$ | time for wallets to fetch from it | 2,048 blocks |
| $X$ | epochs by which those trees may run late | 2 |
| $Q$; $B$ | epochs per era; bridged epochs at its end (defaults) | 126; 3 |
| $`S_{\mathrm{nat}}`$ | longest span of epochs for which validators build such a tree themselves | see rule C6 |
| $`D_{\max}`$ | depth of such a tree | 21 / 26 |
| | depths of the three tiers of the note forest | 9 / 15, then 8, then 13 |
| | depth of the cover list | 14 |
| | supply cap | $2.1\cdot 10^{15}$ base units |
| | dust limit, in terms of the fee $`\mathsf{f}_{\mathrm{slot}}`$ per input or output | $`2\,\mathsf{f}_{\mathrm{slot}}`$ |
| | parts per transaction | at most $2^{10}$ |

The *branch id* names the set of consensus rules in force.

## 3. Keys, notes, nullifiers and accounts

### Signing keys

A device that keeps only its seed cannot count its signatures, so it needs a stateless scheme. We use the [ladder hypertree](../signing/ladder-hypertree-signatures.md), HT, for every signing key in the shielded pool. As in SLH-DSA, a stack of one-time keys certifies a few-time key, which signs the message. Here the one-time keys (*ladders*) and the few-time keys are shaped to be cheap in a circuit. With the main parameter set, the verifier $\mathrm{Vf}$ takes 640 hash calls, which gives the set its name, C640. The set is sized for $2^{64}$ signatures under each of $2^{30}$ keys, so nothing counts or rate-limits them.

Signing takes [about 105,000 hashes](../../code/systems/registry-specification/auth_counts.out), and the device does it twice to catch faults. Two further guards, a fingerprint and padding, bring each pass to [128,000](../../code/signing/ladder-hypertree-signatures/reference/counts.out). [The signature's page](../signing/ladder-hypertree-signatures.md) specifies the scheme and these guards. The main set's ladders use a Reed–Solomon code to shorten verification. A set without that code, the *uncoded* set, takes 849 calls to verify, and Section 14 compares the two.

The public key $\mathsf{ak}$ is a 128-bit root, an 88-bit key identifier, and 40 bits for the key's type and parameter set. The secret key is

```math
\mathsf{sk}=\mathrm{H2}(\text{seed};\ \text{network},\ \text{key branch},\ \text{index},\ \text{type},\ \text{set id},\ \text{set digest}).
```

The seed has 256 bits and the index is below 64. The set digest hashes the fixed text of the parameter set and the parameter structure that the signer actually reads. From $\mathsf{sk}$ come the key identifier and the signer's subkeys. *Key branches* keep single accounts, shared accounts, delegates and identity keys apart. A key branch and an index fix the types, the set and its text forever, so a new set takes a new branch.

### Policies

A note belongs to a *policy*, a small Merkle tree that lists the ways to spend it. Each policy leaf names two keys that must both sign, and the epochs in which they may. A two-of-three account has one leaf for each pair of members, and a single signer names the same key twice. A policy leaf is

```math
H_{\mathrm{pl}}([\mathsf{alg},\mathsf{from},\mathsf{until}]\Vert\mathsf{ak}_1\Vert\mathsf{ak}_2),
```

where $\mathsf{alg}=1$ names the hypertree and $\mathsf{until}=2^{32}-1$ means no expiry.

The keys in a leaf have one of two types. A *direct* key signs payments. A *chain* key only signs a certificate for another device's direct key, the *delegate*, which then signs payments until a stated epoch. An account also has *identity* keys, which vouch for its addresses (rule D6). The three kinds of signed message have distinct tags.

The policy $\mathsf{pol}$ is the root of a binary tree of depth 3, hashed by $`H_{\mathrm{pn0}}`$ to $`H_{\mathrm{pn2}}`$ level by level, with the leaves in the order of the account's template. The unused positions hold fillers made from the *view seed* $\mathsf{vs}$, the secret from which all of the account's viewing keys descend. Leaf 7 is always $`H_{\mathrm{plf}}(\mathrm{H2}(\mathrm{H2}(\mathsf{vs}),\mathsf{uw}))`$, and any other filler is $`H_{\mathrm{plf}}(\mathrm{H2}(\mathsf{vs},\text{salt tag},\text{position}))`$. So $\mathsf{pol}$ binds $\mathsf{vs}$ and $\mathsf{uw}$. This last is the [upgrade word](../../conventions.md#terms), 32 bytes reserved for a later change of signature scheme, and is 0 under these rules.

### Addresses, notes and leaves

An address is $`\mathsf{pk}=H_{\mathrm{pk}}(\mathsf{nk}\Vert\mathsf{pol})`$. The circuit accepts any *nullifier key* $\mathsf{nk}$. Wallets set $\mathsf{nk}=\mathrm{H2}(\mathsf{nks},\mathsf{pol},\mathsf{uw})$, and take $\mathsf{nks}$ from one of the key trees of Section 10: $`\mathsf{nt}_I`$ for an address that they hand out, and $`\mathsf{own}_e`$ for their own outputs.

A note $(a,v,\mathsf{rcm},\mathsf{pk})$ has an asset, a value, commitment randomness and an address. Asset 0 is the native coin. The format allows other assets, though no rule here issues one. The commitment hashes 120 bytes:

```math
\mathsf{cm}=H_{\mathrm{cm}}([1,a,v]\Vert\mathsf{rcm}\Vert\mathsf{pk}\Vert\mathsf{sp}).
```

The field $\mathsf{sp}$ exists only for the privacy argument. Wallets and devices set it to 0 and accept nothing else. Each output travels with a 16-byte header $\mathsf{hdr}$, opaque to consensus, and wallets set $\mathsf{rcm}=\mathrm{H2}(k,\mathsf{hdr},\mathsf{pk},a,v)$ under an *output key* $k$ that payer and payee share.

Validators hash each output once more before it joins the tree of notes. An output string $x$ in block $t$, usually a commitment, becomes the *leaf*

```math
\lambda=H_{\mathrm{leaf}}(x\Vert[\mathsf{mode},\mathsf{amt},s_0,\ t\vee\mathsf{index}\ll 32,\ e_{\mathrm{exp}}]\Vert\mathsf{hdr}\Vert\mathsf{bh}),
```

again from 120 bytes. Here $s_0=e(t)$ is the note's epoch of birth, and $`e_{\mathrm{exp}}`$ is the epoch in which its transaction expires ($s_0$ for a mint). The $\mathsf{index}$ is the output's rank in the block, by transaction, part and position, with mints last, and $\mathsf{bh}$ is the hash of block $t$'s own header.

This extra hash does two jobs. It makes every leaf distinct, even if a commitment is published twice. And through $\mathsf{amt}$ it lets consensus set a note's *effective value* after the commitment was made:

- In mode *proved*, the effective value is $v-\mathsf{amt}$ in asset $a$, and $\mathsf{amt}\le v$ is required. Consensus sets $\mathsf{amt}$ to the fee for output 0 of each proof, and to 0 for the others.
- In mode *mint*, the effective value is $\mathsf{amt}$ in asset 0, and $a=v=0$ is required. Consensus sets $\mathsf{amt}$ to the minted value $\mu$.

The *note key* is $`\mathsf{mk}=H_{\mathrm{mk}}(\mathsf{nk}\Vert\mathsf{rcm}\Vert\lambda)`$. The note's nullifier is made of PRF outputs under it.

### Routed nullifiers

To spend an old note, a wallet needs Merkle paths showing that its nullifier is absent from the trees of old spends. If it asked a server for them by nullifier, the server would recognize the spend when it came. [Routed nullifiers](../sets/routed-nullifiers.md) avoid this by giving a note a different pseudorandom *label* for each interval of time. A spend publishes the labels of the intervals that are still open, and the tree for a closed interval is sorted by that interval's label. A wallet asks only about closed intervals, so no label that it asks about is published later.

The intervals are called *nodes*, and they follow a fixed *schedule*. Here is a small one, for an *era* of six epochs:

```math
[0,1)\quad[1,2)\quad[0,3)\quad[3,4)\quad[3,5).
```

No epoch lies in more than two of these nodes, so a spend needs room for two labels. And the time before any epoch of the era is a union of at most two nodes: a spender in epoch 5 looks in $[0,3)$ and $[3,5)$. When the era is over, one tree for the *era node* $[0,6)$ replaces them all.

In general $w$ labels and $k$ lookups serve an era of $\binom{w+k}{k}$ epochs (Section 2.2 of the page on routed nullifiers). Our default is $(w,k)=(4,5)$, an era of 126 epochs, or about 15 months.

**The schedule.** A node $v$ spans the epochs $I_v=[a_v,b_v)$. Every node but an era node is *inner* and has a *label slot* from 1 to 4, and inner nodes that overlap have different slots. Exactly one node of the schedule ends at $y+1$, and we call it $\mathrm{cl}(y)$. The *unit node* $u_y$ spans epoch $y$ alone. It is $\mathrm{cl}(y)$ if that is one epoch long. Otherwise it is an *added unit*, an inner node outside the schedule, whose label slot is one below that of $\mathrm{cl}(y)$, or is the era's $w$ at the end of an era.

**Identifiers and labels.** In era $j$ a note has the 32-byte *identifier* $`p_j=\mathrm{PRF}_{\mathsf{mk}}(\mathrm{id},j)`$. An inner node $v$ in label slot $w$ is named by the label word $\mathrm{nid}(v)=(\mathrm{lab},0,w,a_v,b_v)$, and the note's label $r_v$ is bytes 0 to 3 of $`\mathrm{PRF}_{\mathsf{mk}}(\mathrm{nid}(v))`$.

For an epoch $e$ in era $j$, the list $\mathrm{sched}(e)$ tells the circuit what to publish. It holds the PRF words of the identifiers for eras $j$ and $j+1$, four label words and a bit $\mathsf{br}$. The word for label slot $w$ names the inner node or added unit in that slot that contains $e$. If there is none, it is the *pad word* $(\mathrm{lab},1,w,e,0)$. The bit $\mathsf{br}$ is set from the era's *first bridged epoch* on, which by default means in its last three epochs.

**Entries.** A spend in epoch $e$ publishes the *entry*

```math
\mathrm{Pub}(\mathsf{mk},e)=p_j\Vert\text{four labels}\Vert(p_{j+1}\text{ if }\mathsf{br}),
```

of 48 or 80 bytes. The second identifier is the *bridge*. Without it, a spend at the end of one era and another at the start of the next would have nothing in common for validators to notice. An entry offers the value $(j,p_j)$ and, if it has a bridge, $`(j+1,p_{j+1})`$. Two entries *conflict* if and only if they offer a common value.

**Tile keys.** The tree for a node $v$, called a *tile*, holds one *tile key* $\mathrm{Key}(\mathsf{mk},v)$ per entry. For the era node this is $p_j$, and for an inner node it is $p_j$ with $r_v$ written over bytes 28 to 31. Tile keys are sorted, compared and grouped by prefix as little-endian integers, so the label is the most significant part.

**Checkpoint strings.** The string $`\mathsf{ck}(c,\mathsf{ctr})=\mathrm{PRF}_{\mathsf{mk}}(\mathrm{ck},\mathsf{ctr},c)`$ records that a note was proved unspent before epoch $c$, so that a later proof can resume from there (Section 6).

**The era table** has one row for each of the consecutive eras $j$. A row starts where the previous one ends. It gives a pair $(w,k)$ with $1\le w\le 4$ and $1\le k\le 5$, a length $Q_j=\binom{w+k}{k}$ between $X+1$ and 126, and a first bridged epoch in $`[\text{start},\ \text{end}-X-1]`$. A row is fixed before the previous era's bridge begins, and never changes.

### Accounts

A device remembers nothing, so the host stores each account for it, sealed. Consensus sees none of this.

**Contents.** An account is described by

```math
Z=(\text{network},\ \text{member ids},\ \text{leaves},\ \mathsf{uw},\ \mathsf{vs},\ \mathsf{bulk},\ \text{generation}).
```

A *member id* is $\mathrm{H2}$ of the member's name, the network, a key branch, an index and four keys: direct, chain, identity and *member channel*. The last is the hash of a KEM public key, to which other members encrypt during enrollment, and is unrelated to the key that a payer and payee share. $Z$ holds these preimages. Each of its leaves names a type, dates and member ids, so the policy's keys and fillers follow from the ids and $\mathsf{vs}$. The flag $\mathsf{bulk}$ allows many more addresses (Section 10), and the generation is a number below 16. A *quorum* is the set of members in a direct leaf that has $\mathsf{from}=0$ and no expiry.

The seeds of member channel keys, the view seed of a single account and the *device key* are each $\mathrm{H2}(\text{seed};\text{tag},\text{network},\text{key branch},\text{index})$, under a tag of their own. The device key is split by further tags, one for each use. The network enters all keys and tags, and also the account identifier $\mathsf{aid}$ and handle $\eta$ of Section 8. It must match the branch id.

**Backups.** One seed cannot rebuild an account that has several members, so $Z$ has to be backed up. A *trusted path* is a medium that the host cannot write, such as a card or a QR code. The account's *no-path flag* $\mathsf{bit}$ is set if some member had no such medium. Each account also has a *receive-until* epoch $\mathsf{RU}$. The device issues no handle with a later deadline, and approves no later gain for the account (rules D6 and D4). Channels that are already open can still pay the account for up to 128 more epochs. An account with $\mathsf{RU}=0$ is *spend-only*.

**The account blob.** An account reaches the device only as

```math
\mathsf{blob}=\mathrm{SIV}(\text{device key};\ \text{name},\text{role},\text{key branch},\text{index},Z,\mathsf{RU},\mathsf{bit},\text{whether this device lacks a trusted path}).
```

The host sends the key branch and index beside the blob, so that the device can derive the key. The device refuses a blob under which it cannot sign, either with a key of the policy or as a delegate.

**The account screen**, ACC, is shown at every approval. It has:

- a code for the seed, and the network;
- the account's name, role, key branch, index, generation, $\mathsf{RU}$ and members;
- the policy leaves with $`\mathsf{until}\ge e_{\mathrm{exp}}`$ (in rule D6, with $\mathsf{until}\ge 16I$; in a call that has no date, all of them);
- marks for spend-only, $\mathsf{bit}$ and $\mathsf{bulk}$;
- unless the account is single, its *account words*, which spell out 66 bits of $\mathrm{F}(\text{device key};\mathsf{pol})$.

Before it is approved, every $\mathsf{RU}$, even that of a single account, goes on an append-only backup, with the key branch, the index and any account words. Devices compare accounts by $\mathsf{pol}$, and users compare strings in full.

**A single account** needs no backup of $Z$, which is a function of the seed, the network, the key branch and an index below 64. It has a direct leaf at position 0 and, if the index is odd, a chain leaf at position 1. Both have $\mathsf{from}=0$ and no expiry. The generation is 0, and $\mathsf{bulk}$ is set exactly for indices from 48 up. The device recomputes $Z$ whenever it names or renews such an account, and never opens other contents under a single account's key branch.

**A shared account** is enrolled in one session, in person or at a distance. Contributions and $Z$ give $\mathsf{vs}$, so they pass between devices only over trusted paths, or encrypted to the member channel keys of the ids compared in step 1, with randomness derived from what is sent. A device encrypts only to a KEM public key whose hash is the member channel key of such an id, and it requires its own contribution to be among those that give $\mathsf{vs}$.

1. The members compare their ids without going through the host. No two ids may have the same name or the same $\mathsf{ak}$.
2. Member $i$ contributes $`\mathrm{F}(\text{seed}_i;\ \text{ids},\text{template of leaves},\text{generation},\mathsf{bulk})`$. The contributions are committed and then released, and $\mathsf{vs}$ is $\mathrm{H2}$ of them all. So all the seeds together can rebuild $Z$, given the template and each member's name, key branch and index.
3. Each device builds $Z$, requires it to have a quorum, and shows the account screen with the key types. It writes out $Z$ and reads it back over a trusted path. Only then does it show $\mathrm{H2}(Z,\mathsf{bit})$. A device with no trusted path skips the writing, and refuses $\mathsf{bit}=0$.
4. Everyone compares that string. On approval, each device releases its blob and a *restore tag*, $`\mathrm{F}(\text{seed};\ \mathrm{H2}(Z),\mathsf{bit},\text{whether it lacks a trusted path})`$.

**A delegate** is enrolled by steps 1, 3 and 4, run between an owner and a device with a direct key $\mathsf{sub}$. The owner is a member of a shared account or the holder of a single one, and has $\mathsf{RU}>0$. The owner's device writes $Z$ from its blob, and adds both ids, its $\mathsf{bit}$, and its own $\mathsf{RU}$ as a cap. The delegate requires that its $\mathsf{RU}$ be at most the cap and its $\mathsf{bit}$ at least the owner's. It also requires a chain leaf of the owner's id with $\mathsf{from}=0$ and $\mathsf{until}>\mathsf{RU}+128$.

**Renewing or restoring** an account with $\mathsf{RU}>0$, up to the cap if there is one, starts from a blob with $\mathsf{RU}>0$ or from a $Z$ that matches the restore tag. Everything but the name and date is copied, and the role follows from the key branch. A device with a trusted path reads $Z$ from it afresh.

**A spend-only account** can be made from any contents that hold a key of the device or, for a delegate, with a certificate for $\mathsf{sub}$ under that policy. It can sign, certify and export, but it never leads to an account with $\mathsf{RU}>0$ on any device.

**Hosts** do not hold $\mathsf{vs}$, the root of the key trees of Section 10. They get only *suffix nodes*, which give the keys from some epoch on.

**A hot account** lets a host pay fees without the device. Its seed is $`\mathrm{H2}(\text{seed};\ \text{hot tag},\text{network},I,n)`$, where $`n<4`$ and $I$ is an interval of 16 epochs, shown as dates. The device exports that seed on an approval. The user refuses a pair $(I,n)$ that is already on the backup, and puts a new one there before approving it, so no pair is used twice. A hot account is not a key branch and gets no blob. No $\mathsf{sk}$ or device key is ever exported.

## 4. Ledger structures

The check against double spending is split in two at an epoch called the *frontier*. The entries from the frontier on form the *window*, and validators look there for conflicts. For the time before the frontier, the spender proves that her keys are in none of the tiles. Every entry is *filed* at an epoch, that of its proof's anchor, and this decides which tiles it joins.

**The forest** holds the leaves $\lambda$. It is an append-only ternary tree in three tiers: leaves within a block, blocks within an epoch, and epochs. Block $t$ sits at position $t\bmod E_b$ of its epoch, and an empty block is an empty subtree. The empty leaf is $`Z_0=H_{\mathrm{empty}}()`$, and the empty subtree $`Z_{l+1}`$ is the node over three copies of $Z_l$.

**A tile** $(v,J)$ belongs to a node $v$ and an interval $J$ of epochs, normally all of $I_v$. It is the multiset of the tile keys of the entries filed in $J$. Each key is made from the entry's first identifier and, if $v$ is inner, its label in $v$'s label slot. Validators assert that $v$'s PRF word is in $\mathrm{sched}(y)$ for every $y\in J$. For an era node, that word is the one for the era's identifier.

To make absence provable, we sort the $n$ keys as $k_1\le\ldots\le k_n$, where $`n<2\cdot 3^{D_{\max}}`$, and pad them with $k_0=0$ and $k_i=2^{256}-1$ for $i>n$. For $`0\le i<3^{D_{\max}}`$, tile leaf $i$ is

```math
h_{\mathrm{tl}}(k_{2i};\ k_{2i+1}\Vert k_{2i+2}),
```

and the nodes above are $`h_{(\mathrm{tn},\,\text{level})}(c_0;c_1\Vert c_2)`$. Neighboring leaves share a key, so every gap between keys lies inside one leaf, and one path shows that a key is absent.

**A record** describes a tile to the circuit. It is the tile's root followed by four words: the PRF word of the node, the start and the end of $J$, and the PRF word of the era's identifier. That last word is 0 for an era node. The *null record* is $Z_0\Vert[0,2^{63},0,0]$. The *directory* lists every tile's record with its count $n$.

**A cover** is seven records, chained by $`h_{\mathrm{cov}}`$ from $Z_0$. Covers go into the *cover list*, an append-only ternary tree with empty leaf $Z_0$. So one Merkle path authenticates all the tiles that an input reads.

**The frontier.** Rule C6 maintains an epoch $F(t)$, up to which tiles are listed after block $t$. A proof anchored at height $h$ must reach the epoch $f(h)$, where

```math
f_0(h)=F(h-D_s),\qquad f(h)=\max\big(f_0(h),\ \text{first bridged epoch of the era before that of }e(h)\big),
```

and the second argument is 0 in era 0. The delay $D_s$ gives wallets time to fetch paths in a new tile. The maximum ensures that an earlier spend which the proof does not rule out shares an identifier with this one. In $F$, $f$ and the function $U$ of rule C6, a negative difference of heights is read as 0. Anchors are not clamped in this way.

**The window** at block $t$ holds the entries filed at $f_0(t-G_a)$ or later.

**The context** $\mathrm{ctx}(h)$ is what a proof sees of the chain: the words $[h,e(h),f(h)]$, the roots of the forest and the cover list after block $h$, and $\mathrm{sched}(e(h))$.

## 5. Transactions

A transaction has $m\ge 0$ shielded *parts*, numbered from 0, and each part has one wallet proof. A part's *shape* $(\sigma,\omega)$ is its number of input slots and outputs. An ordinary payment is one part of shape $(2,2)$.

A transaction may also have transparent inputs and outputs (Section 7). Each transparent input names an earlier output, its *prevout*. Each transparent input or output also carries a 16-bit *payer index*, which tells a device whose item it is. A coinbase has $m=0$ and may carry mints $(\mathsf{cm},\mathsf{hdr},\mu)$.

The fields of a part are of two kinds. The *effecting* fields say what the payment does, and are signed. The *mutable* fields hold the anchor, the entries and the fee level, and are not. So a host can prove a stuck payment again at a newer anchor, or raise its fee, without going back to the device.

| Section | Field | Bytes |
| --- | --- | --- |
| effecting | flags (link out, detached, class); $\sigma$; $\omega$ | 3 |
| | $\mathsf{pub}$ (64 bits, signed); fee $\mathsf{base}$ (16 bits) | 10 |
| | outputs $`(x_j,\mathsf{hdr}_j)`$ | $48\omega$ |
| | link, if the link-out flag is set | 32 |
| | memo: a length prefix and $n$ opaque bytes | 1 to 3, plus $n$ |
| | $w_0$, which is recomputed and not sent | 0 |
| mutable | port flag and fee level $j$; $w_j$; expiry height minus $h$ (16 bits) | 35 |
| | entries | $48\sigma$, or $80\sigma$ with bridges |
| | port, if its flag is set | 32 |

Here $\mathsf{pub}$ is the amount of native coin that leaves the shielded pool, not counting the fee. The detached flag and the part's *class* are zero here, and are reserved for upgrades such as the options of Section 6. A $(2,2)$ part takes 209 bytes, plus 32 bytes of headers and its memo. Even when there is no text to send, our wallets put a 101-byte log in the memo (Section 10), which gives the 342 bytes of Section 1.

**Digests.** The effects of part $i$ have the digest $`\mathsf{eff}_i=\mathrm{B2}(\text{effecting fields},w_0)`$. The transaction id $\mathsf{txid}$ and the $\mathsf{sighash}$ that devices sign are trees of $\mathrm{B2}$ digests. They take in $`\mathrm{B2}(m,\mathsf{eff}_0,\ldots,\text{mints})`$, together with the branch id, the expiry, the payer indices and the amounts and scripts of the prevouts. The *auth digest* covers the mutable sections, and the $\mathsf{wtxid}$ pairs it with the $\mathsf{txid}$. Stamps are in neither.

### The effect commitment and the fee ladder

Entries change with the anchor, so a signature cannot name the spent notes by their entries. Instead each part *pins* the leaves that it spends, in a salted *effect commitment*:

```math
E=\text{the chain over }\ [\mathsf{class},\sigma,\omega,\mathsf{kc},\mathsf{lo},\mathsf{hi},\mathsf{kinds}],\ \theta,\ \mathsf{pol},\ \mathsf{pin}_0,\ldots,\mathsf{pin}_{\sigma-1}.
```

If slot $l$ spends the leaf $\lambda$, then $`\mathsf{pin}_l=\lambda`$ and bit $l$ of $\mathsf{kinds}$ is 1. Otherwise both are 0. The salt $\theta$ is secret, $\mathsf{kc}$ is the highest fee level allowed, and $[\mathsf{lo},\mathsf{hi}]$ is the *range* of parts that were approved together. The message that a device signs for that range is

```math
\mathsf{msg}=H_{\mathrm{msg}}(\mathsf{sighash}\Vert[\mathsf{lo},\mathsf{hi}]).
```

$E$ is also the top of the *fee ladder*, a hash chain of at most eight steps:

```math
w_{\mathsf{kc}}=E,\qquad w_j=H_{\mathrm{lad}}([j]\Vert w_{j+1})\quad\text{for }0\le j<\mathsf{kc}\le 8.
```

The signature covers the bottom, $w_0$. To pay at level $j$, the transaction shows $w_j$, and validators hash it down to $w_0$. Say that Alice approves levels up to 8 and sends level 2. To raise the fee she reveals $w_3$. A stranger would have to invert the hash to do that, and nobody can go past the cap, because the ladder ends at $E$.

The fee at level $j$ is

```math
\mathsf{f}(j)=\mathsf{F}_0\,T[j],\qquad T=(2,3,4,6,8,12,16,24,32),
```

where $`\mathsf{F}_0`$ is $\mathsf{base}$ times a fee unit of 500 / 5 base units. We write $`\mathsf{f}_i`$ for the fee that part $i$ pays. Consensus deducts it from output 0, the change, through the $\mathsf{amt}$ in that output's leaf. So raising a fee changes no commitment, signature or proof.

### Links and ports

A large or joint payment takes several parts, and each part can pass two things to the next. A *link* passes value. It is the commitment

```math
\mathsf{lk}=H_{\mathrm{lk}}(\mathsf{salt}\Vert[a^{*},u_0,u_1]),
```

with a 32-byte salt, to a carry $u_0$ in the native coin and a carry $u_1$ in one hidden asset $`a^{*}`$. Carries may be negative, so both are offset by $2^{62}$. A *port* passes a checkpoint string, so that the next part can go on proving an old note unspent.

## 6. What a wallet proves

A wallet proof says that each input of a part exists and was unspent up to the frontier (rules S1 to S4), that the outputs (O) and the fee ladder (L) are well formed, that the policy approved (A), and that the values balance (B).

Its statement for part $i$, anchored at height $h$, is

```math
x=(\mathsf{class},\sigma,\omega,\text{flags},i,e_{\mathrm{exp}},\mathsf{F}_0,\mathsf{pub},\mathrm{ctx}(h),\text{entries},x_0,\ldots,x_{\omega-1},w_0,\mathsf{sighash},\mathsf{lk}_{\mathrm{in}},\mathsf{lk}_{\mathrm{out}},\mathsf{port}_{\mathrm{in}},\mathsf{port}_{\mathrm{out}}).
```

The flags include link-in, port-in and port-out. Entries are padded with zeros to 80 bytes, and absent fields are zero. Apart from the circuit's constants, the only public input is the digest $`d=H_{\mathrm{stmt}}(x)`$. Below, $e=e(h)$ and $f=f(h)$ come from the context, and the asset $`a^{*}`$ is part of the witness.

The circuit checks the rules on a statement $x'$ in its witness, and computes that statement's digest $d'$. It accepts if $d=d'$, or if the witness holds a 64-byte string $s$ with $`H_{\mathrm{td}}(s)=0^{256}`$. The second branch is a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), and serves the privacy argument. Nobody generates a secret, since the target is a public constant. Whoever found a preimage could forge proofs.

### Inputs

An input proves absence by walking a pointer $z$ forward through time. It starts at the note's birth, and each tile that lacks the note's key moves it to the end of that tile. In the six-epoch era of Section 3, a note born in epoch 1 goes to 3 by the tile $[0,3)$, and then to 5 by $[3,5)$. It can be spent once the pointer reaches the frontier.

One slot reads up to seven tiles. When tiles are listed on time, that is enough for any note up to two eras old, about 2.45 years. For an older note, a slot can stop partway and leave a *checkpoint*, from which another slot resumes: the next slot, the next part, or a later transaction.

So each slot $l=0,\ldots,\sigma-1$ has a hidden mode: *spend*, *checkpoint* or *dummy*. Spends and checkpoints obey all four rules below, and a dummy only the last.

**S1 (opening).** The slot opens a note. It computes $`\mathsf{pk}=H_{\mathrm{pk}}(\mathsf{nk}\Vert\mathsf{pol}_l)`$, then $\mathsf{cm}$, $\lambda$, $\mathsf{mk}$ and the effective value, as in Section 3. The field $\mathsf{sp}$ is free, $v$ and $\mathsf{amt}$ are below $2^{51}$, and the leaf's mode is proved or mint.

**S2 (source).** The starting epoch $c$ has one of four sources.

- *Root.* The leaf $\lambda$ is in the forest, and $c=s_0$.
- *Checkpoint leaf.* A leaf $`H_{\mathrm{leaf}}(\mathsf{ck}(c,\mathsf{ctr})\Vert[\text{proved},0,\ldots]\Vert\ldots)`$ is in the forest.
- *Previous slot.* Here $l>0$, slot $l-1$ is a checkpoint with the same $\mathsf{mk}$, and $c$ is the epoch $`c'_{l-1}`$ at which that slot stopped.
- *Port.* Here $l=0$, the port-in flag is set, and $`\mathsf{ck}(c,\mathsf{ctr})=\mathsf{port}_{\mathrm{in}}`$.

**S3 (absence).** The pointer starts at $`z_0=c<2^{32}`$. For $n=1,\ldots,7$, record $n$ of a cover is either skipped, so that $`z_n=z_{n-1}`$, or used. If it is used:

- Its start is at most $`z_{n-1}`$, and $z_n$ is its end.
- The note's tile key is computed from the record's words. The node is an era node exactly if the fourth word is 0. Otherwise that word equals one of two identifier words in the witness, for which the circuit recomputes the identifiers.
- A tile leaf has adjacent keys $`k<k'`$ with the note's key strictly between them, and a path of $`D_{\max}`$ levels leads from it to the record's root.

If any record is used, the cover is in the cover list.

**S4 (entry).** A spend has $z_7\ge f$, $`\mathsf{pol}_l=\mathsf{pol}`$ and $`\mathsf{pin}_l=\lambda`$. Its entry is $\mathrm{Pub}(\mathsf{mk},e)$, and its value counts in the balance. A checkpoint stops at an epoch $`c'_l\le z_7`$. A checkpoint or dummy has value 0 and $`\mathsf{pin}_l=0`$, and it publishes the entry of a *dummy key*:

```math
\mathrm{Pub}\big(\mathrm{PRF}_{\mathsf{th}}(\mathrm{dum},l),\ e\big),\qquad\mathsf{th}=H_{\mathrm{th}}(\theta\Vert w_0).
```

### Outputs, ladder, authorization and balance

**O (outputs).** Each output string $x_j$ is one of two things.

- It is the commitment to a note with $`v<2^{51}`$ and $`\mathsf{sp}\in\{0,\mathsf{pol}\}`$, and its value counts.
- It is the checkpoint string $`\mathsf{ck}(c'_j,\mathsf{ctr})`$ under the note key of slot $j$, and has value 0. This requires that $`0<j<\sigma`$ and that slot $j$ be a checkpoint.

Output 0 pays the fee. It has $a=0$, lies in coordinate 0 of rule B, and covers the cap: $\mathsf{f}(\mathsf{kc})\le v$. If the port-out flag is set, slot $\sigma-1$ is a checkpoint and $`\mathsf{port}_{\mathrm{out}}`$ is its checkpoint string. Wallets never emit one slot's string both as an output and as a port.

**L (ladder).** $E$ and $w_0$ are computed as in Section 5, with $\mathsf{kc}\le 8$. Also $`\mathsf{lo}\le i\le\mathsf{hi}<2^{10}`$ and $`e_{\mathrm{exp}}<2^{32}`$.

**A (authorization).** The rule has two clauses.

- *The policy clause.* $`(1,\mathsf{from},\mathsf{until},\mathsf{ak}_1,\mathsf{ak}_2)`$ is a leaf under $\mathsf{pol}$, with $\mathsf{from}\le e$ and $`e_{\mathrm{exp}}<\mathsf{until}`$.
- *The signature clause.* Either both keys are direct, and each has signed $\mathsf{msg}$. Or $`\mathsf{ak}_1=\mathsf{ak}_2`$ is a chain key that has signed the delegate certificate $`H_{\mathrm{cert}}(\mathsf{sub}\Vert\mathsf{pol}\Vert[\mathsf{until}'])`$, where $`e_{\mathrm{exp}}<\mathsf{until}'`$ and $\mathsf{sub}$ is a direct key that has signed $\mathsf{msg}$.

Both cases run $\mathrm{Vf}$ twice, so single signers, pairs and delegates all use the same circuit.

**B (balance).** A part balances in two coordinates. Each counted value has a bit $b$, its coordinate, and its asset is 0 if $b=0$ and $`a^{*}`$ if $b=1$. For $c=0,1$, over the integers,

```math
\text{inputs}_c+\mathsf{in}_c=\text{outputs}_c+\mathsf{out}_c+\begin{cases}\mathsf{pub}&\text{if }c=0,\\ 0&\text{if }c=1.\end{cases}
```

The carries $`(\mathsf{in}_0,\mathsf{in}_1)`$ and $`(\mathsf{out}_0,\mathsf{out}_1)`$ are below $2^{63}$, and they open $`\mathsf{lk}_{\mathrm{in}}`$ and $`\mathsf{lk}_{\mathrm{out}}`$ with this part's $`a^{*}`$. Where a link's flag is off, both of its carries are $2^{62}$.

### The size of the circuit

An ordinary $(2,2)$ payment takes 1,781 / 1,863 hash calls [in our prototype](../../code/systems/registry-specification/leaf_counts.out). Rule A dominates, with 1,288 of those: 640 for each signature check, five for the policy leaf and its path, one for $\mathsf{msg}$ and two for the delegate certificate. Each input slot takes 232 / 273. With a single signature check and no certificate, the payment would take 1,139 / 1,221. The largest shape, $(8,32)$, takes 3,259 / 3,587.

The allowed shapes have $`\sigma\in\{2,4,8\}`$ and $`\omega\in\{2,4,8,32\}`$. These 12 circuits fall into three *geometries*, or formats of proof, one for each $\sigma$. Each is sized for its largest shape, and they hold 1,871 / 1,951, 2,399 / 2,527 and 3,327 / 3,711 calls.

### Other signature schemes

Rule A is built to be replaced. The field $\mathsf{alg}$ of a policy leaf names the scheme, for a delegate's key too, and is always checked. To be registered, a scheme needs a binding 32-byte digest of its public key, key types and a verifier. It must sign from a seed alone, and be multi-user EUF-CMA secure for at least $2^{64}$ signatures per key. Its signer must never hash under a proof tag.

Rule A as given is the *inline* form, with $\mathsf{alg}=1$. We sketch two other forms as options. The scheme and the form are visible on chain, unless everyone uses the same ones.

**The detached form (a sketch)** moves the signature checks into a second proof. The host can then prove while the device signs, and can move to a new anchor without checking the signatures again. The price is a second proof to make, send and merge.

The two proofs are tied by a public value $`\mathsf{rk}=H_{\mathrm{rk}}(\mathsf{salt}\Vert H_{\mathrm{au}}([\mathsf{alg},\mathsf{lo},\mathsf{hi}]\Vert\mathsf{ak}_1\Vert\mathsf{ak}_2\Vert\mathsf{pol}))`$, where $`\mathsf{salt}=\mathrm{PRF}_{\mathsf{th}}([5,0])`$, on a fifth kind of input. The wallet proof has $\mathsf{rk}$ in its statement, computes it from the range of rule L and from the keys and policy of rule A, and proves only the policy clause. An *authorization proof*, on $`(\mathsf{alg},\mathsf{rk},\mathsf{sighash},e_{\mathrm{exp}})`$, opens $\mathsf{rk}$, recomputes $\mathsf{msg}$ and proves the whole signature clause. It has the trapdoor branch too.

The detached flag is a constant of the circuit, in block 0 of stmt, and with the class and shape it fixes the circuit id. So a proof that skips the signatures cannot pass for an inline one. A flagged part needs both kinds of proof, on the same $\mathsf{rk}$, $\mathsf{sighash}$ and $`e_{\mathrm{exp}}`$. Rule C3, the mempool (Section 9) and the games $G_l$ (Section 13) then read "part" as a pair of a part and a kind, and Theorem 2(a) gains one collision term.

**The public form (a sketch)** shows the signature, under a [rerandomized key](../../03-keys.md). The scheme must be unlinkable, and unforgeable under shifts of the key that the attacker chooses. This form is a class of part of its own, and no theorem here covers it.

## 7. Stamps and consensus

### Stamps

A merge proof verifies its children and vouches for a single digest, the root of a hash tree over their roots. At the bottom of that tree are the digests $d$ of the parts. Suppose that a stamp covers four parts, and that a miner wants all but the third. The block includes the other three and gives the third's digest as an opaque 32 bytes, a *cut*. Validators compute the same root, so the same proof still verifies.

A stamp's *map* records this pruned tree. It marks each position as an inner node, a cut with its digest, or an *active* leaf with the index of its part. At two bits for each position, a map costs half a byte per part, plus up to three bytes for the part's index, and 33 bytes per cut.

One step of verifying a child is too costly for a circuit: evaluating the child's constraint matrices at a random point. So a merge takes the results as hints, $v_1$ and $v_2$, and passes the duty of checking them upward. This is what the registry is for. The matrices of all the circuits form one array $M$, so every hint is a claim about $M$, and a sumcheck *folds* any number of such claims into one, the *accumulator*. A validator *decides* the last accumulator by evaluating $M$ once, outside the circuit.

**The registry** has a number $\mathsf{gen}$ and a table, both constants of the circuits. The table maps each circuit id, from 1 to 255, to a geometry, the levels at which it is allowed, the geometry of its children, and an arity of 1, 2, 8 or 16. A geometry fixes the proof parameters, and whether the circuit makes wallet proofs or merges. A part's class and shape fix its circuit id. In $M$, id 0 holds the matrices of the hash call itself. The registry's digest is

```math
\mathsf{reg}=\mathrm{B2}(\mathsf{gen},\ \text{table},\ \text{proof parameters},\ M\text{ written out in full}).
```

**A stamp** is $(\mathsf{gen},\mathsf{id},\mathsf{level},\mathsf{root},\mathsf{acc},\text{proof})$. The accumulator $\mathsf{acc}=(r,y)$, with $r\in\mathbb{F}^{53}$, claims that $\widetilde{M}(r)=y$ for the multilinear extension $\widetilde{M}$. A wallet proof has level 0, no accumulator and the statement $X_s=\mathsf{root}=d$. Any other proof has the statement

```math
X_s=H_{\mathrm{agg}}([\mathsf{id},\mathsf{level}]\Vert\mathsf{reg}\Vert\mathsf{root}\Vert\mathsf{acc}).
```

A proof hashes under the proof tags for its $(\mathsf{gen},\mathsf{level},\text{geometry})$. Its transcript starts from the key $\mathsf{reg}$, and its public words are $[1,X_s,\mathsf{id},\mathsf{level},0]$.

**A merge proof** proves three things about its children, which need not be distinct.

1. Each child's $(\mathsf{id},\mathsf{level})$ is in the table, with the expected geometry and a level below the merge's own. The child verifies on its recomputed $X_s$, under the same $\mathsf{reg}$, with the hints $v_1$ and $v_2$.
2. The hints and the children's accumulators fold into $\mathsf{acc}$. The fold hashes under the fold tags, in layout S of [the tower theorem](../recursion/tower-theorem.md) (Section 1 there).
3. Its $\mathsf{root}$ is that of the complete binary $`H_{\mathrm{sn}}`$ tree over the children's roots.

Of the proof tags, a circuit evaluates only those of lower levels.

**The tower** has the following levels above the wallet proofs. A *wrap* has a single child, and makes the proof smaller.

| Levels | Role |
| --- | --- |
| 1 to 8 | merges |
| 9 | wrap |
| 10 | terminal wrap, which gives the *block proof* |
| 11, 12 | merges of the stamps of many blocks (rule C7) |
| 13 | wrap |
| 14 | terminal wrap, which gives the *covering stamp* for those blocks |

The terminal wraps at levels 10 and 14 have one geometry. Every geometry has a parent of arity at least 8 at each merge level above its own. These parents share one geometry, for which there are wraps. There are at most 16 geometries and 16 registries.

Each set of proof parameters comes with a certificate for its Reed–Solomon proximity bound, in the sense of Lemma 2a of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md). [A script](../../code/systems/registry-specification/certificates.py) finds them for the prototype's fifteen sets, and [Lean](../../lean/systems/registry-specification) checks them and evaluates the formulas for the round errors. Each set also meets the side conditions of the theorems on [the proof system](../zero-knowledge/hiding-binary-iop.md), and the circuit builder's duties B1 to B11 in Section 4.9 there. Every nonlinear wire is committed. A commitment in that system is several Merkle trees, or *strata*, and the transcript absorbs their roots, never a state carried in the proof. The salts that hide a wallet proof's Merkle leaves have 8 words.

### Block rules

The rules are for a block at height $t$.

**C0 (header).** The header commits, in separate fields, to:

- the $`\mathsf{txid}`$s, and the $`\mathsf{wtxid}`$s;
- the *evidence section*, which holds the stamps and can be pruned;
- the *durable section*, which holds one map per stamp, in the stamps' order, and any covering stamp and tile certificates, all canonically encoded;
- $\mathrm{ctx}(t-1)$ and a $\mathrm{B2}$ chain over the directory after block $t-1$, which are zero at $t=0$.

A stamp's root is never sent. Rules C3 and C7 compute it from the map.

**C1a (every transaction).**

- Encodings are canonical. Unused flags, the detached flag and the class are zero until an upgrade.
- A transaction has at least one output and, unless it is the coinbase, at least one input. A part counts as both, and a mint as an output.
- Each $`\mathsf{pub}_i`$ is in two's complement, with $`-2^{51}<\mathsf{pub}_i<2^{51}`$. Rule XL1 bounds transparent amounts. Sums are exact integers, with no check on partial sums.
- Every transparent input names a prevout. If $m=0$, a nonzero expiry is at least $t$.
- A transaction other than the coinbase has a fee between 0 and the supply cap, where

```math
\mathrm{fee}(\mathsf{tx})=\text{transparent inputs}-\text{transparent outputs}+\sum_i(\mathsf{pub}_i+\mathsf{f}_i).
```

The coinbase has $m=0$ and no inputs, and binds its height. It alone may carry mints, at most 16 of them, each with $`0<\mu<2^{51}`$. It pays out exactly the issuance scheduled for its height and the unburned fees of the block's other transactions:

```math
\text{transparent outputs}+\sum\mu=\text{issuance}+\sum_{\mathsf{tx}}\big(\mathrm{fee}(\mathsf{tx})-\mathrm{burn}(\mathsf{tx})\big).
```

The burn is 0 if $m=0$, and is otherwise set by the next rule.

**C1b (transactions with parts).** If $m>0$:

- There are at most $2^{10}$ parts. The expiry is the last block of an epoch $`e_{\mathrm{exp}}\in\{e(t),e(t)+1\}`$, and each fee level has $j\le 8$.
- Part $i+1$ has a link in exactly if part $i$ has a link out, and with the same value. The same goes for ports. Part 0 has neither in, and part $m-1$ has neither out. Parts joined by a port share their anchor.
- $\mathrm{fee}(\mathsf{tx})$ is at least $`\sum_i\mathsf{f}_i`$ and at least the *minimum fee* below, in which $`n<2^{16}`$ is the length of a part's memo and $`\mathsf{f}_{\mathrm{slot}}>0`$. Half of the minimum fee, rounded down, is burned.

```math
\mathsf{floor}=\mathsf{f}_{\mathrm{slot}}\sum_{\text{parts}}\big(\sigma+\omega+\lceil n/64\rceil\big).
```

**C1c (block caps).** A block has at most $2^{14}$ / $2^{23}$ input slots and $3^9$ / $3^{15}$ new leaves, mints included. Rule C8 caps tile certificates. We give the remaining values only for scale S:

- bodies and evidence take at most 4,000,000 bytes each;
- maps take at most 2,048 bytes, plus 40 per part;
- a covering stamp takes at most 81,920 bytes, and there are at most 64 other stamps;
- $`\mathsf{f}_{\mathrm{slot}}`$ is 250 base units.

**C2 (anchors).** A part's anchor $h$ is a multiple of 8, with $h\ge 0$ and $`t-G_a\le h<t-1`$. Its entries are filed at $e(h)$.

**C3 (stamps).** Each stamp verifies under the current registry: its $(\mathsf{id},\mathsf{level})$ is in the table, its proof is accepted and its accumulator is decided true. Its root is that of its pruned tree, with each active leaf recomputed as the digest $d$ of a part. Every part is active at least once, and every stamp activates a part that no earlier stamp does. At most one stamp has level 10. The others have level at most 6, and their values $8^{\mathsf{level}}$ sum to at most $8^6$.

**C4 (entries and leaves).** In order, each entry must conflict with nothing in the window, and then joins it. The block's leaves are appended to the forest.

**C5 (pool).** The shielded balance $\mathsf{pool}$ is 0 at genesis. Each transaction adds $`\sum\mu-\sum_i(\mathsf{pub}_i+\mathsf{f}_i)`$ to it, and must leave it nonnegative.

### Listing tiles

Validators keep a *tile list* $C$, which spans the epochs before the frontier in as few tiles as the schedule allows. When a node's tile is ready, it replaces the smaller tiles inside it. In the six-epoch era of Section 3, the list holds $[0,1)$ and $[1,2)$ once two epochs are done, and only $[0,3)$ after three. At the end it holds only $[0,6)$.

At scale L, long tiles can be left to outside builders, who prove them correct with a *tile certificate* (rule C8). A certificate may be late, and the window would then keep growing. So if the frontier falls more than $X$ epochs behind, validators move it on with short tiles of their own.

**C6 (listing).** Epoch $y$ is *closed* at heights $t\ge(y+1)E_b+G_a$, when no more entries can be filed at it. The number of epochs that are due for listing is

```math
U(t)=\big\lfloor\max(0,\ t-G_a-\mathsf{fin}-\mathsf{lag})/E_b\big\rfloor.
```

Let $N$ be the set of the schedule's nodes, which has the era nodes but not the added units. A node $w\in N$ is *ready* at $t$ if $b_w\le U(t)$, and either $`b_w-a_w\le S_{\mathrm{nat}}`$ or some block up to $t$ holds a valid certificate for $w$. At genesis $`S_{\mathrm{nat}}`$ is at least every $Q_j$, so validators build all tiles themselves. That includes each era's tile, so they keep a whole era of entries as well as the window (Section 14).

The list $C$ is empty at genesis, and holds tiles $(v,J)$ with $J=[s,b_v)$. Its *boundaries* are 0 and the ends of its tiles, and $F$ is the last boundary. It is *canonical* if each tile starts where $\mathrm{cl}(b_v-1)$ does. After block $t$, validators repeat the first of these steps that applies:

- (i) Consider the ready nodes $w$ such that $I_w$ lies inside no tile of $C$ and $a_w$ is a boundary. Keep those for which $b_w$ is a boundary, and those with $b_w>F$, provided in the second case that $w$ is longer than one epoch or $C$ is canonical. Take the one with the least $b_w$. Delete the tiles inside $I_w$, and insert $(w,I_w)$ in order.
- (ii) If $U-F>X$, consider the nodes $`v\in N\cup\{u_F\}`$ with $`a_v\le F<b_v\le U`$. Take the one with the largest $b_v$, and on a tie the largest $a_v$. Append $(v,[F,b_v))$, built from the window.
- (iii) Stop, and set $F(t)=F$.

A tile is *new* if it is now in $C$ and was not after block $t-1$. The *runs* of a list are its sequences of seven consecutive tiles. A list of one to six tiles has a single run, the whole list followed by null records. Validators finish with two updates.

- They append to the cover list each run of $C$ that has a new tile, in order of start. Then, if $U$ grew, they append the last run of the unit tiles $`u_0,\ldots,u_{U-1}`$. Repeats stay.
- They append to the directory the new tiles, in order of start, and then, if $U$ grew, the tile of $`u_{U-1}`$. Tiles that are already there are skipped.

A reorganization rewinds $C$, $F$, the tiles, the certificates, the key chains of rule C8 and the window, to which pruned entries return.

Theorems 1 to 3 use this rule only through four *listing facts*, which they take as hypotheses. Roughly, (T1) validators built each listed tile themselves, from all the entries of closed epochs of its node; (T2) the frontier never falls or runs ahead of $U$; and (T3) each epoch and (T4) each era gets its tile on time. Section E of [the ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md) states them exactly. When validators build every tile, as they do at genesis, and the constants and the rows of the era table stay the same along the chain, rule C6 meets all four on any chain of up to 318,864 epochs, or about 3,100 years. This is Lemma (listing) there, with Lemma L of [the tower theorem](../recursion/tower-theorem.md) for (T1) and (T2). [Lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds) proves the steps about $C$ and $F$ for a model of the rule. The model gives a block's steps as a relation, and Lean proves that they stop in one state.

### Pruning proofs

A 67 kB proof in every block would be a lot to keep forever. So the tower has four more levels, which merge the stamps of 32 blocks into one covering stamp. The individual stamps can then be dropped, leaving 2.1 kB per block, plus the maps.

**C7 (covering stamps).** The chain is divided into aligned *block ranges* of 32 blocks, and the registry changes only between them. A block may carry one covering stamp, which names its block range $R$. The stamps of $R$ are those in the evidence sections of its blocks, so earlier covering stamps are not among them.

- The block's height is in $`(\mathrm{last}(R),\ \mathrm{last}(R)+1{,}024]`$. A block range is covered at most once, and not at all if it has no stamps.
- The stamp has level 14 under the registry of $R$. Its root is that of an $`H_{\mathrm{sn}}`$ tree, whose shape the block carries, with at most 64 cuts.
- Each leaf of that tree points to an existing stamp of $R$, by block and number. Leaves may repeat, and the root of every stamp of $R$ appears as an uncut leaf.
- The block is invalid unless $(\mathsf{id},14)$ is in the table of $R$, the proof verifies on the root computed from the shape, and the accumulator is decided true. No other clause of C3 applies.

The caps of rule C3 are there so that a full block range can be covered. Take three geometries of wallet proofs and two of merges, as in the prototype. The range's stamps below level 10 have values $8^{\mathsf{level}}$ that sum to at most $32\cdot 8^6$. Merge them level by level, by geometry, so that at most three merges at level 1 and two at each later level are partly filled. That leaves at most 34 stamps at level 6, six at level 7 and one at level 8. Level 11 merges the block proofs into at most four, and level 12 takes all five. The spare places repeat a child and are cut, with at most four cuts for a merge of 16 and three for a merge of 8, or 57 in all.

Once a covering stamp is more than $E_b$ blocks deep, the evidence of its block range may be pruned and skipped. A validator that skips evidence still checks maps, statements, covering stamps and tile certificates. It differs from an archival validator only on a chain that has $E_b$ blocks of work on top of an invalid block.

### Tile certificates

If $`S_{\mathrm{nat}}`$ is below the length of an era, validators build only the tiles of nodes that span at most $`S_{\mathrm{nat}}\ge 1`$ epochs, the unit tiles and the tiles of step (ii). For the longer nodes they keep running hash chains of tile keys, and a builder proves that its sorted tile holds the same keys as a stretch of one chain. The test is the product test in Section 2.7 of [routed nullifiers](../sets/routed-nullifiers.md). A tile key has 256 bits and does not fit in $\mathbb{F}$, so the test takes two challenges.

**Key chains.** There is one chain for each label slot and one for era nodes, and each starts from $Z_0$. An entry's key for the chain of slot $w$ is its first identifier with its label in slot $w$ written over bytes 28 to 31, and for the last chain it is the identifier itself. When epoch $y$ closes, each chain absorbs the keys of the entries filed at $y$, in chain order and padded with $2^{256}-1$ to a multiple of eight, by steps $`\mathsf{s}\leftarrow h_{\mathrm{kc}}(\mathsf{s};k\Vert k')`$. Validators keep the state of each chain at the start of each epoch, with the counts of entries and of keys absorbed. This costs them 2.5 compressions per entry.

**The relation.** Take a node $v\in N$, and let $`\mathsf{s}_a`$ and $`\mathsf{s}_b`$ be the states of its chain before the epochs $a_v$ and $b_v$, with $n'$ keys absorbed in between. Those keys are the keys of the tile $(v,I_v)$ and the padding. A certificate names $v$ and a root, and validators compute

```math
\chi=(v,\ \mathsf{s}_a,\ \mathsf{s}_b,\ n',\ \text{root},\ \mathsf{bh}),\qquad(\gamma,\delta)=\mathrm{G}(\chi)\in\mathbb{F}^2,
```

where $\mathsf{bh}$ is the hash of the last block before epoch $b_v-1$ closed. For a key $k$ with low 192 bits $`k_{\mathrm{lo}}\in\mathbb{F}`$ and top word $`k_{\mathrm{hi}}\in\mathbb{K}`$, let $`\varphi(k)=\gamma+k_{\mathrm{lo}}+\delta\,k_{\mathrm{hi}}`$. The witness is two lists of $n'$ keys, $x_i$ and $u_i$. The chain leads from $`\mathsf{s}_a`$ through the $x_i$ to $`\mathsf{s}_b`$, the $u_i$ are sorted and give the root as in Section 4, and

```math
\prod_i\varphi(x_i)=\prod_i\varphi(u_i).
```

The padding sorts last, where a tile is padded with the same value, so the honest root is that of $(v,I_v)$. Builders prove the relation in shards, each with a stretch of the chain, a subtree of the tile and the two partial products. Merges check that their children use the same $(\gamma,\delta)$ and have subtrees of one height, and that stretches, subtrees and order join at the edges, and they multiply the products. These circuits have a registry of their own, under the tweak families 7 and 8. In [the prototype](../../code/systems/registry-specification/certificate/src/shard.rs) a shard has $3^8$ tile leaves and a merge has nine children, so an era's tile takes at most [7 / 9 levels](../../code/systems/registry-specification/sizes.out) of merges, and then two wraps.

**C8 (certificates).** A block $t$ carries at most 8 certificates, of at most 81,920 bytes each. For each of them:

- its node $v$ spans more than $`S_{\mathrm{nat}}`$ epochs, and $`t\ge b_vE_b+G_a+\mathsf{fin}`$;
- no other certificate on the chain names $v$, no other in the block names a node that contains $I_v$, and $I_v$ lies inside no tile of $C$;
- its proof is of the last circuit in the certificates' registry, it verifies on $\chi$ and $(\gamma,\delta)$, and its accumulator is decided true;
- the stretch that it vouches for runs from $`\mathsf{s}_a`$ to $`\mathsf{s}_b`$, followed at most by padding; its subtree has first key 0 and last key $2^{256}-1$, and with padding in the rest of the tile it gives the named root; and its two products are equal.

When rule C6 inserts $(v,I_v)$, its record takes the certified root, and the directory takes the count $n$ from the validators' counts of entries.

**Lemma (tile certificates).** Let $\mathrm{G}$ be a random oracle. Let a classical algorithm that makes $q_G$ queries to it, counting those of validators, output a valid chain and a witness for each of its certificates. Then the probability that some certified root is not the root of $(v,I_v)$ is at most

```math
\mathrm{CR2}+\sqrt{q_G\,(\mathrm{CR2}+2^{-149})},
```

for a collision finder that runs the algorithm twice. If $h$ is a random oracle too, evaluated $q$ times in all, it is at most $`q_G2^{-149}+q(4q+3q_G)/2^{256}`$.

*Proof.* Two different lists of $n'$ keys whose chains end in the same state give a collision of $h$: walk both back from the end to the first step whose inputs differ. In the same way, two different lists of $n'$ keys with the same root give a collision. Take the first certificate with a wrong root. Outside a collision its $x_i$ are the keys that validators absorbed. If the $u_i$ were the same multiset, then being sorted they would give the right root, so the multisets differ. In $\mathbb{F}[\gamma,\delta]$ the forms $\varphi(k)$ are irreducible, monic in $\gamma$ and distinct for distinct keys. By unique factorization the two products differ, and their difference $P$ is a nonzero polynomial of total degree at most $n'$. By rule C1c, $`n'<2\cdot 3^{D_{\max}}<2^{43}`$ even [with the padding](../../code/systems/registry-specification/sizes.out), so $P$ vanishes at a uniform point with probability below $2^{-149}$. The string $\chi$ binds both lists, and hence $P$, through $`\mathsf{s}_b`$, the root and $n'$. The two arguments in the proof of Lemma 6 of [routed nullifiers](../sets/routed-nullifiers.md) now apply as they stand, with three digests of $h$ in each query to $\mathrm{G}$. ∎

At the generic strength of $h$, the first bound reaches 1/2 at $2^{84}$ queries, counting both of the finder's runs, and the second at $2^{126}$. Outside this event every listed record is the one that validators would compute. The proof of Lemma L uses the validators' own work only for the contents of the tiles, so (T1) and (T2) hold in that sense. So does (T3), because $`u_{U-1}`$ is built from the window. For an era $[a,b)$, (T4) holds if its certificate is on the chain by the first height with $U=b$. There $F\ge b-1-X\ge a$ and no tile crosses the start of an era, so $a$ is a boundary and step (i) inserts the era's tile.

The lemma is for classical algorithms, and we have no quantum form of its first bound, which rewinds. The second has one. Let $h$ and $\mathrm{G}$ be random oracles, and let $T\le 2^{105}$ count all the queries to them, with those of validators and of a check of the witnesses. Against quantum queries the probability is then at most $6T^2\,2^{-149}+T\,2^{-255}$. This [reaches](../../code/systems/registry-specification/terms.out) 1/2 at $T=2^{72.7}$, above the $2^{63.8}$ that the proofs' round error allows (Section 12).

To see this, record the queries in a database, as in K4 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md). Call it *bad* if it holds a collision of $h$, or a value of $\mathrm{G}$ at some $\chi$ with $`n'<2^{43}`$, together with all the calls to $h$ that check two lists for $\chi$, with different multisets and equal products. A new entry never makes a bad database good. A good one has no collision, so $\chi$ fixes those lists, and a new value of $\mathrm{G}$ makes it bad for a fraction of values below $2^{-149}$. If the $s$-th entry is a value of $h$, it makes the database bad only by equaling an earlier output or one of the three digests in some input, a fraction of at most $4s/2^{256}\le 2^{-149}$. By the proof above, a wrong root makes the database bad once it holds the calls that were checked. Lemmas K4c and K4e there give the two terms.

The proofs of Theorems 1 and 2 read a tile only through its keys, so given witnesses for the certificates too, they go through with this one term added. Theorem 0 does not extract those witnesses, and Section 9 of [the tower theorem](../recursion/tower-theorem.md) sketches the extension. A certificate shows that a root is correct, but not that anyone will serve the tile.

### Changing parameters

Parameters and the registry change only at the start of an epoch. A change must:

- keep $f_0$, $U$ and $t-G_a$ monotone, with $U$ rising by at most 1 per block;
- leave closed epochs closed, and leave $\mathrm{sched}(e)$ as it is in eras that are open;
- keep $X\le 7$ and within the bounds of each row of the era table whose era has not ended, and keep the block caps within what tiles of depth $`D_{\max}`$ can hold.

Every $f_0(y)$ is evaluated under the parameters of height $y$. The fee unit and $`\mathsf{f}_{\mathrm{slot}}`$ change only with the branch id. A new value of $`S_{\mathrm{nat}}`$ applies to the nodes of eras that have not begun, and the key chains start with the first era that needs them.

### The transparent pool

The transparent pool works as in Bitcoin, and we specify only what the theorems need from it. The rest is left for the branch id to fix: a set of *scripts* with canonical encodings, a set of hash types that contains ALL, a deterministic test $\mathrm{Auth}(\text{script},\text{data},\text{digest})$, a maturity depth of at least 1, and byte caps. We also leave open the choice of its signature scheme SX, a stateless post-quantum one such as SLH-DSA or ML-DSA. Assumption XS of Section 13 says what it must meet. Neither Auth nor SX may hash under a proof tag or fold tag.

A *single-key script* is the $\mathrm{B2}$ digest, under its own personalization, of the name of SX and a public key. Every branch id reads it by rule XL5. The five rules hold for every $m$, and read no stamp, entry or leaf.

**XL1 (amounts).** A transparent output is an amount and a script. The amount is between 0 and the supply cap, and a transaction's transparent inputs and outputs each total at most that cap. An output's *name* is $(\mathsf{txid},\text{position})$, and a prevout is a name.

**XL2 (digests).** The $\mathsf{txid}$ and the $\mathsf{sighash}$ each bind the list of prevouts, the list of outputs and the payer indices, in an injective encoding. The $\mathsf{txid}$ of a coinbase also binds the height of its block. Hash types and authorizing data lie outside both digests, and inside the auth digest.

**XL3 (unspent outputs).** A validator keeps the set of *held* outputs, which is empty at genesis, and applies transactions in chain order. The prevouts of a transaction must be distinct names of held outputs. Those outputs supply the amounts and scripts that C1a, XL5 and the $\mathsf{sighash}$ read, and are then removed. After that the transaction's own outputs are added. A reorganization undoes these steps.

**XL4 (coinbase).** A block has exactly one coinbase, which is its only transaction with no part and no input. The held outputs of a coinbase carry its height, and can be spent only at the maturity depth or deeper.

**XL5 (signatures).** Each input carries a hash type, and authorizing data within its cap. Auth must accept that data on the input's *signature digest*. This is a $\mathrm{B2}$ value, under its own personalization, over an injective encoding of the hash type, the data that the type covers, and the input's name, amount and script. Every type covers the branch id and $`\mathrm{B2}(m,\mathsf{eff}_0,\ldots,\text{mints})`$. Type ALL, the only one allowed if $m>0$, covers the $\mathsf{sighash}$ itself.

For a single-key script, Auth accepts exactly a public key that hashes to the script, together with an SX signature on the signature digest that verifies under that key.

## 8. The custody device

The device has a seed, a screen and a button. It has no view of the chain, no calendar and no memory between calls, and the host that tells it everything may lie. Its job is to tell the user, all the same, the most that a transaction can cost. It recomputes the $\mathsf{sighash}$ from the notes behind it, so a lie about a note gives a signature on a transaction that no chain accepts. And it builds every output itself, so the host cannot send the change somewhere that the owner will not find it.

A request to sign holds the transaction's effecting data, up to four disjoint ranges $[\mathsf{lo},\mathsf{hi}]$ under one $\mathsf{sighash}$, and the openings of all the parts in those ranges. It has one account blob for each policy, and each policy occurs in only one range. With each blob come the public key $\mathsf{ak}$ that is to sign and its *key tag*, the token by which [the signer](../signing/ladder-hypertree-signatures.md) recognizes a key as its own. From these the device recomputes the pins, the salts $\theta$ (Section 10), the effect commitments and fee ladders, the note commitments, the links, the $`\mathsf{eff}_i`$ and the $\mathsf{sighash}$.

The rules use a few terms from delivery (Section 10). A payee hands out a *handle* $\eta$, the hash of a *body* that gives an address $\mathsf{pk}$, a secret $s$ and any KEM key. A handle has an index $\mathsf{idx}$ within its account, a class, an interval $I$ of 16 epochs and a deadline $D$. With the step *Open*, the payer's device turns a handle into a *channel key* $K$, which it gives the host inside a sealed *token*. The handshake travels on chain in a *carrier* transaction (mode C) or through a mailbox (mode M), or there is none, because the handle itself is a shared secret (mode P). Each part also has a *part key*, from which its randomness comes, and its memo holds a sealed *log* of what it did.

### Sessions

A device has little RAM, and a request can be far larger. So the device takes a request as a stream of *items*, reads each of them once, and keeps only what later steps need. Rule D0 says how, for every call. The calls are *approve* (rules D1 to D5, with Open as one of its steps), *certify* (D5), the calls of D6, the generation of a key, and those of Section 3 that enroll, name, renew or export.

A *session* is one run of the firmware $\Pi$ on one call. Its steps are of five kinds: a *read* takes an item from the host or a trusted path, a *show* draws a page, a *press step* waits for the button, a *key call* uses a secret, and a *send* writes to the host or a trusted path. A send may go by QR codes on the screen. Those frames are not pages, and no press counts under them.

The *secrets* are the seed; each $\mathsf{sk}$ and all that is derived from it, other than its $\mathsf{ak}$, key tag and public cache; the device keys, and the keys that seal blobs and contacts; the transparent secret keys and their ancestors; and the bytes of a signature, blob or contact until they are sent. There are five key calls.

- *Derive* returns any other value that $\mathrm{H2}$ gives under the seed, a device key or the key for contacts. Examples are the view seed of a single account, a contribution, a restore tag, a hot seed, the key for tokens and the codes on the screen.
- *Gen* returns an $\mathsf{ak}$ with its key tag and cache, or a transparent public key.
- *Seal* returns a blob or a contact, and *Unseal* returns its contents or refuses.
- *Sign* returns a signature, by rule D5 or under SX.

A value is *open* if $\Pi$ computes it from the items read and the results of Derive, Gen and Unseal. Open does not mean public. The view seed is open, and other rules say when it may leave the device. But spend authority does not rest on hiding it.

**D0 (session).**

- (a) *One at a time.* A session starts from the idle screen with RAM cleared, and drawing the idle screen ends it. Only the seed and the firmware persist, and no step of a call writes them. Generating, importing and wiping a seed are not calls in this sense. They read nothing from the host, and send it at most a fixed message.
- (b) *One reading.* Each datum of a request lies in one item. A read copies its item into RAM whole, and every later use is of that copy or of values computed from it. Nothing is parked with the host, and only the steps of $\Pi$ change its state. A request that would not fit is refused, by a test on its counts.
- (c) *Presses.* A show redraws the whole screen, and nothing else is drawn until the press step that follows it has ended, except the idle screen. A press step returns no value. It takes the first push that begins after the page has stood for a fixed time, the *dwell*, with all buttons up. Any other push is dropped, or stops the session.
- (d) *Approval.* A call that signs, seals or exports ends its review with a page that comes after all its reads, and after all its tests outside key calls. The press under that page is the *approval*. Sign and Seal run only after it, on values held in RAM, and no read follows it. What a call *exports*, such as a hot seed, a restore tag, a handle's body or a node of a key tree, is sent only after it.
- (e) *Secrets.* Secrets enter only key calls, whose arguments are open. The calls to $\mathrm{H2}$ are tagged as in Section 2, so no input of Derive is one that gives a secret or that Seal uses. What Sign and Seal return goes to sends, in order, and nowhere else. The pages, the tests outside key calls, the contents of all other sends and the choice of the next step are open. Another key's signature is read to its last row, and only then accepted or refused.
- (f) *Stops.* The host or the user may stop a session at any step. A stop, a refusal or a failed test sends one fixed message and draws the idle screen. The clock serves only for the dwell, and for a fixed limit on waiting.

In enrolling an account with another device, three values leave before the approval: the device's commitment, its contribution and $Z$. Each is open, and is sent after a press under a page that shows the ids. We do not count them as exports. The blob and the restore tag wait for the approval.

### Signing

**D1 (open).** The device checks that, for each range:

- $`\mathsf{lo}\le\mathsf{hi}<m`$, and every part in the range commits to this $(\mathsf{lo},\mathsf{hi})$ and to the policy of a blob;
- the parts have the base class, and no effecting flag set except perhaps link out;
- the pins open to notes whose $\mathsf{nk}$ the device derives, at any index or date;
- every output opens, as a commitment or as a checkpoint string under its $\mathsf{mk}$, and so do both links;
- rules L, O and B hold, under a branch id that it knows.

The range answers for the transparent inputs and outputs whose payer index is in $`\mathcal{Q}=\{\mathsf{lo},\ m+\mathsf{lo}\}`$. A request with $m=0$ has no range and one payer index. It must have a nonzero expiry, which is shown as a date, and rule D4 shows its lines for $\mathcal{Q}$ with $\mathsf{pub}=0$. A request with no payer index is refused.

**D2 (transparent items).** A call is for one network, that of its blobs, or one shown on the screen if $m=0$. The network fixes the device's transparent keys, the form of addresses, and which scripts count as its *own*: the single-key scripts of its keys at small indices.

The device signs for a payer index in $\mathcal{Q}$ only if all the inputs under that index are its own. It signs no other transparent input, and does not sign with a key that also occurs under a payer index outside the call. Its signatures have hash type ALL, so they cover all inputs, outputs and payer indices. Each of its own payer indices is shown with the seed's code, the network and the transparent accounts involved. The *transparent loss* of such an index is its inputs less its own outputs. The device refuses a call in which the inputs or the outputs under an index in $\mathcal{Q}$ total $2^{51}$ or more, which rule XL1 excludes.

**D3 (build).** The device builds every output itself. For an own output or an output to a payee, it computes

```math
(\mathsf{hdr},x)=\mathrm{Note}(k,t,\mathsf{chk},\mathsf{pk},a,v,\text{proved},\text{memo class}),
```

with $\mathsf{sp}=0$. Here $k$ is the output key, and the tag $t$ and check bits $\mathsf{chk}$ are what the recipient scans for. Section 13 writes the function out. Outputs are of three kinds.

- *Own outputs* are derived from the part's account, $`e_{\mathrm{exp}}`$ and $t$. Output 0 is always one. Any other own output in asset 0 has $v=0$ or is worth at least the dust limit.
- *Outputs to a payee* have $v>0$. The address comes from a body that hashes to the handle shown, or that has a Merkle path under a contact id shown (rule D6). The channel key comes from a token that Open sealed for this $\eta$, $\mathsf{pk}$ and $\mathsf{pol}$, or is derived again from the carrier's part key (in mode P, from $s$). The channel's counter is below $2^{16}$. Its *lane*, which keeps apart the counters of the payer's several hosts, is within the handle's bounds, and so is $`e_{\mathrm{exp}}`$. The log records $(k,\mathsf{pk})$.
- *All other outputs* have $v=0$. Each is padding, a checkpoint string, the opening of a channel, which is shown, or a *mailbox checkpoint*, which logs a channel accepted in mode M. These do not use $\mathrm{Note}$. Unless it is a checkpoint string, $x$ is the commitment to a dummy note. The header is dummy data too, except for a carrier's box header, which is computed afterward from $x$ (Section 10).

Dummy data, checkpoint counters, the link's salt and the randomness of Open all come from the part key. The device writes the memo, with one memo class per part. The one exception is a carrier's token in an account with co-signers. Each of them would seal a different token, yet they must sign the same bytes. So the host supplies that token, and the signers do not check it. A device that cannot open it later derives $K$ again from the carrier's part key.

**D4 (show).** The device shows the following for each range, account and asset, with the account screen. It never nets one range against another.

- The inputs, the own outputs and their number, and the caps $\mathsf{f}(\mathsf{kc})$, as "fee up to".
- The *loss*, which is the inputs, less the own outputs, plus the caps.
- Each payee, with the mode, the value and the memo as it is sealed.
- For $\mathcal{Q}$, whether or not the device signs for it: the transparent loss of each own payer index, every transparent output, and a line "unknown or fee" with $`\max(0,\ \sum\mathsf{pub}+\text{transparent inputs}-\text{transparent outputs})`$. The transparent loss offsets nothing else.
- The outflow on each link at a boundary of the range. Its destination is named only if the neighboring part is opened in this call. Inflows offset nothing.
- Any flags that claim a device number (Section 10), and the expiry, as dates.

An account has a *gain* if, in some asset, its own outputs and its payees' together exceed its inputs. No flag or asset is exempt from this test. The device refuses a gain if $\mathsf{RU}=0$ or $`e_{\mathrm{exp}}>\mathsf{RU}`$, and warns of one if $\mathsf{bit}$ is set.

**D5 (sign).** One approval signs one $\mathsf{msg}$ per account, and every co-signer runs D1 to D4 for itself. A chain key only certifies, on a separate approval. That screen shows the account, a direct key $\mathsf{sub}$, which the user compares with the delegate's screen, and a finite $\mathsf{until}'$ no later than the leaf's $\mathsf{until}$.

A hardware fault could make one of our ladders sign two values, as in the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) on SPHINCS. [Genêt](https://eprint.iacr.org/2023/042) recommends redundancy checks against such faults in SPHINCS+. Our device computes everything twice, key generation included, and an unattended signer uses a different core each time.

- Each step of the review is computed twice while its item is in RAM, and the results must agree.
- Before the last page, the device stores two copies of what it is to sign: the key's branch, index and type, $\mathsf{ak}$, the key tag and $\mathsf{msg}$. The signer works from one, and the other guards the output.
- Key generation returns only what both of its passes give.
- Signing makes two passes, both after the approval. Each reads the seed and parameters afresh into wiped working memory, and refuses unless the key tag fits $\mathsf{ak}$. The parameter structure hashed into $\mathsf{sk}$ is the very one that the pass uses.
- The first pass emits nothing. It keeps a 16-byte tag for each chunk of the signature, keyed by a PRF of the message digest, the heads (the first nodes of the hypertree's levels), and the instance and chunk numbers.
- The second pass emits a chunk only if its tag matches and the two copies agree, and stops at the first mismatch.

A fault that strikes both passes alike goes undetected. After one such fault in our signer, each of a classical forger's tries succeeds with mean probability $2^{-68.9}$ (Section H of [the signature's page](../signing/ladder-hypertree-signatures.md)).

### Receiving

**D6 (receive).** Given a blob and an index $\mathsf{idx}$ in range, whose deadline has $D\le\mathsf{RU}$, the device derives $\mathsf{nk}$, $\mathsf{pk}$, $s$, the KEM keys and the handle. It shows the account screen, the handle, the mode and the dates. It warns if $\mathsf{bit}$ is set or the mode is M. A handle that a host makes without the device is only as trustworthy as that host.

A payee can also vouch for many handles at once, so that a payer has only one string to compare. On an approval with the same display, the device builds a Merkle root of such handles, and signs $(\text{tag},\mathsf{aid},\text{root},\text{class},I)$ under its identity key, where $\mathsf{aid}=\mathrm{F}(\mathsf{vs};\mathsf{pol})$. Delegates and mode M are excluded. The string to compare is the *contact id*, which the device computes from the blob:

```math
\mathsf{cid}=\mathrm{H2}(\mathsf{aid},\ \text{the identity keys of each quorum}).
```

The payer checks $\mathsf{cid}$ against the payee's screen. When paying, the payer's device shows either $\mathsf{cid}$ or a *contact*, which it sealed earlier on an approval that showed $\mathsf{cid}$. A contact has a name, 33 bits of $\mathrm{F}(\text{contact key};\mathsf{cid})$ and an expiry, which must be at least $`e_{\mathrm{exp}}`$. At every Open and every payment, the device checks the Merkle path, the class, the interval $I$ and the signatures of a full quorum.

No theorem says which payee a contact's 33 bits stand for, or which account the account words of Section 3 stand for. Both are keyed by secrets of the device, so a host cannot search for a match on its own. If $\mathrm{F}$ is a random function, two given contacts with different ids share their bits with probability $2^{-33}$, and two given accounts with different policies share their words with probability $2^{-66}$.

### A device without state

The design aims at [a device with no memory that matters](../../goals.md#r39). It should keep only its seed, no key should be limited to fewer than $2^{64}$ uses, and cloning, restoring, rolling back or replaying what the host holds should never cost funds. Three more rules serve that aim.

- Every output of the device is a deterministic function of the seed, the request and the approval.
- All the screens of a review, and its approval, lie in one session (rule D0). There is no call to resume. An interrupted output is approved again, and repeats the same bytes.
- A call without an approval returns no secret. Nor does it send an open value that is a seed, a symmetric key or a private key, such as $\mathsf{vs}$ or the key for tokens, apart from the contribution and $Z$ in an enrollment. Nodes of the key trees are exported only on an approval that shows their range.

Most of what might have been device state is derived from the seed or held by the host, and that has some costs.

- Reusing an index or a counter costs privacy. If $t_0$, the tag of output 0, repeats, a fee can also be raised up to the cap shown (Section 10), and a repeated hot seed puts the hot funds at risk.
- A replayed token pays the same shown payee, but the payee may miss the note until it is delivered again from the payer's seed.
- The device cannot revoke anything. A retired account can still spend, an old contact pays old keys until it expires, and a delegate certificate lasts until $\mathsf{until}'$. A pending approval stays valid until the expiry shown, so approving a second payment can pay twice.

For the shielded funds of an honest account (Section 13), Theorem 2 bounds what any host can take by the positive losses shown in executed approvals, however it clones, restores or replays. It does not prevent the losses above, or the four listed after it. The first rule is why clones need no separate treatment: they give the same answers as one device. The lemmas on re-delivery and recovery in Section 13 say when what remains can be found again. Mode M falls outside the aim, since a host can drop its checkpoint.

### One reading of a payment

Rules D1 to D5 speak of the whole request, and D0 lets the device see each item once. The following order of reading reconciles them. It takes each list that enters the $\mathsf{sighash}$ to be hashed in order under a node of its own, as in ZIP 244, so that one running state of $\mathrm{B2}$ serves for a list.

1. *The head* gives the branch id, the expiry, $m$, the ranges and the counts. The device tests that it knows the branch id, and that the ranges are disjoint and lie below $m$. For $m=0$ the head also gives the network, which is shown, and the one payer index, and the expiry must be nonzero. A request with no payer index is refused.
2. *The accounts.* For each blob the device shows the account screen, and it refuses a second blob for one policy. It keeps $\mathsf{pol}$, $\mathsf{vs}$, $\mathsf{uw}$, $\mathsf{ak}$, the key tag, $\mathsf{RU}$, the flags, the range and what names the account on later pages.
3. *The parts,* in order. A part outside the ranges is hashed as it comes, and only its link is kept, for the next part. A part in a range is read in four stages.
   - Its fixed fields, $t_0$ and the openings of its links. These give the part key, the link out and the test of the link in. The device shows any flag that makes a claim. At a boundary of the range, the device keeps the carries and the part's account for the closing pages.
   - Its slots. The device keeps the pin of a spend, or the $\mathsf{mk}$ and $c'$ of a checkpoint, and adds to the log and the running sums.
   - Its outputs. For a payee or a new channel the device reads the body and any token, or in place of the token what names the carrier's part key. A mailbox checkpoint comes with its record. For a contact it goes on to the contact or $\mathsf{cid}$, the preimage of $\mathsf{cid}$, the Merkle path, and the quorum's signatures row by row. The opening of a channel is shown here. Each output is built, and its $(x,\mathsf{hdr})$ goes into the running digest for $`\mathsf{eff}_i`$ and its header into the one for $\theta$. The device keeps $x$, the record in the log, what it will show of a payee, and a carrier's blob and token. After the last output it tests rule B, computes $\theta$, $E$ and $w_0$, and seals the log into the digest.
   - Its memos, one for each output after the first. Each payee is shown on one page with its mode, value and memo, also in memo class 0, where there is no memo. Each memo is then sealed and hashed. The carrier's blob and token and then $w_0$ complete $`\mathsf{eff}_i`$, and the part's data are dropped, except for its link and token.
4. *The transparent inputs, then the outputs.* The device derives its own scripts. For each payer index in a set $\mathcal{Q}$ it keeps three sums, the keys used and whether all the inputs are its own, and it notes which of its keys occur elsewhere. It keeps the name, amount and key of each own input, and shows each output.
5. *The closing pages* show the sums for each account, asset and range, the remaining lines of D2 and D4 for each $\mathcal{Q}$, the outflows on boundary links and the expiry, after the test for gains. The device computes the $\mathsf{sighash}$, each $\mathsf{msg}$ and each signature digest, and shows the last page.

Each step uses only its item and what earlier steps kept, and together they make every test and page of D1 to D4. After the approval the device sends the tokens and the signatures. [A model](../../code/systems/registry-specification/one_reading.py) runs this order beside the rules on a whole request, and counts the bytes held. It leaves out contacts and requests without parts. The review of a $(2,2)$ payment takes 6 kB of RAM, and that of the largest part, with 31 memos of 528 bytes, takes 11 kB. A transaction of 1,024 parts, 64 of them of that size and under eight accounts, with 64 transparent inputs to sign, takes 13 kB. These figures include 1 kB of scratch space, enough to check a signature one ladder layer at a time, and leave out the working memory of the KEM and of SX. [The signer](../../code/signing/ladder-hypertree-signatures/device/run.out) needs 8.8 kB of its own, after the review has freed its buffers.

The other calls have short requests. Signing a root of handles reads the blob and then the indices, and keeps one path of the Merkle tree.

### Calls are atomic

Theorem 2 treats each session as one *atomic* call on the data that the device reads, and each press as approving the page under which it was made. This is property AT of Section 13, and rule D0 is there to give it. Without clauses (b) and (c), a malicious host could steal in two ways, and neither involves breaking a hash.

**Changing the data.** Suppose that the device forgot the request after showing it, and fetched it again for each signing pass. The host could then have one thing shown and another signed.

**Stealing a press.** Suppose that the host stalls after one page, and the impatient user presses again. A device that kept that press would use it to approve the next page, unseen.

For a sequence $x$ of items, the *atomic call* $\mathrm{At}(\text{seed},x)$ is $\Pi$ with each read answered from $x$ and each press step answered by a press. Rule D0 and the order above ensure that, in a call to approve, the call's tests, pages and messages are the ones D1 to D5 specify for the request $x$. An attacker chooses the items, the pushes, their times and the stops. Any fault is one that Assumption SIG allows, so it lies inside Gen or Sign, and we count it as an argument of that call. How long a computation takes is not modeled.

**Lemma (atomic calls).** Let a device follow rules D0 to D6.

- (a) A session's pages, presses, key calls and sends are a prefix of those of $\mathrm{At}(\text{seed},x)$, for every $x$ that extends the items read. At most the fixed message and the idle screen follow.
- (b) Each press began under the page logged with it, after the dwell. A byte that Sign or Seal returns, or that the call exports, leaves only after the device has read all the items that $\mathrm{At}$ reads, every test outside key calls has passed on them, and every page up to the approval has been pressed in this way. What is signed, sealed or exported is what $\mathrm{At}$ signs, seals or exports on those items.
- (c) A program without the secrets can run the session, given oracles for the key calls. It calls Sign and Seal only after an approval. Every message other than their bytes, and the step at which the session ends, can be computed from the attacker's choices and the results of the key calls.

*Proof.* (a) Induct on the steps. By D0(a) both runs start in the same state, and no item, push or RAM comes over from an earlier session. A read gives both the same item, a press step returns no value, and a key call is a function of the seed, its arguments and the fault. By D0(b) nothing else changes the state. The clock can only delay a press step or stop the session, and D0(f) says what follows a stop.

(b) By D0(c) a page stays unchanged until the press step under it ends, and that step takes only a push that began after the dwell. A session leaves a page for another only through such a step. By D0(d) Sign, Seal and exports come after the approval, whose page follows all reads and all tests outside key calls. A failed test would have ended the session. So the items read are all that $\mathrm{At}$ reads, and by (a) the pages before the approval and the steps after it are those of $\mathrm{At}$.

(c) By D0(e) every step outside a key call works on open values, and the arguments of key calls are open. So the program keeps the RAM of $\Pi$ outside key calls, asks its oracles for their results, and forwards what Sign and Seal return for as long as the session lasts. By induction each open value is computed from the items and from results of Derive, Gen and Unseal. A session ends by a stop, by a test on open values, by a refusal of Unseal or Sign, when the output of a key call ends or stops at a mismatch (D5), or at the end of the call. Each of these is fixed by the attacker's choices and the results of the key calls. ∎

Both runs get the same items, so every test gives the same answer in both, and the lemma has no error term. The host may choose an item after seeing how the device took the earlier ones. That is no advantage, since the device is deterministic: what a session does before a read is what the atomic call does on the items so far, cut short there. The lemma serves spend authority, and says nothing of which open values a host may learn. Part (c) is what a reduction uses. By the tags of D0(e) and Assumption PRF, it may answer Derive by a random function that is independent of every $\mathsf{sk}$.

The lemma further yields Assumption R of [the device bound](../signing/device-authority-quantum.md), in the fault-free setting of that page and for a device with the additions in its Section 7. Nothing is read again, so its clauses on the chain and on sweeps are empty, and its event Rv cannot occur. Derive returns what that page hands out, the key tag is its seal on a public key, and the check of another key's signature is one call of Ver. A padded signer gives up at a point fixed by the counters in the whole signature and the public ones of the fingerprint, which that page's game releases for an interrupted call too.

A device that cannot hold what a request needs refuses it, and the payment must be split. Section 8 of the device bound has a *review rule* for a device that parks data with the host instead, and reads them back against a hash chain.

## 9. Network roles

Wallets make proofs, aggregators and miners merge them, validators check the result, and servers hand out old data.

### Merging and cutting

Level 1 of the tower merges 16 wallet proofs at a time, or 2 at low load, with one circuit for each geometry of wallet proof. Higher levels merge 8 proofs or 2, and a covering stamp takes two levels of arity 8. One circuit serves all the levels at which it is allowed, so [the prototype's registry](../../code/systems/registry-specification/block_bench.out) has only 24 circuits. Their *round error*, the probability that any one challenge rescues a false claim, is at most $2^{-132}$.

Of the things that one might want to do to a stamp, only [merging](../../goals.md#r26) needs a new proof. It takes at most a cut to unmerge, drop a conflict or an overlap, move a stamp to another transaction, or reuse it in a later block. One stamp can mix anchors and epochs, so there is no operation that *lifts* a proof to a newer anchor before merging.

Cuts have two limits. If many scattered cuts make a map exceed its cap (rule C1c), the miner merges afresh. And a cut stamp still has its old proof, so anyone can recognize it. To unmerge unlinkably takes a further, hiding proof (Proposition 2 of [the page on stamps](../recursion/subset-closed-stamps.md)).

### The mempool

A host may prove one approved transaction several times, at different anchors. Each result is a *version*, named by the $\mathsf{txid}$ and the hash of its parts' digests $d$. The mempool takes a version only if it meets rules C1 and C2 and comes with valid stamps that cover it. The anchor must be less than 64 blocks old when the transaction is first seen, and a new version is relayed once the old anchor has expired or is in the last quarter of its life. A transaction replaces a conflicting one if it has a higher fee rate and adds at least one minimum fee. Anonymous submission needs a small proof of work.

Raising a fee takes a 33-byte message, a level and its $w_j$, and the mempool keeps the highest level that it has seen. Which of the nine levels is in use is public. Whoever can compute the top of the ladder can raise the fee to its cap, and that includes the prover, a co-signer and a holder of viewing keys.

A merged stamp is relayed only if it is useful and leaves room in the tower for further merges. Its active leaves must be $n$ distinct parts, all already seen and still pending, with none repeated. It must double the coverage of the known stamps at its level, and

```math
\mathsf{level}\le 2+\big\lfloor\log_8\big(\max(n,16)/16\big)\big\rfloor.
```

Wraps are not relayed.

### Watching the tower

Up to about 100 transactions per second, every wallet proof can go to every validator. At 89 kB each, that is 9 MB per second. Checking them, at 4.6 ms each, takes [about half a core](../../code/systems/registry-specification/sizes.out). Miners do the merging, and the mempool counts a part only if it has seen the part's own wallet proof.

This gives a check that does not depend on recursion. Under the *tip policy*, a validator verifies the wallet proofs itself, and lists any mined part whose wallet proof it never saw. A recipient or an exchange may wait for those proofs to appear. The policy only monitors, since a miner can always withhold a wallet proof and the block is valid all the same.

At higher rates the traffic is sharded, and each wallet proof goes to several aggregators of its shard.

### Validators and servers

For a $(2,2)$ part, a validator computes [about 35 hashes](../../code/systems/registry-specification/block_bench.out), makes 2 to 4 lookups in the window, and later sorts the part's keys into tiles. A merged stamp takes at most 66 ms to check (Section 14). So even 65 stamps, which is a block's cap with a covering stamp, take less than 4.3 s on one core.

An *archive* keeps the transaction bodies, the tiles, and the stream of outputs that wallets scan (Section 10). A *sync server* serves tiles as static files. A wallet asks it for a *bucket*, which holds all of a tile's keys with a given prefix, the two keys on either side, and the two Merkle paths at its ends. For a tile of $n$ keys, as counted in the directory, the prefix has $\lfloor\log_2(n/64)\rfloor$ bits, but at least 0, and for an inner node at most the 32 bits of the label. Between those limits a bucket holds 64 to 128 keys on average. At scale L the labels are too short for the inner nodes of 20 epochs or more, whose buckets hold up to about 400 keys.

## 10. Delivery, wallet rules and recovery

Suppose that Alice and Bob share a key, and that Alice numbers her payments to him 0, 1, 2 and so on. From the key and the number, both can compute a *tag* and an output key. Alice puts the tag in her output's header, followed by the encrypted value. Bob computes the next few tags in advance and watches the chain for them. When one appears, he decrypts the value and derives the rest of the note. So a note is delivered in 16 bytes, with no trial decryption.

The cost is the counter. If Alice ever uses a number twice, the same tag appears twice on chain, and anyone can link the two payments. Much of this section is there to prevent that, even when she has several hosts or restores one from a backup. The rest makes sure that when a host is lost, the seed and the chain can recover the funds. Consensus sees none of these rules.

In this section $e$ is the expiry epoch $`e_{\mathrm{exp}}`$ of the transaction at hand, $t$ is a tag, $m$ a counter, and $d$ the *device number* of a host (see below). $T$ is the height of the host's tip. A block is *final* once it is 10 blocks deep, which is a shorter wait than the margin $\mathsf{fin}$. A *draft* is what a host builds for one transaction.

### The key trees

The view seed $\mathsf{vs}$ is the root of seven key trees. Each is a binary tree in which a key derives its two children, as in the PRF of [Goldreich, Goldwasser and Micali](https://doi.org/10.1145/6490.6503). So a few nodes give the keys for a range of time, and for nothing outside it. In [our prototype](../../code/systems/registry-specification/delivery/src/lib.rs) the trees of epochs have depth 20 and those of intervals depth 16, which is enough for $2^{20}$ epochs. Assumption PRF covers each tree as a whole, so our bounds show no factor for the depth.

Five trees have a leaf for each epoch $e$. The leaves $`\mathsf{own}_e`$, $`\mathsf{chg}_e`$, $`\mathsf{det}_e`$ and $`\mathsf{self}_e`$ serve the account's *own outputs*, such as change, and $`\mathsf{log}_e`$ gives the part keys. The other two have a leaf for each interval $I$, which spans the 16 epochs from $16I$. The leaf $`\mathsf{ik}_I`$ gives the secrets and KEM keys of handles, and $`\mathsf{nt}_I`$ their nullifier keys.

### Handles

Alice and Bob come to share a key through a *handle*, following [the page on sealed handles](../delivery/sealed-address-handles.md). Bob makes a *body* that holds a fresh address $\mathsf{pk}$, a secret $s$ and, in most cases, a KEM public key. The handle is its hash, $\eta=\mathrm{G}(\text{body})$. He publishes the body sealed under $\eta$, as the *handle entry*. So the 32 bytes that he gives Alice let her find the body, decrypt it and check it.

Everything in the body is derived from $`\mathsf{ik}_I`$ and $`\mathsf{nt}_I`$ at the handle's index,

```math
\mathsf{idx}=(I,\ \text{epoch of issue}\bmod 16,\ d,\ \text{class},\ j).
```

Rule D6 keeps the serial number $j$ small, so that recovery can try every index. In general $`j<64`$. In mode P (below) $`j<4`$, and a bulk account has $`j<4{,}096`$ in mode C.

The class fixes the mode, the *gap* $g=4$, and the number of *lanes*, 1 or 16. The interval fixes two dates: the deadline $D=16(I+2)$, and the *last use* $D+128$. The payer's device opens a channel only if $`16I\le e<D`$, and pays on it only if $16I\le e\le D+128$.

### Opening a channel

A *channel* is a shared key $K$, tied to a handle. To open one, the payer's device draws a nonce $\nu$ and runs the KEM, which gives a ciphertext $\mathsf{ct}$ and an encapsulated key $\mathsf{key}$. It sets

```math
K=\mathrm{G}(\nu,\mathsf{start},\mathsf{ct},\mathsf{key}),\qquad\mathsf{conf}=\text{16 bytes of }\mathrm{G}(s,K,\nu,\mathsf{start},\mathsf{ct}).
```

Here $\mathsf{start}$ is the epoch in which the channel starts, if the handshake goes through a mailbox. A handshake on chain is dated by its block, so there $\mathsf{start}$ is just a constant.

The *handshake blob* gives the payee $\nu$, $\mathsf{ct}$ and $\mathsf{conf}$, and in mode M also $\mathsf{start}$. Because $\mathsf{conf}$ depends on $s$, only a holder of the handle can open a channel. The three modes differ in how the blob travels, if at all.

**Mode C (on chain, the default).** The payer sends a *carrier*, a transaction that pays nobody. Its memo ends with the blob, which takes 816, 1,136 or 1,616 bytes with ML-KEM-512, -768 or -1024, and with a 120-byte *token* in which the payer's device has sealed $(\eta,K,\mathsf{pk})$ for its own later use.

The payee finds the carrier by the header of one of its outputs, $x$, which has value 0. That *box header* is a tag $t=\mathrm{G}(\mathrm{box},s,e,i)$ with $`i<4`$, followed by the 8-byte check $\mathrm{G}(s,e,t,x)$. Every final blob with $`16I\le e<D`$ counts, and its channel starts in the block after the carrier's. The payer waits until the carrier is final before paying.

**Mode M (mailbox).** The blob goes to mailboxes off chain, and the payee accepts it only within 2 epochs of its $\mathsf{start}$. The chain then holds no record of $K$, so the payee writes a *mailbox checkpoint* $(\mathsf{idx},\mathsf{start},K)$ into one of its own logs. Until that is final, the channel's notes are *provisional*. This mode is not safe against a malicious host on the payee's side, which can drop the checkpoint.

**Mode P (private).** The handle is a secret, shared with a single paying account, and $K=\mathrm{G}(\mathrm{keyP},s)$. There is no KEM and no blob, and the channel starts in epoch $16I-1$.

Anyone who holds a handle can recognize its carriers, and in mode P can compute $K$. What delivery hides beyond that is Assumption DEL of Section 13.

### Paying on a channel

An output's header has a 64-bit tag $t$, 10 check bits $\mathsf{chk}$ and a 54-bit field $w$. That field holds the value, the leaf's mode and the memo class, encrypted by a balanced four-round Feistel network under the output key $k$. The three take 51, 1 and 2 bits, and each round has its own function, $\mathrm{F}(k;\cdot)$ cut to 27 bits. With random round functions, one value under a fresh key gives an exactly uniform $w$. On $r$ values under one key, the network can be told from a random permutation with advantage at most $r^2/2^{27}$. A key meets several values only where a tag repeats, which links the outputs in any case, and for claim tags Assumption DEL keeps the network itself in its ideal game.

The channel key $K$ is the root of two more key trees. A payment has the name $(e,\text{lane},m)$. At that name the *view tree* gives $k$, and the *detection tree* gives $t$ and $\mathsf{chk}$.

Each of the payer's hosts counts in a lane of its own. Host $d$ uses lane $`(d-d_{\mathrm{open}})\bmod 16`$, where $`d_{\mathrm{open}}`$ is the host that opened the channel. In mode P it uses lane $d$.

**The payer** keeps $`m<2^{16}`$ and never reuses a name. It also stays within the payee's sight: $m$ is at most $g$ above the *last final* counter, the largest among its final notes in this epoch and lane. Until one of its notes on the channel is final, it keeps $`e<D`$.

**The payee** runs the test RecvNote on the final leaves, from the block at which the channel starts. Let $\mathsf{top}$ be the largest counter credited in earlier blocks for this epoch and lane, or $-1$ if there is none. So the payee begins by watching for counters 0 to 3, and after it credits counter 2 it watches up to 6. RecvNote credits a leaf if:

- its $\mathsf{hdr}$ and $x$ recompute under this handle's $\mathsf{pk}$, for one of the chain's assets, which are tried in turn;
- it is a proved leaf with $\mathsf{amt}=0$, or a mint with $v=0$, which is worth $\mathsf{amt}$;
- $m\le\mathsf{top}+g$;
- $16I\le e\le D+128$, and $`e<D`$ unless an earlier block gave a note on this channel.

Whoever can open an output can copy it, header and all, into another transaction. Each copy is a note and is credited, and the wallet flags the repeat. The argument for privacy has to show that nobody else can make a copy (Bad event (g) of Section 13).

### Own outputs

Change must be found even if the host that made it was lying. So for an own output the tag $t$ can be any nonce, and the device derives the rest from it:

```math
\mathsf{chk}=\mathrm{F}(\mathsf{det}_e;t),\qquad k=\mathrm{F}(\mathsf{chg}_e;t),\qquad\mathsf{nks}=\mathrm{F}(\mathsf{own}_e;t).
```

The test RecvOwn recomputes these from a leaf's own tag, and then the note. It accepts any $\mathsf{amt}\le v$, since the fee comes out of the change.

An honest host still makes its tags predictable, so that they can be looked up without a scan. It takes $`t=\mathrm{F}(\mathsf{self}_e;d,m)`$, with $m$ at most 32 above the last final counter. When it cannot, it takes a random $t$, and only in a part that can be found another way. Such a part pins a known note of the account that is not provisional, or goes with one of its own transparent inputs. Every draft that is shown to anyone takes new tags and counters, and skips any $t$ already used in that epoch.

### The part key and the log

The device has no randomness of its own, and remembers nothing of what it signed. Both needs are met from the tag $t_0$ of a part's output 0, through the *part key*

```math
\mathsf{kp}=\mathrm{F}(\mathsf{log}_e;t_0).
```

It gives the salt of the effect commitment,

```math
\theta=\mathrm{F}\big(\mathsf{kp};\ \mathrm{B2}(\text{shape},\text{headers},\text{pins},\text{link},\text{plaintext of the log})\big).
```

It also gives the 88-bit counters of checkpoint strings, the link's salt, dummy outputs and their headers, and the SIV keys for the log and for every memo that is not a payee's. If output $j$ opens a channel, Open takes its randomness from $\mathrm{G}(\mathrm{F}(\mathsf{kp};\mathrm{open},j),\eta,\mathsf{start})$.

Neither $\theta$ nor $E$ takes in the fee's $\mathsf{base}$. So if a host repeats $t_0$, with the other inputs equal, it gets the same fee ladder at two bases. A level released at one base then serves at the other, up to the cap that the device showed (Section G of [the page on stamps](../recursion/subset-closed-stamps.md)).

**The memo field** holds the log, then a memo for each output $j>0$, and last, in a carrier, the blob and token. The device writes all of it, except that in an account with co-signers the host supplies the token (rule D3). An honest host takes the token of one of the signers. The memos of a part all have one length, its *memo class*: 0, 80 or 528 bytes. A payee's memo is sealed under the output key $k$, with associated data $(x,w_0,j)$.

**The log** is the wallet's record of the part, left on chain for its future self. It is sealed with associated data $w_0$, and takes $20+8\sigma+65(\omega-1)$ bytes, or 101 for a $(2,2)$ part. It lists $\mathsf{kc}$, $\mathsf{lo}$, $\mathsf{hi}$, $d$, some flags, and the positions of the leaves spent. Then it has a record for each output after the first: $(k,\mathsf{pk})$ for a payee, $(K,\mathsf{pk})$ for the opening of a channel, $(\mathsf{idx},\mathsf{start},K)$ for a mailbox checkpoint, or a record marked as a checkpoint string or padding.

Hosts know $`\mathsf{log}_e`$, so a malicious one could put a well-sealed false log in a transaction of its own. A wallet therefore *believes* a log, and its part, exactly if the part is final and passes one more test. The wallet recomputes $E$ from $\theta$, its own $\mathsf{pol}$ and the leaves at the logged positions, and hashes it down the fee ladder. The result must be the part's $w_0$. Every approved part passes. And by Theorem 2(a), a part that passes for an honest account was approved.

Belief does not vouch for what the device could not check. Mailbox checkpoints and flags remain the host's data, as do any snapshots of its state. A checkpoint leaf is used only at the slot where a log records it.

### Device numbers

Two hosts of one account must not use the same counter, and they may have no way to talk except through the chain. So each host holds a device number $`d<16`$, which goes into its handles, lanes and tags, and hosts *claim* their numbers on chain.

Number 0 goes only to the host that is present in the session that generates the seed. The members of a shared account get their numbers at enrollment. Both count as claims. Any other host claims a number $`d<12`$ by a flag in a log. So that other hosts can find the claim, the same part has an own output of value 0, after output 0, with a *claim tag* $`t=\mathrm{F}(\mathsf{self}_e;\mathrm{claim},i)`$, where $`i<4`$. At each sync a host looks for these tags in all the epochs since its last sync. To conclude that a number was never claimed, it must look from epoch 0.

Claims are ordered by their place on the chain, after the initial numbers, which all the hosts of an account know. Suppose that the claim lands in block $b$. If the number was never claimed before, the host may use it once $b$ is $\mathsf{fin}$ blocks deep. Otherwise it uses the number only while its tip is in epoch $e(b+\mathsf{fin})+1$ or later, and uses only expiry epochs after that one. A host that sees a later claim on its number stops using it. So the old holder and the new never count in the same epoch.

A host without a number can still work. It takes random tags for its own outputs, and pays only on channels in modes C and M that it opened while it had no number, for which it takes $`d_{\mathrm{open}}\ge 12`$ and counts in lane 0. It cannot pay in mode P, where every host gets the same $K$. It may issue handles in modes C and M, with $d\ge 12$ and $j$ drawn at random from those that it has not used. If the handles of two such hosts clash, the payments are linked, and both are still credited.

**The store.** Whatever must not be copied or rolled back lives in one *store*, which is kept out of backups:

- the device number, the sync flag and its epoch $\rho$ (rule W8), and the host's own and pending claims;
- the counters, and drafts not yet shown;
- the record of which channels the host opened without a number;
- the marks by which rules W2, W3, W6 and W8 remember what was shown and what was queried;
- the prover's seed.

The host's other data form its *file*, which may be copied. A store is void if it finds itself beside a file of another version. Importing, restoring or enrolling again grants no number.

These rules do not cover a rollback that the host fails to detect. That links payments, and can raise a fee up to the cap shown, as described above. It loses nothing else.

### Retrieval

A wallet learns of outputs from the *stream*. For each output this gives $x$, $\mathsf{hdr}$, one bit for $e$, the mode and $\mathsf{amt}$, and for each block its hash. An output takes 48 bytes and two bits, an output 0 takes 51 bytes with its fee's $\mathsf{base}$ and level, and a mint takes 55. That is enough to recompute the leaves, so the wallet checks the stream against the root of the forest. Every wallet also downloads the whole directory, all the covers and the roots of all blocks.

Routed nullifiers make it safe to ask for a bucket in the clear, because the label asked about has appeared in none of the note's entries, and never will. A lookup that finds the wallet's own data, a *hit*, is different: it tells the server which transaction is the wallet's, and a payer would recognize a lookup for its own payment. So a wallet uses a *private fetch* for entries, tags, transaction bodies, memos, blobs, paths and identifiers. This is either a download of everything, or private information retrieval (PIR) from several servers, of which any one being honest is enough. For PIR the data sit in hash tables, whose roots all the servers sign. Items that overflow a cell, or that cannot be told apart within one, go on a list that all wallets download.

In both cases the wallet fetches on a schedule. Fetching data only when they are needed counts as a hit, and so does asking for a chosen range of blocks. The tables fetched, the times and the padded sizes may depend only on the time, the last sync, $\rho$ and a public *tier* for the wallet's handles, and those four things leak.

### Wallet rules

The first eight rules concern lookups in tiles. Call each of a note's labels and identifiers a *point*. The main aim is that no point is both queried and shown in an entry, even one that is never mined, since a server could then link the two. To *hand out* an entry is to let anyone else see it. Rules W1, W2 and W4 to W6 are those of Section 2.8 of [routed nullifiers](../sets/routed-nullifiers.md), in that page's notation, and rule W9 limits W6. The others follow.

**W3 (queries).** At each sync, query the tiles that have entered the tile list since the last one, and cache the answers. Use a fixed number of keys, 32 by default, filled up with decoys. Use one set of keys for all the tiles of a node.

**W7 (eager spending).** By default, spend as soon as the queries that the spend needs are answered, without waiting for the rest.

**W8 (several hosts).** One host cannot see what another has queried or shown. So only one host at a time may query in the clear. It holds the *sync flag*, which is claimed on chain like a device number.

- (a) Before it signs, issues a handle, hands out an entry or queries, a host must know all claims, and which of the notes concerned are spent, up to height $T-\mathsf{fin}$. It reads the claims since its enrollment. Failing that, it reads them from epoch 0, or first claims the sync flag. It never asks the device for $e>e(T)+1$. After a restore, it warns that approvals it has not seen may be mined until epoch $e(T)+2$, or until any later date that the user approved. It also lets a retry pin an input of the first try, so that only one of the two can be mined.
- (b) Only the last host to claim the sync flag queries in the clear. If its claim is in block $b$, let $\rho=e(b+\mathsf{fin})$. It may query the inner nodes that start in epoch $\rho+2$ or later, and the eras whose identifier is first shown then or later, counting bridges. It never queries a point that it knows to have been shown. Everything else goes by private fetch.
- (c) Before any other host hands out entries, it reports $t_0$, $e$ and the notes to the holder of the flag, and waits for an acknowledgment. The holder marks those notes at the nodes that it has not yet queried. Without this step, a transaction that is handed out and then dropped could be linked to a later query. The account's own claims of the sync flag are exempt.
- (d) After a reorganization deeper than $\mathsf{fin}$, $\rho$ becomes the highest epoch that the host has seen.

Rules W9 to W12 make one wallet's transactions look like another's.

**W9 (uniform choices).** At release, the anchor $h$ is the last grid point at or below $T-8$. The tip $T$ is the one with the most work among several independent sources, checked against the clock. A wallet that lacks the data for this anchor waits, or changes server. It proves after the delay of rule W12. It sets $e=e(h)+1$ and $\mathsf{kc}=8$. The fee's $\mathsf{base}$ takes a canonical value, or 0 if another part sponsors the fee, and the first level offered is a function of the chain at $h$.

A retry takes its anchor in the same way. So rule W6, which files a dropped spend again at the same epoch, applies only while the new anchor is still in that epoch. After that the wallet relies on rule W8(b), and uses a private fetch for any point that the dropped entry showed.

**W10 (shapes).** The smallest shape used is $(2,2)$. Notes in asset 0 below the dust limit are ignored. Slots are shuffled, except for output 0 and for slots that continue one another's checkpoints.

**W11 (joint transactions).** Each party sees all the effecting data before it approves. Parties release their entries last, and send salts sealed.

**W12 (connections).** Use separate anonymous connections, and random delays.

**W13 (the prover).** A prover's seed never repeats, and is mixed with fresh entropy, the circuit's key, the statement's digest and the witness. The prover checks its witness and its proof before it releases the proof.

**W14 (hygiene).** The argument for Theorem 3 uses the following clauses, which cost no bytes and no hash calls.

- (a) The fresh entropy of W13 has 256 bits for each attempt, and the mixed seed is erased.
- (b) Decoy keys are uniform 256-bit secrets, used only as PRF keys.
- (c) The seed enters only $\mathrm{H2}$. All transparent keys come from the one value $`X_0=\mathrm{H2}(\text{seed};\ \text{transparent tag},\text{network})`$. Every kind of call to $\mathrm{H2}$ or $\mathrm{G}$ has its own tag, and a secret fills one whole field. No secret is sealed under a key derived from that secret, except in the handle entry under $\eta$.
- (d) A bucket is checked whole, and hits on decoys are ignored. A memo or log is opened only after its output is accepted. When a tag matches, nothing visible happens before the full check.
- (e) Only a tag $t$ drawn at random, or from $`\mathsf{self}_e`$ and not as a claim tag, is tested for repeats and skipped. It is compared only with such draws for the same account and $e$. The $i$ of a box header and the $m$ of a channel advance by counters, never by comparing values. These counters are kept for each $\eta$ and $e$, and for $m$ also for each $K$ and lane.
- (f) $`\mathsf{self}_e`$ is exported only together with $`\mathsf{own}_e`$, $`\mathsf{chg}_e`$, $`\mathsf{det}_e`$ and $`\mathsf{log}_e`$. A part that makes a claim has a random $t_0$.
- (g) A handle takes its interval and epoch of issue from the host's tip, takes the host's $d$, and takes each $j$ once. Once a draft is built, only its mutable fields change.
- (h) A host that does not validate takes its tips only from a validator that it trusts.

**W15 (receiving).** A recipient recomputes $\mathsf{rcm}$ from $(k,\mathsf{hdr},\mathsf{pk},a,v)$, as RecvNote and RecvOwn do.

**W16 (changing seeds).** Moves between one's own accounts use mode P. Discarding a seed cannot be undone, so it must not rest on the word of the host that moved the funds. The user keeps the old seed and its backup until an independent host has shown two things.

- (i) Working from the written backups of the new seed and account, it shows the full amount as final under RecvNote or RecvOwn.
- (ii) By a full recovery, it shows that nothing is left under the old seed, in any key branch or in any hot, transparent or shared account. This is done after epoch $\mathsf{RU}+128$, for the largest $\mathsf{RU}$ ever approved on any member's device. Here each hot account on the backup counts as having $\mathsf{RU}=16(I+2)$, where $I$ is its interval. To make that date safe, hosts issue no handle with $D>\mathsf{RU}$, for a hot account or any other.

A seed that has shown a transparent address is kept as long as that address may be paid. If the seed has shown $\mathrm{H2}(Z,\mathsf{bit})$ in enrolling an account that has account words, step (ii) runs only after all the members have struck those words from their backups and reported their largest $\mathsf{RU}$. Struck words are never again approved with $\mathsf{RU}>0$, or used to show a handle.

### Recovery

Recovery starts from the seed, the backup and an archive. The device exports the viewing keys, and the host does the rest in three steps.

1. **Find the accounts.** Look for matching logs, box headers and tags, and generate signing keys only for the accounts that match. If a host may have been malicious, generate them for all 64 indices of every key branch, and for the hot seeds.
2. **Find the own outputs,** by scanning or by following (below).
3. **Find the rest.** Read the logs. Look up every handle index. Match the logs' payee records against the wallet's own addresses, and fetch the covers.

*Scanning* tests every output in the stream, at one hash per output and account. At scale S a year of the stream takes [about 310 GB](../../code/systems/registry-specification/sizes.out), against 1.1 TB for the transaction bodies.

*Following* starts from the predictable tags. For each note that it knows, the host looks up the note's identifiers, fetches the transaction that spent it, and tries all its accounts on the outputs. It does the same for the spends of the seed's transparent outputs, and repeats all this for each note that it or step 3 finds. This finds all the change from known funds, whatever the old host did. It can miss the *sweep* of a note that no log records, that is, its spend to an own output. It can also miss funds that someone else's inputs put into an own output. Those need the scan.

### What a stolen host or a viewer sees

A host holds its unspent notes, the suffix nodes and $\mathsf{nk}$ of each channel, and suffix nodes of the seven key trees. In the five trees of epochs, these start at epoch $e(T-\mathsf{fin})$. In the two trees of intervals they reach back at least to the previous interval, whose handles can still open channels. A new host has to find every incoming channel that can still be paid, so it needs these two trees from as far as ten intervals back, about 19 months. Our prototype's device exports that much.

A thief learns all this, and with it the account's whole future. The nodes also expose any channel whose $`\mathsf{ik}_I`$ or log record they cover, with all of that channel's past payments. (In mode M, $`\mathsf{ik}_I`$ does so only together with the handshake blob.) With ten intervals, that includes every incoming channel in mode C or P that can still be paid. The thief has the $\mathsf{nk}$ of these channels, and so also sees which transactions spent their notes.

The trees are there to keep the rest of the account's history hidden, and this *forward secrecy* has four more limits. It needs the host to erase older nodes, drafts and spent notes from every copy of its file. A software wallet that also holds the device key has none. A former delegate keeps $\mathsf{vs}$. And a payer's seed opens the handle that it paid.

The same trees let an owner disclose selectively: the whole account, its incoming payments, a range of epochs or one channel. A single part is disclosed by $\mathsf{kp}$, and a single note by $(k,\mathsf{pk},\text{position})$, which is tried only on the handle named with it. A view that includes logs also shows the positions of the inputs, and a channel key opens the channel's whole life. A viewer, like a wallet, must fetch privately.

## 11. Upgrades (a sketch)

A note is defined by the cautious hashes of Rule K and the keys in its policy. The machinery around it can be replaced while the note stays where it is.

- **The proof system,** with its field, its hash and its simulation trapdoor, changes by a new registry. If transaction bodies are unchanged, so is the branch id, and a pending transaction only has to be proved again. Proof tags have room for 16 registries (Section 7).
- **Trees, tiles and covers** are hashed again from the archive, for example to go from the depths of scale S to those of L. The form of the context and a part's class follow the height of its anchor, and both circuits stay registered for an epoch. The class is signed, so a transaction that is pending across the change must be signed again.
- **The schedule, identifiers and labels** change at the boundary of an era, with new PRF tags. Because of the bridge, the new circuits go live at the first bridged epoch of the era before. An era is never cut short, so with the default eras this needs up to one era of notice.

The signature scheme is different, because a note's policy fixes it. A new scheme is a new $\mathsf{alg}$ in rule A (Section 6), and a new parameter set takes a new key branch (Section 3). Either means a new policy, so funds move to it only by being spent.

## 12. Security levels and wider profiles

This section evaluates the bounds of Section 13, whose assumptions it refers to by name. Every hash is taken to be as strong as a random oracle. Figures that pass through proofs also assume correct circuits (FC), and that the heuristic steps $`\mathrm{IH}_l`$ lose nothing. Each figure is the number of queries at which our bound reaches 1/2, unless we say 1.

### Profile P1

The design as specified has the 256-bit seeds and digests of [profile P1](../../conventions.md#security-bounds), with round error $2^{-132}$. For classical attackers, the 14 levels above the wallet proofs cost little more than one bit. The figure for creating value is $2^{125.6}$ through all 15 levels, against $2^{126.9}$ for a validator that has seen every wallet proof in history. For theft it is $2^{124.9}$ through all levels, for devices that meet AT, with $2^{30}$ keys, corruptions fixed in advance, no faults and the PRF term left out. These come from Sections 2 and 5 of [the tower theorem](../recursion/tower-theorem.md).

For quantum attackers the round error is what limits the bound, well before collisions do. With the constants of the tower theorem, the round error gives $2^{63.8}$ at one level and $2^{61.9}$ summed over 15, against $2^{83.2}$ and $2^{82.5}$ for collisions.

The two summed figures assume $`\mathrm{IH}_l`$ for attackers that may run recording oracles, the quantum counterpart of a table of queries, at unit cost per query. They also include the time to extract every part. With $2^{25}$ parts, that leaves $2^{61.5}$ of the $2^{61.9}$ for the attacker, and with $2^{27}$ the bound starts above 1/2. The attacker's share also pays for the honest miners and provers, whom it runs in these games (Section 8 of the tower theorem). For creating value we count every part in the chain's history, and $2^{25}$ parts are only [about four days](../../code/systems/registry-specification/sizes.out) of traffic at scale S, and $2^{27}$ about 16. Longer chains need separate budgets for quantum and classical work, which [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) develops. With two budgets, sharper constants and its own hypotheses, Section F of [the ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md) gets $2^{63.0}$ for $2^{40}$ parts.

The signature's 128-bit nodes give a similar figure for theft, $2^{62.4}$, given witnesses and without faults. That is from Section 6 of [the device bound](../signing/device-authority-quantum.md), and needs the additions in its Section 7.

### Profile P2 (a sketch)

What would it take to reach about $2^{128}$ quantum queries? Our set for profile P2 doubles the exponent of the round error and widens the digests by half. Digests in proofs take one byte more, to pay for the constants in the bound for each level.

| | P1 as specified | P2 as specified |
| --- | --- | --- |
| Hash in the circuit | BLAKE3 | BLAKE2b-384, at 616 words per call against 196 |
| Field $\mathbb{F}$ | $\mathrm{GF}(2^{192})$ | $\mathrm{GF}(2^{320})$ |
| Round error | $2^{-132}$ | $2^{-264}$ |
| Digests in proofs, at every level | 256 bits | 392 bits |
| Other digests, including $\mathsf{txid}$, $\mathsf{sighash}$ and the header hash; seeds, channel keys and tile keys | 256 bits | 384 bits |
| Signature parameters | for 128 bits | for 256 bits |
| Calls per input slot | 232 / 273 | as many, or the words of [729 / 858](../../code/systems/registry-specification/sizes.out) BLAKE3 calls |
| A $(2,2)$ part, without headers and memo | 209 bytes | 289 bytes |
| Wallet proof; block proof | 89 kB; 67 kB | at least 358 kB; 224 kB |

With these widths, the bound on creating value through all 15 levels reaches 1/2 at $2^{127.3}$ quantum queries, and 1 at $2^{127.6}$. The figures are from Section F of [the ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md), under the same hypotheses as the $2^{63.0}$ above.

Beyond the width of channel keys, the table leaves delivery out. With 48-byte keys and addresses a log's record takes 97 bytes, so the 342 bytes of a part with its headers and log become [454](../../code/systems/registry-specification/sizes.out), if headers and seals keep their widths. The terms of Theorem 3 for 64-bit tags and checks then stay as they are. ML-KEM derives its keys from 256-bit seeds, and for $2^{30}$ known handles in mode C or M that caps a bound on delivery near $2^{113}$ quantum guesses (Section F of [the page on sealed handles](../delivery/sealed-address-handles.md)).

The design fixes no signature set for P2. Section 6 of [the device bound](../signing/device-authority-quantum.md) computes candidates, and finds that they need every derived key to have 48 bytes as well.

The theorems on the proof system cover the wider format (Section 3.5 of [its page](../zero-knowledge/hiding-binary-iop.md)). Section 8 of [the one-layer bound](../quantum-proofs/one-layer-fold-quantum.md) has shapes that reach the round error, and [counts](../../code/quantum-proofs/one-layer-fold-quantum/shapes.py) the sizes in the last row from them. That each merge circuit has room for the verifiers of its children is an estimate. For time, Section 6.1 of the proof system's page [compares](../../code/zero-knowledge/hiding-binary-iop/hashes.out) a prototype with 384-bit digests and round error $2^{-256}$ to one with 256-bit digests and $2^{-128}$. Proving takes 4.9 times as long, and merging in pairs 9.9 times the work.

### A bound on depth

Quantum search parallelizes poorly, so a limit on the attacker's sequential depth allows narrower parameters. Take a depth of $2^{62}$ queries, which is over a century at one query per nanosecond. For one level, round error $2^{-192.3}$ and 336-bit digests (PD as specified) then take the bound to 1 at $2^{128.0}$ queries. That figure uses a margin in the proximity test, called *slack*, which Theorem 4 of the one-layer bound supplies. Without slack it takes [352 bits](../../code/quantum-proofs/quantum-layer-ledger-bounds/bits.out). For the whole tower, with no slack, $2^{-197}$ and 360 bits (wide PD) take the bound on creating value to 1/2 at [$2^{128.7}$](../../code/quantum-proofs/quantum-layer-ledger-bounds/table.out). That figure has the same hypotheses as the $2^{63.0}$ above, and gives the attacker no classical steps outside its depth. With as many such steps as queries, the point at which the bound reaches 1 falls from $2^{129.6}$ to [$2^{118.0}$](../../code/quantum-proofs/quantum-layer-ledger-bounds/bits.out). Counted from their shapes, the proofs of this set have 59% to 68% of the size of P2's, with a block proof of 152 kB. Sections 8 and 9 of [the one-layer bound](../quantum-proofs/one-layer-fold-quantum.md) have the shapes and the conditions on them.

## 13. Security

The argument has two halves. First imagine a ledger with no proofs, on which every part comes with its witness. There the reasoning is elementary. An attacker who creates value has found a hash collision (Theorem 1), and one who steals has found a collision or forged a signature (Theorem 2). Theorem 0 then connects that ledger to the real one. It peels the tower from the top, one level at a time, until only witnesses are left.

### Assumptions

The assumptions are about our fixed hash functions, and every reduction is an explicit program, except in the random-oracle heuristic $`\mathrm{IH}_l`$, which we state with the games below. In a bound, the name of an assumption stands for the advantage against it. "Outside CR1" means that a claim holds unless the run yields a break of CR1.

**Hashes.**

- **CR1.** Nobody finds a collision of BLAKE3's compression in which each chaining input is a constant, or is derived from one by earlier compressions. This is what the cautious mode needs (Lemma K). It is weaker than free-start collision resistance, but the collision resistance of plain BLAKE3 does not imply it.
- **CR2.** The compression is free-start collision resistant: nobody finds two calls, in either mode, with the same output, even with a free choice of key slots and tweaks.
- **CR3.** $\mathrm{B2}$, the hash of block headers and cSHAKE256 are collision resistant, the last as one function of its customization string and input, which covers $\mathrm{H2}$ and $\mathrm{G}$.
- **PP.** Nobody finds two different note keys or dummy keys with the same tile key at some node, or a tile key equal to 0 or $2^{256}-1$. This needs stating because at an inner node a tile key is spliced together, from a label and 224 bits of an identifier. The attacker chooses all the inputs to these keys, even the block hash $\mathsf{bh}$ in a leaf.
- **PRF.** The following are multi-user PRFs against non-uniform attackers: $H$ and the chain E, when keyed through $\mathsf{nk}$, $\mathsf{rcm}$, $\theta$ or a link's salt; $`\mathrm{PRF}_{\mathsf{mk}}`$ and $`\mathrm{PRF}_{\mathsf{th}}`$; $\mathrm{H2}$ and the key trees; the signer's PRF; and the cascade that expands the prover's seed. Also, $`H_{\mathrm{lad}}`$ is one-way.

**Proofs.**

- **FC.** The circuits are correct: their constraints express the stated relations.
- **TD.** Nobody finds an $s$ with $`H_{\mathrm{td}}(s)=0^{256}`$. Privacy also needs **TD'**, that such an $s$ exists.
- **FOLD.** Nobody finds a run of the fold, with all its inputs opened, that turns a false claim into a true accumulator.

**Signatures and devices.**

- **SIG.** Nobody wins the three games in Section F of [the signature's page](../signing/ladder-hypertree-signatures.md) (second preimage, sibling and cover), and the signer's PRF is secure. We assume that the hypertree is then unforgeable, under static corruptions, for up to $2^{64}$ signatures per key, and with at most one fault per session. The fault is transient, and strikes inside key generation or signing. It adds strings that were fixed before the session to the inputs or outputs of hash calls in one of the two passes, or to the signer's copy of what it signs, or it sets the outcomes of the comparisons that guard the output. It spares the code, the seed, the copying of output and the rest of the session. A fault is excluded if a secret that the honest output does not show decides whether it changes the output. One that forces a bit of a secret to a fixed value, for example, reads out the key, one bit per session (Section H there).
- **AT (atomic calls).** Each device session acts as one call on the items that it reads, possibly cut short, and each press approves the page logged with it. Secrets are used only in key calls. The exact form is the lemma on atomic calls in Section 8, which derives AT from rule D0. What remains assumed is that the firmware and hardware carry out rules D0 to D6, that timing gives no secret away, and that a push which begins after the dwell is meant for the page then shown.
- **X1 and X2.** Each transparent output is spent at most once (X1), and transparent inputs cannot be forged (X2). A lemma below derives both from rules XL1 to XL5 and Assumption XS, which is stated there.

The signature's page derives unforgeability from the three games and the PRF in two cases (its Sections F and H). The first has no faults. In the second, a fault may flip bits in one hash output that is not a subkey, and each signing pass is padded to a fixed number of hashes. In that case the tags that compare the two passes come from a random function that neither the attacker nor a faulty pass can read. Under rule D5 a pass derives its own tags. So with those tags, and for the other faults that SIG allows, unforgeability under faults is part of the assumption.

**Delivery and deployment.** These serve Theorem 3. The exact forms of DEL, RET, LNK and PRF follow that theorem, with four more assumptions: SYM, VAL, PAY and encoder completeness.

- **DEL (delivery).** The headers, $\mathsf{rcm}$ values, memos and logs of Section 10 look uniform to an outsider, and an outsider cannot forge them. An *outsider* holds none of the following, nor any key from which one follows: their channel keys, part keys and output keys; the keys for their tags and check bits ($`\mathsf{det}_e`$, $`\mathsf{self}_e`$ and a channel's detection tree); the payee's KEM secret keys; and in mode P the handle. Uniformity has three exceptions. A holder of the handle can compute a carrier's box header. Box tags and claim tags can repeat, since a handle or an account has only four in each epoch, and a repeated claim tag can repeat the whole output. And the KEM ciphertext in a blob need not look uniform, so long as it hides which handle it is for.
- **RET.** Private fetches are private.
- **LNK.** Messages between an account's hosts are sealed.
- **CP.** The chains that hosts see have a common prefix at depth $\mathsf{fin}$.
- **ST.** Anchors are fewer than 1,528 blocks stale. A host has one store, updated atomically. A seed has one generating host. For each account, class and epoch, at most one store without a number issues handles.

We assume DEL for $\mathrm{G}$ a random oracle, under PRF, and for a KEM that is IND-CCA secure and anonymous. No hash that a circuit evaluates is idealized. [Maram and Xagawa](https://eprint.iacr.org/2022/1696) establish anonymity for round-3 Kyber, in the framework of [Xagawa](https://eprint.iacr.org/2021/1323). That scheme hashes the ciphertext into the shared key, and ML-KEM does not. Lemma X in Appendix D of [the standard-parts design](standard-parts-design.md) carries Xagawa's theorems to ML-KEM-1024, and its proof serves the two smaller sets too.

The KEM's games have one challenge ciphertext, so a hybrid argument pays their advantages at least once for each channel in mode C or M whose key the attacker does not hold. The advantage DEL includes [the KEM's failure probability](../../conventions.md#lattices) once for each such channel, which for $2^{30}$ channels [comes to](../../code/systems/registry-specification/terms.out) $2^{-108.8}$ with ML-KEM-512. [The page on sealed handles](../delivery/sealed-address-handles.md) proves a statement of this kind for a smaller scheme, with every hash ideal.

The proofs below keep making one move: two hashes are equal, so their inputs are equal. The next lemma says that for the values of Rule K, and for the three chains of Section 2, this move needs only CR1.

**Lemma K (derived chaining inputs).** Let each evaluation of PRF come with the evaluation of $H$ or PRF that gives its key, as Rule K provides. Then two different evaluations of $H$, PRF or a chain that have the same output give a break of CR1.

*Proof.* Compare the last compression of each, with its chaining input, block, length, counter and flags. If they differ, they are the collision, and each chaining input is a constant or is derived from one along the evaluations given. So suppose that they are equal. If they are also first blocks, there are two cases. With length 16, both evaluations are of PRF, with the same key and input. Otherwise both are of $H$, with the same $`K_{\mathrm{dom}}`$ and input. Either way the evaluations are the same, which we excluded. If they are not first blocks, their equal chaining inputs are the outputs of the previous compressions, and we repeat the argument with those. The same induction works for chains, where the tweak gives the domain and the position, and block 0 fixes the length. ∎

### From proofs to witnesses

On a real chain nobody sees the witnesses, so we need ways to describe a failure without them. For example, in place of "the notes are worth more than the pool", we ask the attacker to open some unspent notes and show that they are. Section 2 of [the tower theorem](../recursion/tower-theorem.md) defines seven such *events* in full. Theorem 3 adds two more, Vh and Vg.

| Event | What the attacker shows |
| --- | --- |
| V1 | Unspent notes are worth more than $\mathsf{pool}$, or have value in another asset. |
| V2 | One note has identifiers in two entries. |
| V3(a) | An unapproved part shows the identifier of an honest account's note, or a $w_0$ or dummy identifier that its device computed. |
| V3(b) | A part pays at a fee level above the one approved as its cap. |
| V3(c) | A transaction with parts is accepted twice. |
| V3(d) | An honest account loses more than its devices showed. |
| V4 | An honest account's note, which it has not spent, has its key in a tile. |
| V5 | An approved part has entries other than those of the keys that the device opened, or pins a leaf that is absent at its anchor. |
| V6 | An unapproved part has a $w_0$ that opens to an $E$ with an honest policy. |
| V7 | More value leaves a set of honest accounts than their screens showed going elsewhere. |

Each event has a game $G_l$ for each level $l$. The challenger, or *core*, is called $`C_{\mathrm{int}}`$, and runs only the honest devices. It takes a request item by item and answers as $\mathrm{At}$ does on the items so far, which by the lemma on atomic calls is what a device does. The attacker plays everyone else, miners included. It outputs a chain that meets every rule but C3 and C7, with the commitments to the evidence and durable sections treated as opaque strings. It adds the openings that exhibit the event, and evidence for each part that the event *requires*:

- In $G_l$ the evidence is a valid stamp of level at most $l$, with a path from its root to the part's digest $d$.
- In $`G_{-1}`$ it is a witness for the rules of Section 6. The trapdoor branch does not count.

Events V1, V2, V3(c) and V4, and the second clause of V5, require every part of the chain, since one false part anywhere could cause them. The others require at most the parts concerned, as the tower theorem specifies. For $l\ge 0$, a break of CR1, TD or FOLD also wins $G_l$, so that a break found at a higher level carries down to $G_0$.

We cannot simply model the proof system's hash as a random oracle, because each merge circuit evaluates its children's hashes, and [a circuit cannot contain an oracle](../../07-recursion.md). Proof tags let us idealize one level at a time, since no circuit evaluates the tags of its own level.

**Assumption $`\mathrm{IH}_l`$.** For any attack on $G_l$, there is an attack of the same running time on the version of $G_l$ in which a random oracle answers the calls under level-$`l`$ proof tags. Its advantage is smaller by at most $\delta_l$.

How many levels we must peel depends on the validator. Its *type* is $L=14$ if it skips covered evidence, $L=10$ if it checks all evidence, and $L=0$ if it has seen every wallet proof.

**Theorem 0 (transfer).** Suppose that validators build all tiles themselves, and that any honest devices meet AT. Fix an event that the attacker can test and that requires at most $n$ parts. Assume FC, and $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$ for that event and for times up to $`T^{*}=T+(L+1)\,n\,t_X`$. A classical attacker of time $T$ brings the event about, on a chain that a validator of type $L$ accepts, with probability

```math
\mathrm{Adv}\le\mathrm{Adv}(G_{-1})+\mathrm{CR1}+\mathrm{TD}+\mathrm{FOLD}+(L+1)\Big(Q\varepsilon+\frac{Q^2}{2^{257}}\Big)+\sum_{l=0}^{L}\delta_l.
```

The first four terms on the right are for one attacker of time $`T^{*}`$, and FC is taken in the five clauses of Section 1 of the tower theorem. The round error is $\varepsilon=2^{-132}$, and $t_X$ is the time to extract one part at one level. The budget is $`Q=\beta T^{*}+n\,k_V`$, where $\beta$ is the number of queries per unit of time and $`k_V<2^{12}`$ counts the hash calls of one verification. Section 2 of [the tower theorem](../recursion/tower-theorem.md) has this cost model, and [counts](../../code/recursion/tower-theorem/costs.py) less than $2^{31}$ compressions for $t_X$. For $L=0$ there is no fold, and FOLD is left out of both the games and the bound.

The proof is in the tower theorem. It relies on the five rules of Section 10 there, which Sections 2, 6 and 7 above meet. The fifth matters only for upgrades (Section 11), and for $L=14$ the proof needs the separate fields of rule C0 and the uncut leaves of rule C7. With the top level's tags an oracle, we read the witnesses of that level's proofs from the attacker's queries. Those witnesses hold the children's proofs, so we have an attack on the game one level down. Nothing is rewound or simulated. Each such step, and the bound on FOLD, is a theorem in the random-oracle model, for classical and for quantum queries. The round error is from Theorem 1 of [the proof system's page](../zero-knowledge/hiding-binary-iop.md), which rests on a Reed–Solomon agreement bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056).

Take every $\delta_l=0$, and the generic value $Q^2/2^{257}$ for each of FOLD and CR1 to CR3. Then the bound on creating value reaches 1/2 at $Q=2^{125.6}$, $2^{125.8}$ and $2^{126.9}$ for $L=14$, 10 and 0. Section 12 has the figures for quantum attackers.

$`\mathrm{IH}_l`$ is a heuristic, not a reduction. It must be read as a statement about programs that someone can write down, since for an unkeyed hash there is always a program that just prints a collision. And if $`G_{l-1}`$ is hard and CR1, TD and FOLD hold, then $`\mathrm{IH}_l`$ amounts to saying that $G_l$ is hard.

The argument adds two things to that assumption. An attack that treats the top level's hashes as a black box yields an attack one level down, though the new attack need not treat the next level that way (Section 6 of the tower theorem). And the errors of the levels only add, with no factor for the number of stamps.

### Supply integrity

**Theorem 1 (supply integrity).** Suppose that validators build all tiles themselves, that the listing facts (T1) and (T2) hold, and that no other asset is issued. Then in $`G_{-1}`$ with a witness for every part, outside CR1 to CR3, no leaf is spent twice, and after each block:

- $\mathsf{pool}$ is the sum of the effective values of the unspent leaves in asset 0, counting each mint at $\mu$ whether or not it can be spent, and each checkpoint string at 0;
- each of those values is at least 0, and no other asset has any value;
- every change in $\mathsf{pool}$ is matched by transparent inputs and outputs, by fees, or by a coinbase within its bound.

*Proof.* The argument is that of Theorem 1 of [routed nullifiers](../sets/routed-nullifiers.md), and Lemma 13 of [the ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md) writes it out for these rules. Outside a collision, every spend traces back, through any checkpoints, to a leaf in the forest. Leaves at different positions are different, and a leaf fixes its note key $\mathsf{mk}$. Three steps remain.

*The pointer passes no spend.* Each epoch from a note's birth up to its pointer, exclusive, lies in a tile that the slot or an earlier checkpoint used. By (T1), the epoch was closed when that tile was listed, so the tile holds a key for every entry ever filed at it. The key for a spend of this note would be $\mathrm{Key}(\mathsf{mk},v)$. The slot showed that key to be absent.

*Two spends would conflict.* Take two spends of one leaf. Neither is filed before the note's birth, so by the last step each is filed at or after the other's $f(h)$. The frontier never falls, by (T2), so the earlier entry is still in the window when the later one arrives. If the two are in one era, they share its identifier. If not, then by the definition of $f$, one lies in the bridged epochs just before the other's era, and its bridge is the other's identifier. Either way both entries offer the same value $(j,p_j)$, and rule C4 rejects the later one.

*Values balance.* A note's value is fixed when it is created. For the change it is nonnegative. The fee ladder is binding, by the argument of Lemma 5 of [the page on stamps](../recursion/subset-closed-stamps.md), so the level paid has $j\le\mathsf{kc}$ and $\mathsf{f}(j)\le\mathsf{f}(\mathsf{kc})\le v$. Adjacent parts open their link to the same $`(a^{*},u_0,u_1)`$. So when we sum rule B along a run of linked parts, the carries cancel, and no part's sum exceeds $2^{64}$. Both coordinates balance, and if $`a^{*}=0`$ both are in asset 0. Rules C1 and C5 give the claims about $\mathsf{pool}$. ∎

Lemma L of [the tower theorem](../recursion/tower-theorem.md) shows that rule C6 meets (T1) and (T2), under the conditions stated there. Lean checks two pieces of the argument above, each for the rules of its own page. [`ExclusionSafety.scheduled_no_double_spend`](../../lean/sets/routed-nullifiers) rules out double spends for routed nullifiers on our schedule, with eras of one length and bridges no longer than an era, ideal proofs, inclusion and tiles, and a frontier that never falls. [`PoolBalance.invariant`](../../lean/recursion/subset-closed-stamps) gives the equation for the pool, with inclusion, single spending and balance among its hypotheses. The two are not composed, and Theorem 1 itself is not in Lean.

### Spend authority

An enrolled account is *honest* in an epoch if each of its policy leaves that is then live holds an uncorrupted key, and no live delegate is corrupt. A key that is ever corrupted counts as corrupt in all epochs. For a part in block $t$ the epoch is $e(t)$, and sums run over the transactions at which the accounts concerned are honest. In this section an *approval* is one range of one approved call to an uncorrupted device, or one such call with $m=0$. It is *executed* if its $\mathsf{sighash}$ is that of a transaction on the chain other than a coinbase. An account *loses* the value of its notes that are spent, less the effective value of its own outputs in executed approvals.

SIG and XS take the corrupted keys to be fixed in advance. If the attacker chooses them as it goes, a reduction guesses the key that will be forged, makes the keys of other seeds itself, and stops if its guess is corrupted. That multiplies the terms for SIG, XS and PRF by the number of keys. By this route, with $2^{30}$ keys and the same rate per query, the figure for theft in Section 12 [falls](../../code/systems/registry-specification/terms.out) from $2^{124.9}$ to $2^{95.8}$, a count that includes the calls made for the other keys. Theorem 6 of [the signature's page](../signing/ladder-hypertree-signatures.md) allows adaptive corruption with no such loss, but takes the signature's hashes as random oracles.

**Theorem 2 (spend authority, non-malleability and spendability).** Suppose that devices meet AT, that validators build all tiles themselves, and that (T1) and (T2) hold. For (c) to (d′), assume X1. Then in $`G_{-1}`$ with a witness for every part, outside CR1 to CR3, SIG and PRF:

- (a) Suppose that an accepted part spends a note of an honest account, or has that account's $\mathsf{pol}$ in its $E$, or shows the $w_0$ or a dummy key of such a part. Then every uncorrupted key of the policy leaf used, or its certified delegate, gave an approval of this $\mathsf{sighash}$ that opened the part with the same $`\mathsf{eff}_i`$ and the same preimage of $E$.
- (b) The fee of that part is at most the cap shown.
- (c) No $\mathsf{txid}$ is accepted twice, and no approval is executed twice.
- (d) An honest account loses at most the sum of the positive losses shown in executed approvals. The sum has one term for each distinct $\mathsf{msg}$, over all its devices and delegates. And the amounts shown as leaving account for the loss. Take any set of honest accounts, and one approval for each executed $(\mathsf{sighash},\mathsf{lo})$, where for $m=0$ the payer index stands for $\mathsf{lo}$. In each asset, the accounts together lose at most the sum over those approvals of what each showed as leaving: payees, fee caps, transparent outputs, "unknown or fee", outflow on a link to a part that it did not name, and minus the loss of each other account, where that loss is negative.
- (d′) Assume also X2, and fix an uncorrupted seed. Its transparent inputs, less its own transparent outputs, come to at most the sum of the positive transparent losses that its devices showed in executed approvals, with one term for each $\mathsf{sighash}$ and payer index. And the second claim of (d) holds with the seed's inputs, less its own outputs, added to the accounts' loss, and with the seed's own outputs left out of the transparent outputs shown.
- (e) Assume also (T3) and (T4). Call a note *free* if rule D1 opens it, with $\mathsf{sp}=0$, and no accepted part pins it. Outside PP, a free note can be spent, given the tiles, a live policy leaf and its signers, and for the fees free notes that one slot takes to the frontier. Own outputs can be found from the account's contents $Z$ and the stream, and an approved payment can be delivered again from the payer's log, both within the limits of the lemma on re-delivery below.

*Proof.* (a) In each case the part has the account's $\mathsf{pol}$ in its $E$. A spent leaf $\lambda$ fixes $\mathsf{cm}$, then $\mathsf{pk}$, then $\mathsf{pol}$. A dummy key fixes $\mathsf{th}$, and so $w_0$. And $w_0$ fixes $E$, because the fee ladder is binding, by the argument of Lemma 5 of [the page on stamps](../recursion/subset-closed-stamps.md).

Rule A opens a policy leaf under $\mathsf{pol}$. It is one of those that the devices computed, and it is not a filler, since fillers have their own domain. It is live in the part's block $t$, because

```math
\mathsf{from}\le e(h)\le e(t)\le e_{\mathrm{exp}}<\mathsf{until}.
```

So it holds an uncorrupted key. If that key is direct, then by SIG and AT its device signed $\mathsf{msg}$ after an approval. If it is a chain key, its device signed a certificate that names $\mathsf{pol}$ and an approved delegate $\mathsf{sub}$. That delegate is live, hence uncorrupted, and it signed $\mathsf{msg}$. Now $\mathsf{msg}$ fixes $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$, and $\mathsf{lo}\le i\le\mathsf{hi}$, so the device opened part $i$ under rule D1. The $\mathsf{sighash}$ fixes $`\mathsf{eff}_i`$ and $w_0$, and $w_0$ fixes the preimage of $E$.

(b) The fee's $\mathsf{base}$ is in $`\mathsf{eff}_i`$. The ladder is binding, so the level paid has $j\le\mathsf{kc}$. Fees rise with the level, so $\mathsf{f}(j)\le\mathsf{f}(\mathsf{kc})$.

(c) Two transactions with the same $\mathsf{txid}$, or the same $\mathsf{sighash}$, have the same $m$, $`\mathsf{eff}_i`$, prevouts and outputs (XL2). If they have a prevout, they contradict X1. If they have parts and no prevout, the minimum fee forces a slot that spends, by the sum in the lemma on transparent inputs below. Since $w_0$ fixes the pins, both spend that leaf, against the first claim of Theorem 1, which does not depend on assets. What is left is a coinbase, whose $\mathsf{txid}$ binds its height and which is alone in its block (XL4).

(d) Each part's $E$ fixes its range, so two approvals of one transaction cover equal or disjoint sets of parts. By (a), every note that the account loses is pinned in an approved range, where the device counted it for that account at its true value. By (b), the own outputs are worth at least what was shown, less the caps. So in each executed range the account loses at most the loss shown, taken with its sign. By (c), each range takes effect once.

For the destinations, fix an asset and an executed $\mathsf{sighash}$. Let $\mathrm{in}(i)$ and $\mathrm{out}(i)$ be the net carries of part $i$ in that asset. Adding rule B over the coordinates that hold the asset gives $\mathrm{in}(i)=\text{outputs}-\text{inputs}+\mathrm{out}(i)+\mathsf{pub}$, both for the witness and for the device. The right side is bound by $`\mathsf{eff}_i`$ and $E$, so the device's $\mathrm{in}(i)$ is the true one, whatever opening it was given. By C1b, $\mathrm{in}(i+1)=\mathrm{out}(i)$. By D3, an output with value is an own output or a payee's. So the losses shown for all the accounts of a range sum to

```math
\text{payees}+\text{caps}+\textstyle\sum\mathsf{pub}+\mathrm{out}(\mathsf{hi})-\mathrm{in}(\mathsf{lo}),
```

where caps and $\mathsf{pub}$ count only in asset 0. Write $u$ for the line "unknown or fee", and $y$ and $z$ for the totals of the transparent inputs and outputs under $\mathcal{Q}$. Then $\sum\mathsf{pub}\le u+z-y\le u+z$. Now sum over the chosen approvals. A link with both ends in approved ranges cancels. A part that a screen names lies in a range of the same call, which is executed too. So a link with just one end approved has no named neighbor, and its outflow was shown. Move the losses shown for other accounts to the right side.

(d′) By X2 and AT, each input of the seed was signed in an approved call on this $\mathsf{sighash}$, which binds all amounts, scripts and payer indices. By D2 its payer index is in a set $\mathcal{Q}$ of that call, all the inputs under the index are the seed's, and their total less the own outputs under it was shown. Own outputs under other indices only lower the seed's loss. With (c), this gives the first claim. For the second, the sets $\mathcal{Q}$ of different ranges are disjoint, since $`\mathsf{lo}<m`$, and so are those of calls with $m=0$ for different payer indices. Under one $\mathcal{Q}$, let $y'\le y$ be the seed's inputs and $z'$ its own outputs. Then $\sum\mathsf{pub}+y'-z'\le u+(z-z')$, which replaces the bound on $\sum\mathsf{pub}$ in the sum above.

(e) An entry that offers a value in common with the note's entry was made with the same $\mathsf{mk}$, so it is a spend that pins $\lambda$. There is none, so the note conflicts with nothing. By the era and slot clauses of (T1), a key in a listed tile for node $v$ is $\mathrm{Key}(k',v)$ for the key $k'$ of some entry. If it equals the note's, then another key gave the same tile key, against PP. Nor is the note's key an end value, 0 or $2^{256}-1$, again by PP. So every listed tile has a gap around the note's key. By (T3) a tile for each single epoch before $U(h)$ is listed. And $f(h)\le U(h)$. For $f_0(h)$ this is (T2). A bridge begins before its era ends, so that of the previous era begins by epoch $e(h)-1$, which is at most $U(h)$ since $`G_a+\mathsf{fin}+\mathsf{lag}\le E_b`$. So the pointer can be taken to the frontier, through checkpoints if one slot is not enough, and by (T4) a past era takes one tile. Let each transaction have one part, which pins a free note. An entry that conflicts with one of its dummy entries has the same dummy key, and hence the same $w_0$ and the same pins, so no accepted part has such an entry. The part's own entries have different keys, and by Lemma K they do not conflict. The last two claims follow from rule D3, as the lemma on re-delivery shows. ∎

Part (d) bounds amounts. The address to which a payee's output goes is in the lemma on re-delivery below for a handle, and in Theorem 2 of [the device bound](../signing/device-authority-quantum.md) for a contact.

How hard is it to stop someone from spending? A collision of tile keys at an inner node only blocks a note until the era's tile is listed. Blocking it for good, or *burning* it, takes a collision at the era node, on the whole identifier. Given witnesses, for ideal hashes and leaving theft aside, the bound on blocking reaches 1 at $2^{124.7}$ classical or $2^{82.3}$ quantum queries, and the bound on burning at $2^{128.5}$ or $2^{84.8}$. The attacker may hold $\mathsf{vs}$ and may mine. (See Section 2 of [the tower theorem](../recursion/tower-theorem.md), and Theorem 5 of [the ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md). The quantum figures use the constant 6 in Section F there.)

To reach real chains, Theorems 1 and 2 must be put as events. Lemma W and the lemma on burning in the tower theorem do that, given (T1) and (T2). Theorem 0 then applies to each event. For quantum attackers, [the device bound](../signing/device-authority-quantum.md) treats parts (a) to (d), without faults and under the additions in its Section 7.

Four ways to lose funds lie outside Theorem 2:

- A malicious host hands out a handle of its own making.
- A user pays twice, after the host falsely reports that the first payment failed.
- A payment needs to be delivered again, and the payer's seed has been discarded.
- A user who has lost the account words takes a look-alike enrollment for the real account.

### Delivering a payment again

A malicious host cannot change whom an approved payment goes to. But it can make the payee miss the note, by withholding the carrier or by using a counter beyond the gap. The payer's log is the remedy, because the device wrote it. The payer reads $(k,\mathsf{pk})$ from the log and hands them over with the note's position, and the payee sweeps the note. The lemma below shows that this works whatever the hosts did. A second lemma, in the next subsection, says when the payee needs no help.

Both rest on two deterministic functions. $\mathrm{Note}(k,t,\mathsf{chk},\mathsf{pk},a,v,\mathsf{mode},\text{memo class})$ builds an own output or an output to a payee:

```math
\begin{aligned}\mathsf{hdr}&=t\Vert\mathsf{chk}\Vert\mathrm{Feistel}_k(v\Vert\mathsf{mode}\Vert\text{memo class}),\\ \mathsf{rcm}&=\mathrm{H2}(k,\mathsf{hdr},\mathsf{pk},a,v),\\ x&=H_{\mathrm{cm}}([1,a,v]\Vert\mathsf{rcm}\Vert\mathsf{pk}\Vert 0).\end{aligned}
```

$\mathrm{OpenNote}(k,\mathsf{pk},\text{leaf})$ undoes it. It inverts the Feistel network, tests the mode, memo class and $\mathsf{amt}$ as in Section 10, and recomputes $x$. RecvNote is OpenNote after the tests on the tag and counter. RecvOwn is OpenNote under the $k$, $\mathsf{nk}$ and $\mathsf{pk}$ that come from $`(Z,e_{\mathrm{exp}},t)`$.

For each input slot, a log holds the position of the pinned leaf, as the word $\text{height}\vee\mathsf{index}\ll 32$, or all ones if the slot pins nothing. This also fixes $\mathsf{kinds}$. Heights are below $2^{32}$ (Section 2), and rule C1c keeps $\mathsf{index}$ below $`3^{15}<2^{24}`$. So the word fixes the position, and no position is all ones. A reader refuses a log with $\mathsf{kc}>8$.

The two lemmas share a setting. We fix one chain that meets rules C0 to C2 and C4 to C6, and an archive that serves its true bodies and stream. Devices meet AT. Hosts, provers, miners and holders of $\mathsf{vs}$ may do anything. Outputs are in asset 0, and "equal" means equal outside CR1 to CR3. A part is *approved for* $\mathsf{pol}$ if some live leaf of $\mathsf{pol}$ has an uncorrupted key, and each such key of that leaf, or its delegate, gave an approval that opened the part under $\mathsf{pol}$. Section 2 of [the tower theorem](../recursion/tower-theorem.md) has the exact definition.

**Lemma (re-delivery).** Let $Z$ be the contents of an account, rebuilt from the seed if it is single, or from a blob or backup if it is shared. Suppose that none of the events V3(a), V3(b), V5 and V6 occurs, for the openings and preimages that the reader computes. Let an executed approval open a final part under the account's $\mathsf{pol}$. Then:

- (a) RecvOwn accepts each output that the approval counted as own, whatever its tag $t$. It returns $\mathsf{nk}$, $\mathsf{rcm}$, $\lambda$ and the effective value.
- (b) The part is believed. Suppose further that the account is honest in the epochs in which the parts concerned were mined. Then every believed part is approved for $\mathsf{pol}$. And an opened note under $\mathsf{pol}$ has an identifier in an entry of a final part if and only if a believed log holds its position.
- (c) Each of the part's other outputs with $v>0$ has a record $(k,\mathsf{pk})$ in its log, where $\mathsf{pk}$ is the address that rule D3 took for the payee shown. $\mathrm{OpenNote}(k,\mathsf{pk},\text{leaf})$ accepts, with the $v$ shown and $\mathsf{amt}=0$.
- (d) Suppose that the handle shown is one that rule D6 showed for the index $\mathsf{idx}$ of an account $Z'$. Then $\mathsf{pk}$ is the address at $\mathsf{idx}$, and $(k,\mathsf{pk},\text{position})$ together with $Z'$ gives an opening of the leaf that meets rule S1 with value $v$. Rule D3 set $\mathsf{sp}=0$, so the note is free as long as no accepted part pins the leaf, and the first claim of Theorem 2(e) then applies to it under the hypotheses of that theorem.

*Proof.* The policy $\mathsf{pol}$ binds $\mathsf{vs}$ and $\mathsf{uw}$ (Section 3), so the blob that the device used gives the same keys as $Z$. The $\mathsf{sighash}$ is on the chain, so the part has the $`e_{\mathrm{exp}}`$, outputs, headers, log and $w_0$ that the device computed. Below, "by V5" means "because event V5 does not occur", and likewise for the others.

(a) RecvOwn recomputes from the leaf what rule D3 built from $`(Z,e_{\mathrm{exp}},t)`$. After output 0, $\mathsf{amt}=0$. At output 0, $\mathsf{amt}=\mathsf{f}(j)\le\mathsf{f}(\mathsf{kc})\le v$, by V3(b) and since rule D1 tested rule O.

(b) Output 0 is own, so (a) gives $t_0$ and hence $\mathsf{kp}$, which opens the log. By V5 each pin is a leaf of the forest. Rule D1 opened that leaf, so its position is the one logged. All the other inputs to $\theta$ and $E$ are in the body, the log and $Z$. So the reader recomputes the device's $w_0$, and believes the part. Conversely, the reader of a believed part holds a preimage of $E$ that has this $\mathsf{pol}$ and hashes down to $w_0$, so by V6 the part is approved.

Now suppose that a final part shows an identifier of the note. By V3(a) it is approved for $\mathsf{pol}$, and hence believed. By V5 its entries are $\mathrm{Pub}$ of the keys that the device opened. By Lemma K one of those is $\mathsf{mk}$, and is not a dummy key. Its slot therefore pins $\lambda$, and is logged.

Suppose instead that a believed log holds the note's position. The ladder is binding, so the approving device had the same preimage of $E$ as the reader, and it pinned $\lambda$. Since $\lambda$ fixes $\mathsf{mk}$, by V5 the entry shows an identifier of $\mathsf{mk}$.

(c) By rule D3, such an output is not output 0. The device built it with $\mathrm{Note}$ and logged it as $(k,\mathsf{pk})$, and (b) opens the log.

(d) Rule D3 took $\mathsf{pk}$ from a body with $\mathrm{G}(\text{body})=\eta$, and so from the body that rule D6 made. The payee finds $\mathsf{idx}$ by matching $\mathsf{pk}$. Then $Z'$ and $\mathsf{idx}$ give $\mathsf{nk}=\mathrm{H2}(\mathsf{nks},\mathsf{pol}',\mathsf{uw}')$, and $(k,\mathsf{hdr},\mathsf{pk},0,v)$ gives $\mathsf{rcm}$. ∎

The four events are unlikely even against a holder of $\mathsf{vs}$. Given (T1) and (T2), Lemma W of the tower theorem bounds them in $`G_{-1}`$ by CR1 to CR3 and the probability of forging a device's signature, which SIG and PRF bound in turn. That holds also for the core $`C_{\mathrm{int}}^{+}`$, defined after Theorem 3, which hands $Z$ to the attacker. Theorem 0 carries the bounds to real chains.

The lemma does not cover a shared account that has neither blob nor backup, unless all the seeds rebuild $Z$ as in step 2 of enrollment (Section 3). Nor does it cover mints and hot accounts, which have no approval, or handles that a host made. Part (d) does not cover an address that the device took from a Merkle path under a contact id.

### Recovery without the payer

Re-delivery needs the payer's help. In modes C and P, if the payer followed the rules, the payee needs only its own account and the chain. The worry is that RecvNote has a memory: it looks only $g$ counters past the highest that it has credited. But seeing more of the chain only makes it more willing to accept.

*Full recovery* runs RecvNote over all final leaves, block by block. It tries every index $\mathsf{idx}$ in the range of rule D6 for which $16I$ is at most the tip's epoch plus 1. For each, it tries every channel key $K$ that comes from a final carrier (mode C), from the secret $s$ (mode P) or from a believed mailbox checkpoint (mode M). A channel starts at the earliest start found for it. The counter $\mathsf{top}$ of Section 10 is kept for each $(K,e,\text{lane})$.

A *payer's notes* on a channel are the leaves that its drafts pay on that channel and that lie above the tip that its host had when drafting. The payer's tests in Section 10 read only these, and its last final counter is $-1$ if none is final at $(K,e,\text{lane})$.

**Lemma (recovery without the payer).** Fix a chain as for the lemma on re-delivery.

- (a) Suppose that RecvNote, with these rules and an index in the range of D6, credits a note on some subset of the final leaves, carriers and believed mailbox checkpoints. Then full recovery credits that note, at the same value.
- (b) In mode C or P, let the handle $\eta$ come from rule D6, and let the payer's device and host follow rule D3 and Section 10 on blocks of this chain. In mode C, let decapsulation of the payer's ciphertext return the payer's key. Then full recovery credits every final note of the payer on the channel, whatever other holders of $K$ and $s$ post.
- (c) Assume the hypotheses of the lemma on re-delivery, and let a final part show an identifier of a known note of an honest account. Then looking up the note's identifiers finds that part's transaction, and RecvOwn returns every output there that an approval under one of the wallet's accounts counted as its own.

*Proof.* (a) Induct on blocks. With more data, the channel starts no later, $\mathsf{top}$ is no lower, and if an earlier block gave a note then it still does. All three only relax the tests, and the other tests read nothing but $K$, $\mathsf{idx}$ and the leaf. Full recovery does try this channel, because $K$ is a function of $Z$, $\mathsf{idx}$ and the final transactions, and by rule C1b, $16I\le e\le\text{tip's epoch}+1$.

(b) The payer used the body that D6 made. In mode C the carrier is final, and it has $`16I\le e<D`$, which the device checked. Its header passes, and its handshake blob gives the payer's $K$ and $\mathsf{conf}$. So the channel starts at or before the block of any note sent after the carrier was final. In mode P, a leaf with $e\ge 16I$ lies in epoch $16I-1$ or later by C1b, and that is when the channel starts.

Now induct on blocks. The payer's notes that were final when a note was sent lie in earlier blocks, and so are credited. Hence $\mathsf{top}$ is at least the last final counter, $m\le\mathsf{top}+g$, and the tests on $D$ and on the last use pass. Other leaves can only raise $\mathsf{top}$.

(c) The identifiers are functions of $\mathsf{mk}$, and all the approvals of one $\mathsf{sighash}$ are executed together. Apply part (a) of the lemma on re-delivery. ∎

Part (b) fails in mode M. There the receiving host knows $s$ and the public key, so it can make a handshake blob of its own, and it can drop the mailbox checkpoint. The lemma also says nothing about a reorganization that undoes final blocks and so removes a carrier, or a channel's first note, after $D$.

### Transparent inputs

Theorem 2 borrows two facts about the transparent pool: an input is spent at most once (X1), and it cannot be forged (X2). The first takes some care. An output is named by its $\mathsf{txid}$, so if one transaction were accepted twice, its spent outputs would come back to life. A transaction with a transparent input cannot recur, since that input is gone. One with only shielded parts is stopped by the minimum fee. Some note must pay that fee, and the $\mathsf{txid}$ pins the note.

**Assumption XS.** The scheme SX of Section 7 is a post-quantum signature scheme that signs from a seed alone. It is multi-user EUF-CMA secure for up to $2^{64}$ signatures per key, with static corruption and in the fault model of SIG. That is a claim about the signer as the device runs it. Such a fault can change the digest that is signed, so the device guards SX as rule D5 guards the hypertree: it keeps a second copy of what it is to sign, signs in two passes, and sends a chunk of a signature only if the passes and the two copies agree. A device generates each transparent key pair from the randomness

```math
\mathrm{H2}(\text{seed};\ \text{tag},\ \text{network},\ \text{transparent account},\ \text{index}),
```

under a tag kept for that purpose, and by way of $X_0$ where rule W14(c) applies. It exports no secret key. It signs only under rule D2, after the approval, and only signature digests (XL5) of type ALL on the $\mathsf{sighash}$ that it recomputed.

**Lemma (transparent inputs).** Let the transparent pool follow rules XL1 to XL5.

- (a) Work in the game $`G_{-1}`$, with witnesses for all parts. Assume that validators build the tiles themselves and that the listing facts (T1) and (T2) hold. Then, barring a break of CR1 to CR3, on any one chain no $\mathsf{txid}$ is accepted twice, and no name is added twice or spent twice. So X1 and Theorem 2(c) hold in that game.
- (b) Assume XS, and take an accepted input whose script is the single-key script of a transparent key of an uncorrupted seed. Barring a break of CR3 or PRF, or a forgery, a device with that seed signed the input under type ALL, in an approved call on the $\mathsf{sighash}$ of its transaction. This gives X2 for the scripts that devices treat as their own.

*Proof.* (a) Let $\mathsf{tx}'$ be the first transaction in chain order whose $\mathsf{txid}$ is that of an earlier one, $\mathsf{tx}$. Before $\mathsf{tx}'$ no $\mathsf{txid}$ recurs, so no name is added twice. By Section 5, XL2 and CR3, the two have the same $m$, $`\mathsf{eff}_i`$, prevouts and outputs.

If they have no part and no prevout, both are coinbases (XL4) of one height (XL2), and so of one block, which XL4 forbids. If they have a prevout, its name is held before $\mathsf{tx}$, removed by $\mathsf{tx}$, and held again before $\mathsf{tx}'$. So it was added twice before $\mathsf{tx}'$, which is impossible.

Otherwise $m>0$ and there are no transparent inputs. Transparent outputs are nonnegative (XL1), so rule C1b gives

```math
\sum_i(\mathsf{pub}_i+\mathsf{f}_i)\ \ge\ \mathrm{fee}(\mathsf{tx})\ \ge\ \mathsf{floor}\ >\ 0.
```

Summing coordinate 0 of rule B over the parts of $\mathsf{tx}$, as in Theorem 1, gives $`\text{inputs}_0=\text{outputs}_0+\sum_i\mathsf{pub}_i`$. Output 0 of part $i$ lies in that coordinate and has $`v\ge\mathsf{f}(\mathsf{kc})\ge\mathsf{f}(j)=\mathsf{f}_i`$, where $j\le\mathsf{kc}$ by the argument of Lemma 5(a) of [the page on stamps](../recursion/subset-closed-stamps.md). The other outputs are nonnegative. So $`\text{inputs}_0\ge\sum_i(\mathsf{pub}_i+\mathsf{f}_i)>0`$, and some slot $l$ of some part $i$ is a spend, with bit $l$ of $\mathsf{kinds}$ set and $`\mathsf{pin}_l=\lambda`$.

Now $`\mathsf{eff}_i`$ fixes $w_0$, and $w_0$ fixes the preimage of $E$, by the argument of Lemma 5(b) there and Lemma K. So slot $l$ of part $i$ of $\mathsf{tx}'$ is a spend with the same pin, and $\lambda$ is spent twice. That contradicts Lemma 13(e) of [the ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md), which does not use X1. Hence no $\mathsf{txid}$ recurs, each name is added once, and XL3 removes a name at its first spend.

(b) By XL5 and CR3, the key that the input shows is the public half of that transparent key. By PRF, the transparent keys of an uncorrupted seed are as good as independent keys of SX. So, barring a forgery, a device with the seed signed this signature digest. By XS it did so under type ALL in an approved call, and by CR3 the digest fixes the type, the $\mathsf{sighash}$ and the input. ∎

Barring a break of CR3, any failure of (a) repeats a $\mathsf{txid}$ with $m>0$, which is event V3(c) of [the tower theorem](../recursion/tower-theorem.md). So, given IH and FC as well, (a) holds on real chains up to the bound of Theorem 0. That bound is taken with proofs required for all parts, which at $L=0$ means every wallet proof in history. An event that uses X1 but requires fewer parts must add this term.

### Privacy

We define privacy by a game with two worlds. The attacker writes two sequences of commands for the honest wallets, watches one of them being carried out, and must say which. It also builds the chain, and may ask for viewing keys and other secrets as they are made. The game is a relative of ledger indistinguishability in Zerocash, as is the one on [our page on privacy games](../zero-knowledge/privacy-game.md).

Some pairs of worlds are trivial to tell apart, such as one payment against two. The game rules those out by a calculation, in the manner of [Abadi and Rogaway](https://doi.org/10.1007/s00145-001-0014-7). It runs each sequence symbolically, replacing every value that comes from a secret key with an opaque *serial*. What the wallets send in that run is the sequence's *pattern*. The game goes on only while the two patterns are the same, up to a renaming of serials.

Say that Alice pays Bob 5 in one world and Carol 7 in the other, over existing channels and with the same shape, memo class, fee and anchor. In both symbolic runs her part is the same few constants and a row of fresh serials. The patterns agree, so the attacker should be unable to tell the worlds apart. If it holds the key of her channel to Bob, the 5 appears in one pattern only, and the game stops before the part is sent.

So the claim is that nothing leaks but the pattern, which is defined exactly below. Among the things that a pattern shows are these.

- Of a transaction: its parts, with their link and port flags, memo classes, $\mathsf{pub}$, $\mathsf{base}$ and anchors; its $`e_{\mathrm{exp}}`$; its payer indices and other transparent data; and whether it is a carrier.
- Of a wallet's traffic: times and connections, the node and prefix length of each query, the last sync, $\rho$, the handle tier, the $\mathsf{start}$ date in a mode M handshake blob, and whether each command succeeded.
- Repeats: of versions of one part, of one key's points, of box tags and claim tags, and of a port with the same $c'$.
- After a reorganization: which pending parts had an input, a checkpoint leaf or a credit in the replaced blocks.
- Whatever follows from the secrets that the attacker asked for.

The attacker is online for time $T_1$, and afterward may study its record at leisure. We write $`T_1^{*}`$ for $T_1$ plus the work of the honest parties and of the game's tests, and $T_2$ for $`T_1^{*}`$ plus the time spent afterward. Proofs and signatures have to be unforgeable only while the attacker is online.

**Theorem 3 (privacy).** Let the attacker be classical, and let validators build all tiles themselves. Let honest wallets follow Section 10, including rule W14, with a signer that has no cap on its searches. Assume:

- IH, FC and AT, while the attacker is online;
- TD', PRF, DEL, RET, LNK, CP, ST and the listing facts (T1) and (T2);
- SYM, VAL, PAY and encoder completeness, which are stated below.

Then in the game $`\mathrm{PRIV}^{*}`$, defined below, with at most $N$ attempts at a wallet proof,

```math
\mathrm{Adv}\ \le\ 2\big(\varepsilon_{\mathrm{int}}+\varepsilon_g+g_{\mathrm{ch}}+\varepsilon_{\mathrm{cp}}+\varepsilon_{\mathrm{val}}\big)+2\,\delta(T_2)+4\,\delta(T_1^{*}),
```

where

```math
\delta=\sqrt{2N\kappa}+\mathrm{coins}+\mathrm{PRF}+\mathrm{DEL}+\varepsilon_{\mathrm{ret}}+\varepsilon_{\mathrm{lnk}}.
```

| Term | What it pays for |
| --- | --- |
| $`\varepsilon_{\mathrm{int}}`$ | a failure of integrity, such as an unapproved spend |
| $\varepsilon_g$ | a copy of an honest output in someone else's part |
| $`g_{\mathrm{ch}}`$ | values that collide by accident |
| $`\varepsilon_{\mathrm{cp}}`$, $`\varepsilon_{\mathrm{val}}`$ | a failure of CP, and a host that acts on an invalid chain |
| $\sqrt{2N\kappa}$ | what wallet proofs reveal when made with true randomness |
| $\mathrm{coins}$ | using seeded randomness instead, as our prover does |
| $\mathrm{PRF}$ | the pseudorandomness of the circuit's hashes |
| $\mathrm{DEL}$ | headers, memos, logs and handshakes |
| $`\varepsilon_{\mathrm{ret}}`$, $`\varepsilon_{\mathrm{lnk}}`$ | private fetches, and sealed messages between hosts |

Here $\kappa$ is the divergence per attempt in Theorem 4 of [the proof system's page](../zero-knowledge/hiding-binary-iop.md). The first two terms are sums of Theorem 0's bounds, for attackers of time $`T_1^{*}`$. So they add its oracle terms and the losses $\delta_l$ of IH to the advantages against CR1 to CR3, PP, TD, FOLD, SIG and PRF. The terms $`\varepsilon_{\mathrm{ret}}`$, $`\varepsilon_{\mathrm{cp}}`$ and $`\varepsilon_{\mathrm{val}}`$ depend on the deployment.

The attacker has to be classical only while it is online. Every term but $\delta(T_2)$ bounds an event of the online phase, and each step that costs $\delta(T_2)$ is statistical or runs the attacker once, from its start. So by [the one-run lift](../../12-quantum-proofs.md#the-one-run-lift) the same bound holds for an attacker that studies its record on a quantum computer, if the terms of $\delta(T_2)$ are taken against such programs, with $\mathrm{G}$ queried in superposition. For an ideal keyed hash, Lemma K5 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md) bounds the advantage against $U$ keys of 256 bits by about $4q^2U/2^{256}+U^2/2^{257}$ for $q$ queries. At $U=2^{40}$, twice one such term [reaches](../../code/systems/registry-specification/terms.out) 1/2 at $q=2^{106}$.

Two of the assumptions carry much of the weight. DEL says that the whole wallet layer may be replaced by an ideal one. SYM says that wallets take no decision that a symbolic run cannot follow, and we read it off the rules.

The proof is in the three lemmas that end this section. It moves from either world, through hybrids, to one game that does not depend on the world.

1. *The witness switch.* Fix a preimage $`s_{\mathrm{td}}`$ for the simulation trapdoor, which exists by TD'. Honest witnesses are valid, by rule W13. Replace each with $`s_{\mathrm{td}}`$ and an inner witness made entirely of dummies. Theorem 4 of the proof system's page bounds this step for every hash, even when the proof is verified inside another. Proofs now depend only on their statements, and the later hybrids hold $`s_{\mathrm{td}}`$ as 64 bytes of advice.
2. *The keyed values.* Replace everything computed under a secret key with random values. First come the headers, logs, memos and handshakes, by DEL. Then come the commitments, entries and links, which are pseudorandom under $\mathsf{rcm}$, the note keys and the links' salts. What remains is the pattern.
3. *The chain.* These steps need honest wallets to react to the chain as their symbolic runs do. Accidents aside, they do so unless the attacker causes a *Bad event*, such as spending one of their notes. Theorem 0 bounds Bad events in the real world, while the attacker is online and does not hold $`s_{\mathrm{td}}`$.

One Bad event, called (g), needs more. The attacker might copy an honest output into a part of its own, and watch for the wallet that reacts. It does not know the opening, so it should be unable to prove that part. To argue so directly we would have to extract from its proof while simulating the honest ones, which Theorem 0 does not allow.

This is what the field $\mathsf{sp}$ is for. Rule O lets a commitment carry either $\mathsf{sp}=0$ or the policy of the part that makes it. Imagine a world in which honest commitments carry their maker's policy. There a copy can be made only under that same policy, so it is an unapproved part. This is the event Vg, and Theorem 0 with the lemma on two more events below bounds its probability by $\varepsilon_g$. Commitments are pseudorandom, so that world leads to the same last hybrid as the real one. In that hybrid, then, (g) has probability at most $\varepsilon_g+\delta$. Theorem G and Option W, in Section 7 of [the tower theorem](../recursion/tower-theorem.md), are two other ways to deal with copies.

### How far Theorem 3 reaches

With true randomness, the proofs themselves reveal very little. The salts have 8 words, and [the largest wallet proof](../../code/shared/blake3-proof/stamp/src/lib.rs) has $n_0=36\cdot 2^{15}$ Merkle leaves. Then $\kappa\le 2^{-235.8}$, so $\sqrt{2N\kappa}\le 2^{-97.4}$ after $N=2^{40}$ attempts. The bound has this term six times, which [makes](../../code/systems/registry-specification/terms.out) $2^{-94.8}$. Our prover is seeded, so its hiding also rests on PRF, through the term $\mathrm{coins}$. That is an advantage against $N$ seeds at once, about $qN/2^{256}$ for an ideal keyed hash and $q$ classical queries.

The first two terms of Theorem 3 add up Theorem 0's bound for nine events, counting the two clauses of V5 apart, and the theorem doubles them. So each level's loss $\delta_l$ can enter 18 times. To evaluate them as in Section 12, charge every event the sum that gives the figure for creating value. Add SIG for the three events that need it (V3(a), V6 and Vg), PP as Section 2 of [the tower theorem](../recursion/tower-theorem.md) bounds it, and the further terms for CR1 to CR3. Then at $L=14$, with no faults and PRF left out, the two terms, doubled, [reach](../../code/systems/registry-specification/terms.out) 1/2 at $Q=2^{121.9}$, against $2^{124.9}$ for theft. Their constant part is $2^{-76.6}$, six times the $2^{-79.2}$ for $2^{30}$ keys in Section F of [the signature's page](../signing/ladder-hypertree-signatures.md).

The short headers cost far more. If an account draws $2^{10}$ of the 64-bit tags $t$ in one epoch, two of them collide with probability about $2^{-45}$. A game that spans $2^{30}$ such accounts and epochs has $2^{49}$ pairs of tags. Each pair counts once for each of the two runs in $`g_{\mathrm{ch}}`$, which enters the bound twice, so these add $2^{-13}$ however little the attacker computes. The other accidents in $`g_{\mathrm{ch}}`$ involve values of 88 bits or more. The term DEL, which enters the bound six times, includes $2^{-64}$ for each attempt to forge the 8-byte check of a box header.

The theorem is for a signer without padding. Our padded signer refuses about one message in $2^{20}$, at points that depend on its key. For it the bound gains about $2n/2^{20}$ over $n$ signatures, which soon exceeds every other term. A higher cap on the searches [takes the rate of refusals to $2^{-64}$](../../code/systems/registry-specification/sizes.out), for 22% more hashes in each signing pass. The added term is then $2^{-23}$ at $n=2^{40}$.

Some parties learn more than an outsider does.

- Whoever has both a note's $\mathsf{nk}$ and its $\mathsf{rcm}$ sees the note spent. The payee's prover gets the first, and the payer and the payer's prover get the second. A holder of $\mathsf{vs}$ opens everything.
- The makers of two linked parts both learn the carry.
- If a payment is drafted and signed afresh, its real entries repeat and its dummies do not. So anyone who sees both learns which slots were real.
- Anyone who saw a part's anchor and entries, or guesses them, can match a cut's digest to that version of the part.
- A miner that controls a wallet's view of the chain can test whether a transaction concerns the wallet, by showing it a fork without that transaction.

The theorem also says nothing about timing or transport, about tagging a wallet through its anchor by shifting its tip one block, or about a backlog in the list that all wallets download beside their PIR queries. It does not show that the wallet rules keep a queried point out of entries, since such a repeat is part of the pattern. It assumes that no host is rolled back undetected, and that the attacker asks for a secret when it is made or not at all.

Finally, the game leaves out corrupt hosts, members and delegates of an honest account; roots of handles, contact ids and contacts; the public and detached forms and certified tiles; upgrades; and runs that pass its limits on counts.

### The privacy game

The rest of Section 13 makes the game exact and proves the theorem. We start with a simpler game, PRIV, in which the challenger validates chains for the hosts and stops before any of them reuses a name. The last lemma removes both conveniences, which gives $`\mathrm{PRIV}^{*}`$.

**Game PRIV.** The challenger holds a bit $b$ and all the honest seeds, devices and hosts. A host consists of a store and a file, and only the file may be copied. In the challenger's accounts, every key in a policy leaf and every delegate is a direct or chain key of the challenger, and signs only for those accounts. The challenger also runs one server of each set that answers private fetches, and holds the keys that seal messages between hosts. Hot accounts and all other parties belong to the attacker, and nothing about a mint is hidden from it.

**Phase 1** takes time $T_1$. The attacker sends chains, servers' answers, and pairs $`(\mathsf{cmd}_0,\mathsf{cmd}_1)`$ of commands. It may fork freely. The challenger checks each chain under rules C0 to C7 and XL1 to XL5, as a validator of type $L$ (Theorem 0), and ignores one that fails.

The commands are NewAccount, Issue, OpenChannel, Pay and Joint (which draft, approve, prove and hand out), Reprove, Sync (one step, on a named chain), Show, NewHost, Lose (which erases a store), Claim, Report (a message between hosts, as in rule W8(c)), and Backup and Restore (of a file). Each names a host, and ends with a bit for success or refusal. A host's small choices are arguments: the order of slots, the index $i$ of a tag, a drawn pair $(d,j)$, and delays.

The challenger runs $`\mathsf{cmd}_b`$ by Sections 3, 8 and 10. It speaks only during commands, and over anonymous connections. Its users compare screens only when their contents are equal.

A *draft* is the set of parts that an honest host builds for one transaction. It is built and sent in one step, and is then *listed*. The challenger asks for approvals only on listed drafts. With a draft it also sends each $E$, and so the whole fee ladder. By rule W9 the cap is at level 8, so every level is allowed.

A host makes an attempt at a proof only with a witness that has passed the check of rule W13. Each attempt sends the statement $x$, with either the proof or an abort. The store, the file and the success bit do not depend on which, since a retry is a separate Reprove.

A *version* of a listed draft is a part on a chain that is approved for its policy by device calls on that draft. A part is *unlisted* if its $w_0$ belongs to no listed draft.

**Phase 2.** The challenger is silent, and the attacker outputs a bit. If $P_b$ is the probability that it outputs 1 in world $b$, then $\mathrm{Adv}=\lvert P_0-P_1\rvert$.

**The proof-free game** $\mathrm{PF}^b$ is what remains after the witness switch. The challenger sends $x$ without a proof. It logs approvals unsigned, and makes no signature until one is to be shown. A host's check under rule W13 takes signatures as valid, and evaluates the other rules with the functions of the game. It checks chains by the test NV of the tower theorem's Section 2, which omits rules C3 and C7 and treats the commitments to the evidence and durable sections as opaque. So the attacker's parts need not have witnesses.

### Which secrets the attacker holds

The command that makes a secret also *declares* whether the attacker gets it. The secret is then sent at once, or never. Some secrets reveal others, by the rules below. If those rules would reveal one that was declared closed or hidden, phase 1 ends.

**Wallet keys** are *exposed* or *closed*. They are the KEM's randomness and shared keys, and every value that keys $\mathrm{H2}$, $\mathrm{G}$ or a seal: seeds, contributions, $\mathsf{vs}$ and its trees, $s$, $\eta$, $K$, $k$, $\mathsf{nks}$, $\mathsf{kp}$ and so on. The computations under these keys form the *wallet layer*.

- Seeds, device keys, the keys split from them and $\mathsf{sk}$ are never sent. The value $X_0$ is sent when its seed is made, so nothing about transparent keys is hidden.
- A keyed evaluation of $\mathrm{H2}$ or $\mathrm{G}$ that holds no closed key shows its output and all its arguments. Whatever is sealed under an exposed key is shown.
- Exposing $`\mathsf{chg}_e`$ also reveals $`\mathsf{own}_e`$, $`\mathsf{det}_e`$ and $\mathsf{pol}$. Exposing $`\mathsf{self}_e`$ reveals $`\mathsf{own}_e`$, $`\mathsf{chg}_e`$, $`\mathsf{det}_e`$ and $`\mathsf{log}_e`$. Exposing a channel's view tree reveals its detection tree.
- An account is *open* in epoch $e$ if $`\mathsf{chg}_e`$ and $`\mathsf{log}_e`$ are exposed. The challenger then sends each tag $t$ that the account draws in that epoch.

**Handles** have three states. An *exposed* handle comes with its KEM randomness, and all the attacker's handles are exposed. Of a *seen* handle, in mode C or M, the attacker has only $\eta$ and the body. An *unseen* handle is closed, and so is the KEM randomness of its channels. When a handshake blob meets a seen handle in either symbolic run, the challenger sends the decapsulated key. It sends nothing if the ciphertext is that of a closed channel to this handle.

**Trials** are a host's attempts to open something. The *last key* of a trial is $k$ for a note, the sealing key for a log, memo or token, and $\eta$ or $s$ for a handle entry, a carrier or a handshake blob. If the last key is closed, the evaluations inside the trial show nothing, and count toward no flag below but Ch1. Each trial has an *ideal verdict*.

- If its last key is closed, it passes exactly the strings that were built under that key. For a note this means $\mathsf{hdr}$, $x$, $`e_{\mathrm{exp}}`$ and the mode as built, subject to the test on $\mathsf{amt}$.
- If its last key is exposed, it runs as usual on the data shown.
- A seen handle passes the handshake blob of a closed channel to it, and rejects any other blob with the same ciphertext.

**Circuit keys** are *shown* or *hidden*. The *root keys* are $\mathsf{nk}$, $\mathsf{rcm}$, $\theta$, the salts of links and the decoy keys, and each is declared one or the other. The *derived keys* are $\mathsf{mk}$, $\mathsf{th}$ and the dummy keys. Together they key six families of functions: $`H_{\mathrm{cm}}`$ and $`H_{\mathrm{mk}}`$ keyed by $\mathsf{rcm}$; $`H_{\mathrm{pk}}`$ and $`H_{\mathrm{mk}}`$ keyed by $\mathsf{nk}$; $E$ and $`H_{\mathrm{th}}`$ keyed by $\theta$; $`H_{\mathrm{lk}}`$ keyed by its salt; $`\mathrm{PRF}_{\mathsf{th}}`$; and $`\mathrm{PRF}_k`$ under note, dummy and decoy keys.

An evaluation of one of these is *closed* if its input holds a hidden key. Otherwise it is *open*, and shows all its arguments. A derived key is hidden exactly if its evaluation is closed. A commitment, part or link is closed if its $\mathsf{rcm}$, $\theta$ or salt is hidden.

The command Show sends the witness of a part whose circuit keys are all shown, and so models a delegated prover. A shown $\mathsf{pol}$ shows its eight preimages, and a shown member id shows its preimage.

### Symbolic runs and patterns

A *serial* stands for one of these values:

- a random draw, or an $\mathsf{sk}$;
- the KEM randomness of a seen handle, or of a closed channel to one;
- the KEM randomness of a channel to an unseen handle, whose ciphertext and shared key count as functions of this serial alone;
- the output of an evaluation that is closed or that holds a closed wallet key;
- the round functions of a Feistel network under a closed key.

Each of the three fields of a header is a separate serial, even where one such evaluation gives several of them, as for a dummy header or the check of a box header. The *kind* of a draw or an output is its length. For any other serial it is the line in the list above, and for a key pair also its type and parameter set.

A *term* is a constant, a range of bits of a serial, or a named public function of terms. The functions are those that give an $\mathsf{sk}$'s $\mathsf{ak}$ and signatures, the KEM's public keys, ciphertexts, shared keys and decapsulated keys, a member id, $\mathsf{pol}$, $\lambda$, the digest from which $\theta$ is derived, $w_j$, the $\mathsf{sighash}$ and $x$. Plaintext is a constant, and so is any other value that is computed from shown data alone. On a closed channel, the key that the payee decapsulates is the term for the payer's shared key. Every field that the challenger sends is a term. A proof counts as its circuit id and the term for $x$. A claim tag that is used again repeats its $k$. With the memo class of the first use, the header's field $w$ has the same name as before (below), and so the same serial. With another class, $w$ is the term for a balanced Feistel network on that class. Its round functions are one serial, with one value reset in each of the last two rounds so that the first class goes to the first $w$. Since that $w$ is uniform, the functions so reset are uniform too.

The *normal form* of a term, at a given point of the game, has each subterm that has been sent replaced by its value, and each function of values evaluated. The *name* of an evaluation is its function with the terms for all its arguments, keys included. An evaluation gets a new serial unless its name equals that of an earlier one, and then it gets the serial of the first such. Names are compared by their normal forms at that point, old names as well as new, so a name does not change its serial when one of its arguments is sent. An evaluation of $`H_{\mathrm{mk}}`$, which takes two keys, counts as one under $\mathsf{rcm}$ if that is hidden, and otherwise under $\mathsf{nk}$.

The *pattern* of a command is the list of its messages as terms, each with its time, connection and length. For private fetches and messages between hosts it has only times and padded sizes. This is the leakage of Theorem 3.

A symbolic run has no secret bits, so it can follow a wallet only if the wallet's decisions do not need them. We read the following off Sections 8 and 10, with rule W14, and take it as an assumption.

**Assumption SYM.** Hosts and devices branch only on shown data, on their own plaintexts, counters and marks, and on the tests Z1 to Z7 below. They use a hidden circuit key only in witnesses and in the six families of functions. No host reads copies of links, ports, checkpoint strings or dummy entries, or hits on decoys.

The *symbolic run* $`\mathrm{Sym}_c`$ carries out the commands $`\mathsf{cmd}_c`$ on terms, on every chain that the challenger accepts. When a field that the attacker supplies equals one that the challenger has sent, the run reads it as the term of the first such message. A term that has been sent has the value in its message, in both runs. Tests on shown data run as usual, and this covers the tags of an open account. The others are answered as follows.

| | The wallet's test | The symbolic answer |
| --- | --- | --- |
| Z1 | RecvNote, RecvOwn, or the check of a carrier, blob, handle entry or seal | The ideal verdict, except that an output with hidden $\mathsf{rcm}$ passes only in a version of a draft that lists it. |
| Z2 | Does an identifier or tile key occur, for a note whose leaf is on this chain? | For a hidden $\mathsf{mk}$, yes exactly if a version that pins the note is filed there. |
| Z3 | Is this part believed? | For a closed $\mathsf{kp}$, yes exactly if it is a final version of a part drafted under this account's $\mathsf{pol}$. |
| Z4 | Are two values equal? | The normal forms of their terms are compared. |
| Z5 | Does a path or a whole bucket pass? Did a fetch abort? | What passes is taken as true. The abort bit of a fetch, or of a message between hosts, is shown, and both runs read it. |
| Z6 | Does the witness pass the check of rule W13? | This follows from Z1 to Z5 and the plaintext, with signatures taken to verify. |
| Z7 | Must a tag be skipped, by rule W14(e)? | No. |

Test Z4 compares either two keys $\mathsf{ak}$, or two 256-bit values that are not circuit keys, closed wallet keys or an $\mathsf{sk}$. It compares a string from the attacker only with a serial or a term already sent, and two computed values only if they come from the same hash.

A symbolic run counts a version as confirmed whatever its entries are, and treats it as showing nothing.

**The checks.** The challenger performs both $`\mathrm{Sym}_0`$ and $`\mathrm{Sym}_1`$, and makes three checks on each command before it tests the flags below. A failed check ends phase 1 before the next message.

- **EQ (equal patterns).** Message by message, success bits included, the two patterns agree under a single bijection of serials for the whole game, which preserves kinds.
- **FR (fresh names).** In neither run is a second set of arguments, or a second account, given to the name of a closed note, or to a pair of a closed $\mathsf{kp}$ and a tag. A note's name is $(K;e,\text{lane},m)$ or $(\text{account};e,t)$. Equal arguments are a replay, which is allowed, and claim tags may repeat. Also, no account issues an $\mathsf{idx}$ twice. And no name $`(\mathsf{self}_e;d,m)`$ is drawn twice, unless its account is open in $e$.
- **LIM (limits).** Neither run passes $N$ attempts at a proof, $n_B$ serials, $n_A$ strings compared or evaluated in the open, $P_t$ pairs of tags in Ch2, $`n_{\mathrm{ck}}`$ pairs of counters in Ch3, the query limits of DEL, or $2^{64}$ signatures. Which evaluations the flags need is fixed by a run's terms and the chains, and these count toward that run's limits.

### Flags

A real run can part from its symbolic run in two ways: the attacker does something that should be infeasible, or random values happen to collide. The challenger watches for both. On each accepted chain, answer and evaluation it tests the following *flags*, using its own values in world $b$.

**The Bad flags** are the attacker's doing.

- (a) A part shows a listed $w_0$ and is not a version.
- (b) A version has a fee level above its cap, or entries other than those that $\mathrm{Pub}$ gives for its keys at $e(h)$.
- (c) For a note of the challenger's whose leaf is on the chain, either an unlisted part offers an identifier that the challenger has evaluated, or a host looks up $\mathrm{Key}(\mathsf{mk},v)$ in a listed tile $(v,J)$ that has this key from an entry with another first identifier.
- (d) An unlisted part is believed for one of the challenger's accounts.
- (e) A version pins a leaf that is absent under its anchor, or that a version pins in an earlier transaction or slot.
- (f) A $\mathsf{txid}$ with $m>0$ occurs twice.
- (g) An output of an unlisted part is a listed pair $(x,\mathsf{hdr})$ with hidden $\mathsf{rcm}$.
- (h) A path, bucket, row of the stream, row of the directory or cover passes its check but is false for the chain. Or two of the challenger's evaluations of one hash agree, where either neither is closed and their inputs differ, or exactly one is closed and Ch5 does not hold.

For (h) there are four hashes. The first is $H$, PRF, the chains and the ledger's trees together. The second is $\mathrm{B2}$, and the third is the header hash. The fourth is $\mathrm{H2}$ and $\mathrm{G}$, where they have 256-bit output and no closed key. We do not count evaluations under a decoy key, those whose output is a hidden key, or those inside the signer, the prover and rules C3 and C7. The other evaluations of test Z6 are made in every game.

**The Chance flags** are accidents.

- Ch1. A trial's verdict differs from the ideal one, or the payee of a closed channel decapsulates a key other than the payer's, or a private fetch or a message between hosts delivers false or incomplete data.
- Ch2. A drawn tag $t$ equals one that any host drew earlier for that account and epoch. Or in $`\mathrm{Sym}_{1-b}`$, two tags drawn for one account and epoch have been sent with the same value. A claim tag counts at its first use. Where an account is open, only the tags $t_0$ of claims count.
- Ch3. For a note with hidden $\mathsf{mk}$, the same $(c,\mathsf{ctr},\mathsf{ctr}')$ occurs under two different pairs of part key and slot, and one of those part keys is closed.
- Ch4. Consider the 256-bit serials of the wallet layer that Z4 compares, that salt a policy or from which such salts are derived, and the 256-bit outputs of closed evaluations that are not keys. One of these equals another, or equals a compared string that is older than its first showing in full. Or an identifier or tile key of a hidden $\mathsf{mk}$ is $0$ or $2^{256}-1$.
- Ch5. An open evaluation agrees with a closed one of the same function, whose output is not a key. And their two keys also give equal outputs on one further input, which no rule uses.
- Ch6. Two keys $\mathsf{sk}$ give one $\mathsf{ak}$, or some $\mathsf{pol}$ is 0.

We write $F_b$ for the first flag in world $b$, and $A^b$ for world $b$ of PRIV, halted at $F_b$. After that flag the challenger may behave arbitrarily. The Chance flags cost

```math
g_{\mathrm{ch}}=\frac{2P_t}{2^{64}}+\frac{n_{\mathrm{ck}}}{2^{88}}+\frac{3n_B\,(n_B+2^{36}n_A)}{2^{256}}+P_{\mathrm{key}}.
```

Here $n_A\ge 1$, and $`P_{\mathrm{key}}`$ is any bound on the probability of Ch6 in the game $I^b$ below, where the keys $\mathsf{sk}$ are independent and uniform. If the signer's hashes and $H$ are random functions, then for $U$ keys of the main set we may take

```math
P_{\mathrm{key}}=\frac{U^2}{2^{213}}+\frac{T_1^{*}}{2^{256}},
```

whose first term is $2^{-153}$ at $U=2^{30}$. Two keys with one $\mathsf{ak}$ share their 88-bit identifier and their root. The top tree has $2^{10}$ ladders. Follow one path down from the root, through five selector nodes and a ladder's root to a secret node. If the two keys hash the same input at a node, they have the same labels just below it. So at one of these seven nodes different inputs give one 128-bit label, or else the two 136-bit secrets agree. For a pair of different $\mathsf{sk}$ that has probability below $2^{-88}\cdot 8\cdot 2^{-128}$. There are fewer than $U^2/2$ pairs, and the other half of the term covers equal $\mathsf{sk}$. The second term is for a hash call with output 0.

### The assumptions for privacy

Each advantage below is taken against programs that hold $`s_{\mathrm{td}}`$ as advice, and for *admissible* events. An event is admissible if it can be computed, within the time allowed, from:

- the attacker's view and the two symbolic runs;
- the $\mathsf{sighash}$ and range of each approval;
- the name of the first flag;
- the outputs of closed evaluations that are not keys, even at inputs that no rule uses.

RET, LNK and DEL are applied in that order, each in the game halted at $F_b$.

**RET and LNK.** In $\mathrm{PF}^b$, make private fetches and messages between hosts ideal. The challenger reads true and complete rows off the host's chain, and passes the messages itself. The attacker gets times and sizes, and sets the abort bits. These two changes cost $`\varepsilon_{\mathrm{ret}}`$ and $`\varepsilon_{\mathrm{lnk}}`$.

**DEL.** In the resulting game, make the wallet layer ideal, as follows. This costs at most $\mathrm{DEL}$.

- Evaluations that hold a closed wallet key give independent uniform outputs, one for each name. This holds both for keys, such as $\mathsf{sk}$, $\mathsf{rcm}$ or an exposed tree node, and for other values, such as the fields of a header or anything sealed. The third item has the one exception.
- Seen handles have real public keys and ciphertexts, made from fresh randomness. Each ciphertext to an unseen handle is made under a fresh key pair of its own.
- A claim tag that is used with several memo classes takes each $w$ from one Feistel network with private random round functions.
- Every trial gives its ideal verdict.

**PRF** is the sum of the multi-user advantages against the six families of functions under circuit keys. The term $\mathrm{coins}$ is the advantage against the cascade that expands the prover's randomness, under rule W14(a). The fee ladder needs no term, since the game sends each $E$.

**Encoder completeness.** Honest signers finish with signatures that verify. A witness that passes the check of rule W13 encodes to a valid assignment of the circuit. For every $d$, so does $`s_{\mathrm{td}}`$ with an inner witness of dummies. The first clause is why Theorem 3 takes a signer with no cap on its searches. A padded signer behaves alike until its first refusal, so it adds twice the probability of a refusal to the bound.

**VAL.** Except with probability $`\varepsilon_{\mathrm{val}}`$, every chain of headers that a host acts on belongs to a chain that a validator of type $L$ has already accepted. For hosts that validate, $`\varepsilon_{\mathrm{val}}=0`$. CP does not bound it.

**PAY.** Only one account pays a given handle in mode P.

### Two more events

To bound a Bad flag by Theorem 0, we must put it as an event, in a game against a core that holds the signing keys. The tower theorem's events cover most of the flags. We need two more: Vh for the tile keys in (c), and Vg for the copies in (g).

**The core $`C_{\mathrm{int}}^{+}`$** is the tower theorem's core $`C_{\mathrm{int}}`$, which runs the devices. On request it also gives out $X_0$, an account's contents $Z$, contributions and member channel keys. The proofs for events V2, V3(a) to (c), V5 and V6 in Lemma W there do not need these to be secret. Public keys aside, what is given out depends on a seed only through outputs of $\mathrm{H2}$ other than $\mathsf{sk}$, so by Assumption PRF it says nothing about $\mathsf{sk}$. And Lemmas R and A there ask of a core only that it never hash under a proof tag.

**Event Vh**, with core $`C_{\mathrm{int}}^{+}`$. The attacker opens a leaf with note key $\mathsf{mk}$, and names a part that has an entry filed at an epoch $y$ of era $j$. It also names an inner node or added unit $v$ of that era, whose word is in $\mathrm{sched}(y)$. It wins if the entry's first identifier is not $p_j(\mathsf{mk})$, and yet the entry's tile key for $v$ is $\mathrm{Key}(\mathsf{mk},v)$.

**The core $`C_{\mathrm{sig}}`$** makes keys from uniform $\mathsf{sk}$. It registers policies $\mathsf{pol}\ne 0$ from their eight preimages, provided that the policy leaves hold only its keys. On request it signs $`H_{\mathrm{msg}}(\mathsf{sighash}\Vert[\mathsf{lo},\mathsf{hi}])`$ or, for a key $\mathsf{sub}$ of its own, $`H_{\mathrm{cert}}(\mathsf{sub}\Vert\mathsf{pol}\Vert[\mathsf{until}'])`$. It signs at most $2^{64}$ times, and logs each request.

**Event Vg**, with core $`C_{\mathrm{sig}}`$. The attacker opens output $x_j$ of a part $i$ as a commitment whose $\mathsf{sp}$ is a registered policy. It wins if no logged $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$ has that part's $\mathsf{sighash}$ and $\mathsf{lo}\le i\le\mathsf{hi}$.

Each event requires a proof only for the part named.

**Lemma (two more events).** In $`G_{-1}`$, event Vh is bounded by PP, and event Vg by CR1 and SIG.

*Proof.* For Vh, rule S4 makes the entry $\mathrm{Pub}(k',y)$ for some key $k'$, so its tile key for $v$ is $\mathrm{Key}(k',v)$. The identifiers differ, so $k'\ne\mathsf{mk}$, and the two keys break PP.

For Vg, by rule O the witness reads $x_j$ as a checkpoint string or as a commitment. Barring a break of CR1 (Lemma K), this reading is the attacker's opening. Since $\mathsf{sp}\ne 0$, it is the part's policy. Rule A opens a path under that policy to one of the registered leaves, and not to a filler. By SIG, either a direct key of that leaf signed $\mathsf{msg}$ in a logged request, or its chain key certified a key $\mathsf{sub}$ of the core, which did so. (By Lemma K, no value of $`H_{\mathrm{msg}}`$ is one of $`H_{\mathrm{cert}}`$.) Now $\mathsf{msg}$ fixes $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$, and rule L gives $\mathsf{lo}\le i\le\mathsf{hi}$. ∎

We can now define the first two terms of Theorem 3.

- $`\varepsilon_{\mathrm{int}}`$ is the sum of Theorem 0's bounds for the events V2, V3(a), V3(b), V3(c), V5 (both clauses), V6 and Vh with core $`C_{\mathrm{int}}^{+}`$, plus the terms for CR1 to CR3.
- $\varepsilon_g$ is Theorem 0's bound for Vg, plus the term for CR3.

Both take IH for these cores. Their attacker is phase 1 of ours, run together with all the hosts, the provers and the game's tests. It takes time $`T_1^{*}`$, and does not hold $`s_{\mathrm{td}}`$.

### The hybrids

Let $Y^b$ be $\mathrm{PF}^b$, halted at $F_b$, after the changes of RET, LNK and DEL. The *ideal game* $I^b$ is $Y^b$ with every closed evaluation answered by a uniform value, one for each name. Put

```math
\mathrm{hy}=\varepsilon_{\mathrm{ret}}+\varepsilon_{\mathrm{lnk}}+\mathrm{DEL}+\mathrm{PRF},
```

taken at the time of the whole game, with the attacker, the tests and the event.

**Lemma (hybrids).** Assume SYM, rules W13 and W14, RET, LNK, DEL, PRF, encoder completeness and the listing fact (T1). Then the following statement, which we call **HY**, holds for every attacker that has $`s_{\mathrm{td}}`$ as advice.

- (i) An admissible event has probabilities within $\mathrm{hy}$ of each other in $I^b$ and in the halted $\mathrm{PF}^b$.
- (ii) In $A^b$, $\mathrm{PF}^b$, $I^b$ and every game between the last two, hosts run as $`\mathrm{Sym}_b`$ does until $F_b$. In $A^b$ every witness given to the prover is valid.
- (iii) There is one game $J$, which does not depend on $b$, such that for each $b$ the game $I^b$ can be coupled to $J$ with the same view until $F_b$.
- (iv) In $I^b$, the first flag is a Chance flag with probability at most $`g_{\mathrm{ch}}`$.

*Proof.* Citing a flag means that it has not been raised. We first show that values are told apart by their terms.

*Claim.* The following hold before $F_b$, for the evaluations that (h) counts.

1. Different serials that Ch4 lists have different values, and none equals a compared string that the run does not read as that serial.
2. A closed output differs from the output of any evaluation of the same hash that is not closed.
3. Two evaluations of one hash that are not closed and have equal outputs have equal inputs.
4. Different terms for an $\mathsf{ak}$, a member id or a $\mathsf{pol}$ have different values.
5. Two terms that Z4 compares have equal values exactly if Z4 answers yes.

Item 1 is Ch4, together with the reading rule for a string that comes after the serial was shown in full. Item 2 is (h) if the condition of Ch5 fails, and Ch5 if it holds. Item 3 is (h). In item 4, keys differ by Ch6. Equal member ids have equal inputs, so their direct keys are one term, which fixes the seed, key branch and index. Equal policies have equal leaves and fillers, by item 3 at each level, and so equal keys and salts, which are the same terms by Ch6, item 1 and, for an exposed $\mathsf{vs}$, item 3. For item 5, terms with equal normal forms have equal values in every game. This is by induction on the order of evaluation. In the ideal layers a serial has one value. Elsewhere two evaluations with one serial have names with equal normal forms, and so equal inputs, where Ch1 covers a decapsulated key. Conversely, take equal values. Items 1, 2 and 4 settle the case in which one term is a serial or an $\mathsf{ak}$. Otherwise both are evaluations of one hash that are not closed, with equal inputs by item 3. Their arguments are plaintext, or were sent, or lie under a $\mathsf{pol}$ or member id, where item 4 applies.

(ii) By SYM, it is enough that each test on data that are not shown gives its symbolic answer. A part on an accepted chain is unlisted or, by (a), a version. A version was approved on its draft's $\mathsf{sighash}$, so by (h) it has the outputs, headers, log and $w_0$ of a part of that draft.

- *Z1.* Verdicts are ideal, by Ch1. Let an output with hidden $\mathsf{rcm}$ pass. Its $k$ is closed, since an open evaluation would show $\mathsf{rcm}$. So it is a listed pair $(x,\mathsf{hdr})$ in mode proved, which a mint is not. By (g) its part is a version, whose draft built an output with the value $x$. By items 1 and 2 that output has the same name, so this draft lists it.
- *Z2.* A version that pins the note shows $\mathrm{Pub}(\mathsf{mk},e(h))$, by (b), and by (T1) puts the note's key in each listed tile over $e(h)$. Conversely, let an entry offer the note's identifier. By the first clause of (c) its part is a version, and by (b) the entry is $\mathrm{Pub}$ of the key of its slot. By items 1 and 2, applied to the two identifiers, that key is $\mathsf{mk}$, so the slot pins the note. Let a tile hold the note's key. It is no end value, by Ch4, so it comes from an entry. By the second clause of (c) that entry's first identifier is the note's, and we are in the case before.
- *Z3.* An unlisted part is not believed, by (d). A version drafted under another account has a $w_0$ under which this account's part key sealed nothing, by items 1 to 3, so the trial fails by Ch1. In a final version drafted under this account the log opens. By (e) each pin is a leaf of the chain, and by (h) it sits at the position in its preimage, which is the one logged. So the reader evaluates the names that the device did, and gets the part's $w_0$.
- *Z4* is item 5.
- *Z5.* What passes is true, by (h) and Ch1, and the abort bit is shown.
- *Z6.* Go through the rules of Section 6. S1, S4, O, L, B and the policy clause of A are computed from the host's own data. In S2, a leaf is in the forest if it was credited (Z1) or is an output that a believed log records as a checkpoint string (Z3), and its path passes (Z5). In S3, a tile has a gap around the key exactly if it does not hold the key (Z2), since the key is no end value. In $A^b$ signatures verify, by encoder completeness, and the later games take them as valid.
- *Z7.* If the account is not open, no tag repeats, by Ch2.

In $A^b$ a host proves only after the check of rule W13 has passed, so its witness is valid.

(i) RET, LNK and DEL lead to $Y^b$, at their stated costs. There the hidden root keys are independent and uniform: each is a decoy or the output of an evaluation under a closed wallet key. No proof is made, Show sends no hidden key, Z4 compares no circuit key, and no flag reads the value of a hidden one. So by SYM a hidden key is used only in its own evaluations.

Next, different names under one hidden key are different inputs. The name of $\mathsf{rcm}$ fixes $(a,v,\mathsf{pk})$, or for a dummy note FR does, so $\mathsf{rcm}$ has one input to $`H_{\mathrm{cm}}`$. The challenger evaluates $`H_{\mathrm{mk}}`$ on it only with an $\mathsf{nk}$ that opens that $\mathsf{pk}$. By items 1 to 3 there is one such $\mathsf{nk}$, so these names differ only in $\lambda$, which is shown. The name of $\mathsf{nk}$ fixes $\mathsf{pol}$, and its other inputs $(\mathsf{rcm},\lambda)$ are shown. By FR for the part key, $\theta$ has one input to $E$ and so one to $`H_{\mathrm{th}}`$, and a salt has one input to $`H_{\mathrm{lk}}`$. The inputs to PRF are values, except for the counters of checkpoint strings, which Ch3 covers.

So we can replace the six families by random functions, in the order of their keys: $\mathsf{rcm}$, $\mathsf{nk}$, $\theta$, the links' salts, $\mathsf{th}$, and last the note, dummy and decoy keys. At each step a reduction has oracles for the hidden keys of that family, draws all other secrets itself, and runs the halted game. The flags and the event need only outputs that are not keys, and the extra input of Ch5 is one more query. After the first step $`H_{\mathrm{mk}}`$ under a hidden $\mathsf{rcm}$ no longer reads $\mathsf{nk}$, so a hidden $\mathsf{nk}$ is used only as a key. Each derived key is uniform once the step for its parent is done. The last game is $I^b$, and the steps cost $\mathrm{PRF}$ in all.

(iii) The game $J$ performs both symbolic runs and the three checks, and tests no flag. It draws a serial's value, uniformly for its kind, when a message first uses it, and gives that value to the matching serial of the other run. It sends the values of the terms. The runs and the checks read only the attacker's messages and values that were sent, and treat the two worlds alike, so $J$ does not depend on $b$.

In $I^b$, different serials of run $b$ have independent values, uniform for their kinds, by DEL and the definition of $I^b$. Draw them from a tape indexed by those serials, and let $J$ read the same tape through the bijection. This does not change the distribution of $J$, since the bijection preserves kinds and only grows. By (ii), until $F_b$ each message of $I^b$ is the value of a term in the pattern of $`\mathrm{Sym}_b`$, and so is the message of $J$. By induction the views are equal until $F_b$.

(iv) Ch1 cannot occur in $I^b$. By (iii) we may evaluate the other flags on the tape beside $J$, where the bits of a uniform serial that were not sent are uniform given the view.

- *Ch2.* If the account is not open, $`\mathsf{self}_e`$ is closed, so by FR each tag that counts is a new draw or serial of 64 bits. The $t_0$ of a claim is a new draw, by rule W14(f). The same holds in $`\mathrm{Sym}_{1-b}`$. There $J$ draws the value of such a tag when it is first sent, since by EQ the matching serial of run $b$ is then new to its pattern too. Each of the $P_t$ pairs of each run agrees with probability $2^{-64}$.
- *Ch3.* A counter under a closed $\mathsf{kp}$ is a serial of 88 bits. It enters only evaluations under the hidden $\mathsf{mk}$, so it is never sent.
- *Ch4.* Two serials agree with probability $2^{-256}$, for at most $n_B^2/2$ pairs. At most 36 bits of a serial are sent before it is shown in full. These are the 32 bits of a label, or the prefix of an identifier in a query, which has at most $\log_2(n/64)$ bits (Section 9) for a tile of $`n<2\cdot 3^{26}<2^{43}`$ keys. So a string matches a serial with probability at most $2^{36}/2^{256}$, for $n_An_B$ pairs. An identifier enters the tile keys of at most 182 nodes, each uniform, so end values add $364\,n_B/2^{256}$.
- *Ch5.* The closed key's value at the unused input is never sent, which gives $n_An_B/2^{256}$.

The last two items sum to less than the third term of $`g_{\mathrm{ch}}`$, and Ch6 is $`P_{\mathrm{key}}`$. ∎

### Assembling the bound

The hybrids show that the worlds look alike until a flag is raised. It remains to bound the flags. Most are bounded in the real game, where the attacker has no trapdoor. The Chance flags and (g) are bounded in the ideal one. The hybrids then carry each bound across to the other game.

**Lemma (assembly).** Assume the hypotheses of the hybrids lemma, that validators build all tiles, and also TD', FC, AT, (T2), and IH for the events in $`\varepsilon_{\mathrm{int}}`$ and $\varepsilon_g$. Then in PRIV,

```math
\mathrm{Adv}\ \le\ 2\,\varepsilon_{\mathrm{int}}+2\,\varepsilon_g+2\,g_{\mathrm{ch}}+2\,\delta(T_2)+4\,\delta(T_1^{*}).
```

*Proof.* *From $A^b$ to $I^b$.* Give the prover true randomness, at the cost $\mathrm{coins}$, and make the witness switch. By HY(ii) and encoder completeness, both witnesses are valid at every attempt. Theorem 4 of the proof system's page covers aborts, and lets the distinguisher choose the witnesses, so it may run the whole game and show them. The cost is $\sqrt{2N\kappa}$. Now a proof depends only on $x$. A signature passes the host's check, by encoder completeness, and is otherwise read only when Show sends it. No flag reads the signer, the prover or rules C3 and C7. So move the prover, $`s_{\mathrm{td}}`$ and those two checks into a wrapper of the attacker, which passes on only the chains that meet them. This is $\mathrm{PF}^b$, with the same wrapped attacker for both $b$. With HY(i), an admissible event has probabilities within $\delta=\mathrm{coins}+\sqrt{2N\kappa}+\mathrm{hy}$ in $A^b$ and $I^b$. The time is $T_2$ in general, and $`T_1^{*}`$ for events of phase 1, such as flags.

*Two inequalities.* Let $j$ be the probability that the attacker outputs 1 in $J$, and let $O_b$ be the event that it outputs 1 with no flag raised. By HY(iii), $`j-\Pr_{I^b}[F_b]\le\Pr_{I^b}[O_b]\le j`$. PRIV and $A^b$ agree until $F_b$, so

```math
P_0\le\Pr\nolimits_{A^0}[F_0]+j+\delta(T_2),\qquad P_1\ge j-\Pr\nolimits_{I^1}[F_1]-\delta(T_2),
```

and the same holds with 0 and 1 swapped. Split the flags into two sets: $S'$ holds (a) to (f) and (h), and $G'$ holds (g) and Ch1 to Ch6. If flags of both sets come first together, the tie goes to $S'$.

*The set $S'$, in $A^b$.* For each event, run the attacker, the hosts and the provers around $`C_{\mathrm{int}}^{+}`$, and stop at the first accepted chain on which the event holds. The hosts know the openings and preimages that the event asks for, and Lemma R of the tower theorem gives the evidence. Every policy of the challenger is honest in every epoch, and approvals are given only on listed drafts. So barring a break of CR3, an unlisted part is approved for no such policy.

- (a) The draft's preimage of $E$ ends in the part's $w_0$. If the part were approved for that policy, it would be a version. So V6 holds.
- (b) This is V3(b), or the first clause of V5.
- (c) The first clause is V3(a). In the second, $v$ is not an era node, where a tile key is the first identifier itself. By (T1) its word is in $\mathrm{sched}(y)$ for the entry's epoch $y\in J$, so Vh holds.
- (d) The reader holds a preimage of $E$ with the account's $\mathsf{pol}$, so V6 holds.
- (e) An absent pin is the second clause of V5. If a leaf is pinned twice, then both entries show its identifiers, which is V2, or the first clause of V5 holds.
- (f) This is V3(c).
- (h) Comparing a false path, bucket, row or cover with the chain's own gives a collision. Two evaluations that agree on different inputs are one. If exactly one is closed and Ch5's condition fails, then their functions or keys differ, and so do their inputs. CR1 and CR2 cover the first hash, and CR3 the others.

So the first flag is in $S'$ with probability at most $`\varepsilon_{\mathrm{int}}`$.

*The set $G'$, in $I^b$.* The Chance flags cost $`g_{\mathrm{ch}}`$, by HY(iv). For (g), let $X^b$ be $Y^b$ with three changes. Proofs are made from the true witnesses, with true randomness. Rules C3 and C7 are checked. And each closed commitment is built, and later opened, with its maker's policy as $\mathsf{sp}$, which rules O and S1 allow. By FR a hidden $\mathsf{rcm}$ has one maker, so the names of $X^b$ match those of $Y^b$. A trial on a closed commitment gets its ideal verdict, and $\mathsf{sp}$ enters only witnesses and closed evaluations of $`H_{\mathrm{cm}}`$. So the proofs of HY(ii) and HY(i) apply to $X^b$ as they stand, and the witness switch and the six steps for PRF lead from it to the same $I^b$. The cost is $\sqrt{2N\kappa}+\mathrm{PRF}$, which is at most $`\delta(T_1^{*})`$.

But $X^b$ holds no $`s_{\mathrm{td}}`$, and its keys $\mathsf{sk}$ are uniform. So it can run around $`C_{\mathrm{sig}}`$, asking for a signature only when a simulated device approves. Let (g) be the first flag that is not a Chance flag, with none of those before it. Then the maker's policy is not 0 and was registered, and the game knows the opening of the copied $x$. Barring a break of CR3, no logged request covers an unlisted part. So event Vg holds, which has probability at most $\varepsilon_g$.

*The sum.* In $I^b$ the first flag is in $G'$ with probability at most $`g_{\mathrm{ch}}+\varepsilon_g+\delta(T_1^{*})`$. Carrying this bound to $A^b$, or the bound for $S'$ to $I^b$, costs one more $`\delta(T_1^{*})`$. Hence $`\Pr_{A^b}[F_b]`$ and $`\Pr_{I^b}[F_b]`$ are each at most $`\varepsilon_{\mathrm{int}}+g_{\mathrm{ch}}+\varepsilon_g+2\,\delta(T_1^{*})`$, and the two inequalities give the bound. ∎

### Fresh names

In PRIV it is the challenger that keeps names fresh. Real hosts must do so themselves, even when several share an account or one is restored from a backup. That is the job of the device numbers of Section 10.

**Game $`\mathrm{PRIV}^{*}`$** is PRIV without the check FR, and with hosts that act on chains of headers and on served data, as in Section 10. Both sequences of commands must keep PAY, rules W8(a) and W14, and ST's clauses on stores. That is, a store is atomic and is never copied or rolled back, each initial device number is below 12 and is given to one store, and at most one store without a number issues handles per account, class and epoch. Once VAL or CP fails, the challenger may behave arbitrarily.

**Lemma (fresh names).** Assume the hypotheses of the assembly lemma, and let $`\varepsilon_{\mathrm{cp}}`$ and $`\varepsilon_{\mathrm{val}}`$ cover the hosts of both sequences. Then the advantage in $`\mathrm{PRIV}^{*}`$ is at most that lemma's bound, taken for the attacker together with the honest validators, plus $`2\,\varepsilon_{\mathrm{cp}}+2\,\varepsilon_{\mathrm{val}}`$.

*Proof.* Until VAL fails, the challenger can be handed the whole chain, and barring (h) and Ch1 the served data are true to that chain. We show that the check FR would pass in both runs until CP or VAL fails or a flag is raised. In a symbolic run, a new draw or a new name gives a new serial. Once a draft is built its arguments are fixed, by rule W14(g), so using its names again is a replay. Restoring a file grants no number (Section 10).

*One holder at a time.* Fix an account and a number $`d<12`$. A store is never copied, and knows its own claim by its $e$ and $t_0$. That tag is a new draw, so by Ch2, which covers both runs, different stores hold different claims. Take two stores that use $d$, let the later claim be in block $t_c$, and put $r=e(t_c+\mathsf{fin})$. The later store uses $d$ only once $t_c$ is $\mathsf{fin}$ blocks deep. It may skip the wait only after looking from epoch 0 (Section 10). There it would see the earlier claim, which is an initial number or lies on its chain by CP. So it has to wait. Its expiry epochs are at least $r+2$, and its epochs of issue at least $r+1$. The earlier store acts under $d$ only while its tip is below $t_c+\mathsf{fin}$. For with a higher tip, CP puts block $t_c$ on its chain too. It has looked for claims at every sync since its own, so by rule W8(a) it knows of this one and stops. So its expiry epochs are at most $r+1$, by rule W8(a), and its epochs of issue at most $r$. Hence in each epoch one store at most uses $d$, and it keeps its counters.

Now take the kinds of name in FR.

- A name $`(\mathsf{self}_e;d,m)`$ has one store, which takes each $m$ once.
- A name $(\text{account};e,t)$ has a tag of that kind, a new draw, or a claim tag, which may repeat. By Ch2 two different ones are not sent with the same value, so their names differ.
- A part key is named by the account, $e$ and $t_0$, and $t_0$ is a counted tag or a new draw, since a claim tag goes on a later output. If the part key is closed, the account is not open, and Ch2 applies again. If the account is open, its hosts' draws may meet, and FR asks nothing. So a closed part key belongs to one draft.
- A name $(K;e,\text{lane},m)$ belongs to one account. In mode P this is PAY. In modes C and M, $K$ comes from a part key of the account that opened it, and that key is closed, since the log that it seals holds $K$. For a given $K$, different numbers $d$ have different lanes, and the counter is kept for each $e$, $K$ and lane. If $`d_{\mathrm{open}}\ge 12`$, no number below 12 has lane 0. That lane is used only by the store that opened the channel, which is one store because the part key belongs to one draft.
- An $\mathsf{idx}$ fixes an epoch of issue, by $I$ and the epoch modulo 16. For $`d<12`$ it has one store, which takes each $j$ once. For $d\ge 12$ it has the one store that ST allows, which does the same.

Hence $`\mathrm{PRIV}^{*}`$ and $A^b$ agree until $F_b$, or until VAL or CP fails. The proof of the assembly lemma uses PRIV only up to $F_b$, and each of its two inequalities gains $`\varepsilon_{\mathrm{cp}}+\varepsilon_{\mathrm{val}}`$. ∎

The last two lemmas give Theorem 3.

## 14. Costs

The design keeps the chain small by spending off chain. A 38 kB signature goes from the device to the host, an 89 kB proof goes from the host to the network, and 342 bytes stay.

The figures are for profile P1 and parts of shape $(2,2)$, with round error $2^{-132}$ throughout the tower. Times on a host are for one core of a Xeon Platinum 8375C at 2.9 GHz, from the prototype's benchmarks for [wallet proofs](../../code/systems/registry-specification/leaf_bench.out), [the tower](../../code/systems/registry-specification/block_bench.out) and [tiles](../../code/systems/registry-specification/tile_bench.out). A pair of values is for scale S and then scale L.

### On chain

| Item | Size |
| --- | --- |
| A part, without its headers and memo | 209 bytes; 273 with bridges, in 3 epochs out of 126 |
| Its two headers and its log | 133 bytes, plus any memo text |
| The transaction's expiry and counts, in the prototype's encoding | 12 bytes |
| The handshake blob and token that open a channel | 0.9, 1.3 or 1.7 kB with ML-KEM-512, -768 or -1024, plus the carrier's own part |
| Maps | 0.5 to 3.5 bytes per part, and 33 per cut |
| The block proof | 67 kB |
| What replaces it after pruning (rule C7) | 2.1 kB per block |

[A script](../../code/systems/registry-specification/sizes.py) adds these up from the formats. In a block of 910 payments, each takes 0.43 kB with its share of the block proof, and in a block of 75 it takes 1.25 kB.

### The wallet

The device's two signing passes [take](../../code/signing/ladder-hypertree-signatures/device/run.out) 249 million cycles on an emulated Cortex-M4, or 295 million with the fingerprint and padding. That is for each signature, of which a request needs one per account (rule D5), and the user waits for all of it after approving. Sending the 37.6 kB of the signature adds 13 to 38 s if QR codes carry 1 to 3 kB per second. Section J of [the signature's page](../signing/ladder-hypertree-signatures.md) has more on the device.

The table gives the cost of a wallet proof, with our signature and with the uncoded set of Section 3.

| | 640-call set | 849-call set |
| --- | --- | --- |
| Hash calls | 1,781 / 1,863 | 2,199 / 2,281 |
| Size | 89 kB | 88 kB |
| Proving | 0.22 / 0.23 s | 0.33 / 0.32 s |
| Verifying | 4.6 / 4.8 ms | 3.7 ms |

The 640-call set proves faster because its calls fit in a trace of $2^{11}$ blocks, one for each call, where the uncoded set needs $2^{12}$. Parts with four inputs take 0.33 / 0.39 s to prove and parts with eight take 0.84 / 0.85 s, in proofs of 86 to 91 kB.

A wallet must also fetch the paths that show its notes unspent. We [compute](../../code/systems/registry-specification/sizes.out) that at full load each lookup is a bucket of 4.5 to 6.4 kB on average at scale S, and of 5.3 to 16 kB at scale L. With tiles on time, a wallet that returns within two eras fetches at most 7 per note, one for each tile that a slot reads. One that stays online fetches one per note each epoch, or 103 per year. Decoys multiply both counts. With the 32 keys of rule W3, a wallet that stays online fetches about 3,300 buckets a year for up to 32 notes, or 19 / 21 MB at the mean size over an era's nodes.

Those are the lookups in the clear. Entries, identifiers, tags, bodies, memos, blobs and the paths of notes go by private fetch (Section 10), and Theorem 3 relies on it (assumption RET). We give no cost for PIR on these tables, and the prototype only counts such fetches. A wallet that downloads everything instead reads [0.86 / 430 GB](../../code/systems/registry-specification/sizes.out) a day at full load for the stream alone. The roots of all blocks add 13 MB a year in either case.

### Miners and validators

With all twelve wallet circuits in the registry, merging takes 88 ms per payment in a batch of 128. A merge of 16 wallet proofs takes 1.21 / 1.24 s and a merge of 8 such merges 1.8 to 1.9 s, and each gives a proof of 176 to 182 kB. The two wraps that make the block proof take 1.0 s. Checking the block proof takes 59 / 58 ms, and checking a merged stamp 57 to 66 ms. Deciding the accumulator costs more as the registry grows: with one wallet circuit in place of twelve, a check takes 27 to 39 ms. A covering stamp for 32 block proofs takes 8.8 s to make.

A third wrap, in place of one of the merge levels, shrinks the block proof from 67 kB to 52 kB, and the wraps then take 4.5 s. That variant has a terminal wrap of its own at level 10, and its covering stamps stay at 67 kB.

A validator must also hold the window of recent entries. At 100 / 50,000 transactions per second, Section 9 of [routed nullifiers](../sets/routed-nullifiers.md) computes its size as 5.9 GB / 2.9 TB with tiles on time, rising to 9.8 GB / 4.9 TB at the end of an era. At worst, at the same load, it is 17.9 GB / 9.0 TB.

Building every tile, as our rules and theorems have validators do, takes far more room: one era of entries, which is 0.37 TB / 186 TB. Tile certificates (rule C8) move that store to outside builders.

The prototype builds tiles at 13 million keys per second. Certifying a tile is far slower. In the fastest runs the shards take 56 µs per key, or [71 µs](../../code/systems/registry-specification/sizes.out) with the merges above them. A tile certificate occupies 67 kB and is checked in 81 ms. These rates come from a tile of 16 million keys in memory, and from a certificate for about a million keys, with two levels of merges.

At full load an era's tile has $7.7\cdot 10^9$ / $3.9\cdot 10^{12}$ keys. At the same rates, and without disk time, building it [takes](../../code/systems/registry-specification/sizes.out) 10 minutes / 85 hours of one core, and certifying it 6.4 days / 8.7 years. The challenges depend on the root, so proving starts only when the era's last epoch has closed. Once that is final, the 896 blocks of $\mathsf{lag}$ remain to meet (T4), and certifying in them takes about 8 / 4,100 cores.

### The prototype

[The prototype](../../code/systems/registry-specification/README.md) runs the design from the signing device to a simulated network. Its proof tags, fold, registry digest, trees and levels are those of Section 7 and of Section 1 of [the tower theorem](../recursion/tower-theorem.md), and [its tests](../../code/systems/registry-specification/payment/tests/tower.rs) compare them with the tables there. Elsewhere it follows the meaning of these rules, though not their exact bytes. [Forged witnesses](../../code/systems/registry-specification/payment/tests/forgeries.rs) and [altered blocks](../../code/systems/registry-specification/payment/tests/blocks.rs) are each refused, and accepted once the checks that stop them are deleted. Its device takes a request whole, and only the model in Section 8 follows the order of reading that rule D0 asks for.
