# Sealed address handles and a 25-byte scan record

A shielded payment needs two lookups. The payer must find the receiver's key, and the receiver must find its new *note*, the coin it has been paid, among everyone else's on chain. Neither lookup should reveal who is paying whom.

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, already does this without curves. At first contact the payer posts one ML-KEM ciphertext. Payments then carry tags derived from the shared key, and the receiver fetches them by private information retrieval (PIR), which hides from a server what is being read ([Chapter 9](../../09-delivery.md)). Here we ask how far the same flow can go without PIR, when servers merely store bytes.

Two things turn out to be small. An address can be a 32-byte *handle*, which leads to the full key through a directory that never sees that key. And a wallet can detect its notes, read their values and build their Merkle paths within a block from 25 bytes per output. The price is a download that grows with everyone's traffic, and wallets that must remember keys and counters.

## One hash locates, decrypts and authenticates an address

Suppose that Bob wants to be paid by Alice. His address contains an ML-KEM key of 800 to 1,568 bytes, so he leaves it in a directory. He first adds a secret random string $s$, and calls the result the *body*. The handle is its hash, $\eta=H(\mathrm{body})$. Two further hashes of $\eta$ give a location and a one-time pad. Bob seals the body with the pad, stores this *entry* at the location, and gives Alice $\eta$.

Alice computes the location, fetches the entry, removes the pad, and checks that what she finds hashes to $\eta$. The directory has seen a random-looking string at a random-looking location. It can withhold the entry, but can neither read it nor substitute another.

Alice now opens a *channel* to Bob, by establishing a key $K$ with him. She can simply hash $s$. Or she can encapsulate to his KEM key and send him the ciphertext in a *handshake*, which also shows that she knows $s$. The handshake can travel in two ways, so there are three modes.

| Mode | Handshake | Someone else who learns the handle | Bob can recover from seed and chain |
|-|-|-|-|
| P | None | Can find and read the payments | Yes |
| M | In a mailbox, off chain | Can find the handshake, but does not learn $K$ | No |
| C | On chain | Can find the handshake, but does not learn $K$ | Yes |

Bob can be offline in all three. Only mode C both allows recovery and sends [no raw shared secret off chain](../../goals.md#r38).

The tag, the encrypted value and the commitment's randomness in each payment are derived from $K$, and look random to anyone without it. So the receiver's anonymity follows from the secrecy of keys, and the KEM needs no anonymity property of its own. If Bob gave the handle to Alice alone and it stayed secret, even a handshake that rides with the first payment does not tell the directory which entry it belongs to. Its ciphertext is under a public key that nobody else has seen.

## One record detects, decrypts and witnesses a note

For each payment, Alice derives a 64-bit *tag* and a one-time key from $K$ and a counter. The key encrypts the value and supplies the randomness of the note's commitment. Validators sort a block's outputs by tag and build a Merkle tree over them.

Take a block of 15,000 outputs, which is 75 seconds' worth at 100 transactions per second, with two outputs each. For every output, Bob downloads a *record* with three fields.

| Field | Bytes |
|-|-|
| The *prefix*: the first 20 bits of the tag | about 1 |
| The encrypted value | 8 |
| The *fingerprint*: the output's leaf hash in the tree | 16 |

The prefixes cost so little because they are sorted, and neighbors share most of their leading bits. Bob knows which tags to expect next. When a prefix matches, he decrypts the value, rebuilds the output and hashes it as a leaf. If he gets the fingerprint, the note is really in the block. So he never downloads the commitment, and the value needs no MAC. Since he has all the fingerprints, he can also compute the note's path without telling a server which leaf interests him.

Sixteen bytes would be too few in an ordinary Merkle tree. An attacker could find two outputs with the same hash in about $2^{64}$ classical steps, pay for the cheap one and spend the other. We therefore hash each leaf and node together with its position and a *salt*, which is a full-width hash of all the block's outputs. Now the search cannot begin until the outputs are fixed, and changing any of them throws the work away. What remains is a second-preimage search against one target at a time. That takes about $2^{128}$ classical queries, or about $2^{64}$ sequential quantum queries by Grover's algorithm. Without the salt, a 32-byte leaf hash would make the record 41 bytes.

## What we prove, and what it costs

We assume a PRF and an IND-CCA KEM, and treat every hash as a random oracle that the attacker may query classically or in superposition. We also assume that the handle reaches the payer unaltered, that requests to servers use an anonymous transport, that wallets see authentic block headers, and that blocks at some fixed depth are *final*, never to be reverted.

**Channels are private and unforgeable** (Theorem 1 and Corollary 1). This holds against an outsider, and in modes M and C against someone who knows the handle but not the decapsulation key. Such a person can still find the handshake, and so any payment in the same transaction. Which secrets the attacker learns is fixed in advance.

**The short tree is binding** (Theorem 2). This protects *supply integrity*, the guarantee that no value is created, since a false path would create money. The spend circuit has to compute the tree's hash, so supply integrity needs the same property as an assumption about the concrete hash.

**The scan is sound and complete** (Theorem 3). Barring a forgery in the tree or a hash collision, it credits only notes that are on chain. It finds every note that a payer who follows the rules gets into a final block, provided that the handshake, if any, is accepted in time. Both hold even against an attacker who knows $K$.

**A public locator links** (Theorem 5, one of three barriers in Section E). Suppose that a public function sorts ciphertexts into cells, and that each receiver reliably finds its own in a few fixed cells that others rarely use. Then anyone who holds an address can recognize the ciphertexts sent to it.

At 100 transactions per second, we compute that the records come to 432 MB per day, with two outputs per transaction. If two spends must also look like outputs, that becomes 864 MB, or 1.08 GB with an extra note for the fee. A handshake in mode C is the KEM ciphertext plus 64 bytes, so 0.8 to 1.6 kB across the ML-KEM sets. If 1% of transactions are first contacts, handshakes add 0.07 to 0.14 GB per day. The records do not say which notes are spent, and they carry no memos. Without PIR, a wallet would download another 2.5 GB per day to learn what is spent, and 9.1 GB if every transaction had two 512-byte memos. Section F derives these figures.

So the design keeps Tachyon's [fresh addresses and tags](../../goals.md#r20), but gives up [finding payments without a scan](../../goals.md#r28), and spam on chain costs every wallet. Observers still see that a first contact happened and how long a memo is, and servers see the requests for entries, mailboxes and memos. Nor are the wallets [stateless](../../goals.md#r39): one that is cloned or rolled back repeats its tags on chain.

## Related work

The closest design after Tachyon's is the Starknet protocol of [Goldberg et al.](https://eprint.iacr.org/2026/474), who open a channel in a step of its own and prove that the receiver discovers every note. They spare the receiver a scan by revealing its address when a channel opens. [Bellare, Boldyreva and O'Neill](https://eprint.iacr.org/2006/186) and [Aronesty et al.](https://eprint.iacr.org/2022/071) study that tension between fast search and privacy in searchable encryption. ZIP 307 gives Zcash's light wallets compact blocks to scan, and [Liu and Tromer](https://eprint.iacr.org/2021/1256) hand the scan to an untrusted server.

Tor's onion services keep encrypted entries in untrusted directories, where the address likewise gives both the location and the key, and [Eaton, Sasy and Goldberg](https://eprint.iacr.org/2022/407) show what those directories still learn. [Alwen, Janneck, Kiltz and Lipp](https://eprint.iacr.org/2023/1480) analyze the modes of HPKE in which a pre-shared key authenticates the sender, as $s$ does here. [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/492) and [Fregly, Harvey, Kaliski and Sheth](https://eprint.iacr.org/2022/1730) sign many messages with Merkle trees of short, tweaked hashes, and [Ding et al.](https://eprint.iacr.org/2019/649) compress blocks with short, salted ones.

## A. The setting

**Hashes.** We use a digest length $n$ and a short-hash length $\tau$. They are $(n,\tau)=(256,128)$ in [profile P1](../../conventions.md#security-bounds) and $(384,256)$ in P2, which aim at about $2^{64}$ and $2^{128}$ quantum queries. In both, $n-\tau=128$. Byte counts are for P1.

The delivery hash $H(\mathsf{label},x_1,\ldots)$ is a random oracle. It encodes its arguments injectively and returns as many bits as the context needs, $n$ by default. Two more random oracles build the block tree: $\Sigma$, with $n$ output bits, makes the salt, and $\mathsf{Nd}$, with $\tau$, hashes leaves and nodes. We write $`[x]_u`$ for the first $u$ bits of $x$.

**The KEM** $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ has deterministic decapsulation, ciphertexts of a fixed length of $`\ell<2^{20}`$ bits, shared keys of $\kappa=256$ bits, and internal hashes independent of $H$. We assume neither anonymity nor robustness, and describe it by three numbers.

- $`\varepsilon_{\mathrm{cca}}`$ is the IND-CCA advantage against it, taken as a difference of acceptance probabilities.
- $\delta$ bounds the probability, over key generation and one encapsulation, that decapsulation fails to return the encapsulated key.
- $`\varepsilon_{\mathrm{col}}`$ bounds the probability that two encapsulations under one generated key give the same ciphertext. By Jensen's inequality it also bounds this for two independently generated keys.

**The core** is the rest of the shielded protocol. It supplies an $n$-bit payment key $\mathrm{pk}$, fresh for each address, and an $n$-bit commitment $\mathsf{Com}(r,\mathrm{pk},v)=\mathsf{Adj}(\mathsf{Cm}(r,\mathrm{pk},v))$ to a value $`v<2^{51}`$ with randomness $r$. Here $\mathsf{Cm}$ is a random oracle, and the outer map $\mathsf{Adj}$ is either another one or the identity. The core must guarantee two things.

1. If some output has the commitment $c=\mathsf{Com}(r,\mathrm{pk},v)$, then the owner of $\mathrm{pk}$ can spend exactly $v$, once, given $(r,v)$ and a path.
2. Notes that the scan accepts with different commitments have different *nullifiers*, the values that mark them as spent. This follows from collision resistance if nullifiers hash the note's randomness and all of that randomness is hashed from $r$. The reason is that $r$ will be a hash of values that fix $v$ and $\mathrm{pk}$.

We ask nothing about equal commitments at different positions. A wallet credits each $c$ once, so it is not fooled by [two notes of which only one can be spent](../../goals.md#r11). We treat one asset, and leave out fees and issuance. A core that deducts a fee from an output, or issues a public amount, must give such outputs a different $c$, and the scan then refuses them.

**The chain.** A block is *final* once it is buried to a depth that all parties fix. Blocks are grouped by height into *epochs* of 4,096, or 3.6 days. So a height fixes its epoch $`e_0<2^{20}`$, and consecutive blocks have equal or consecutive epochs. The *tip epoch* $\theta$ is that of the last final block.

Each output carries its commitment $c$, a signed 16-byte *header* that holds the tag and the encrypted value, and the epoch $e$ of its transaction's signed expiry height. Consensus enforces $e\ge e_0$. A transaction may also carry handshakes, and those of a block form its *handshake list*.

**What this asks of consensus.** Consensus sorts outputs by header and the spend circuit reads the header, so the core is no longer [blind to the payment protocol](../../goals.md#r22). Validators build [an accumulator over the whole block](../../goals.md#r33), which Tachyon avoids, and any change to a block template's outputs changes the salt and the whole tree.

If only outputs carry headers, [spends and outputs no longer look alike](../../goals.md#r14). This can be mended by giving a header and a record to every *action*, that is, every spend or output. A spend's header is uniform. In Tachyon each action publishes two values, its *tachygrams*, so $c$ becomes a digest of the pair, which the receiver recomputes from the opening. A transaction with two spends and two outputs then has four records, or five with a *fee note*, an extra note from which the fee is deducted. We leave open what the fifth should contain.

## B. The construction

Three constants shape the scan. The *gap* $g=4$ is how far a payer's counter may run ahead of its final notes. The *reach* $W=1$ is how many epochs ahead a transaction expires. The *retention* $\Delta$ is the number of recent blocks whose records a wallet keeps.

### B.1 Handles and handshakes

**Issue.** The receiver derives each address from its seed and a small index, so that a restored wallet can list every address it might have issued. While the tip epoch is $a$, it uses the indices $x=(a,j)$ with $`j<J=1024`$, each once. It computes $(s,\rho)=\mathrm{PRF}(\mathrm{seed},x)$ with $`s\in\{0,1\}^n`$, and the KEM keys $(\mathrm{ek},\mathrm{dk})=\mathrm{Gen}(\rho)$. The core derives the payment key $\mathrm{pk}$ from $x$ and a second, independent seed, without calling $H$. Recovery needs both seeds, and wherever we speak of recovery, "the seed" means this pair. A wallet that expands both seeds from one master seed adds the advantage against that expansion to our bounds.

The number $j$ fixes the mode, a *deadline* $D$ and an *idle life* $\Lambda$. A channel will close at epoch $D$, or $\Lambda$ epochs after its last note if that is later. Four indices are *self handles*, which are used for change and never released. They have mode P, $D=a+2$ and $\Lambda=0$. All others have $D=a+32$ and $\Lambda=128$, and four of those have mode P. The 6-byte string $\mathrm{meta}$ holds a format number, the mode, $a$ and $\Lambda$, which determine $D$. The receiver sets

```math
\mathrm{body}=(\mathrm{meta},\mathrm{pk},s,\mathrm{ek}),\qquad\eta=H(\mathsf{cap},\mathrm{body}),
```

```math
\mathrm{loc}=H(\mathsf{loc},\eta),\qquad\mathrm{ent}=\mathrm{body}\oplus H(\mathsf{dir},\eta),\qquad\mathrm{box}=[H(\mathsf{box},s)]_{128},
```

leaving out $\mathrm{ek}$ in mode P. It stores $\mathrm{ent}$ at $\mathrm{loc}$, and will recognize its handshakes by $\mathrm{box}$. Writes are not authenticated, so a directory returns everything that was posted at $\mathrm{loc}$.

**Open.** The payer decrypts $\mathrm{ent}$, and rejects it unless $H(\mathsf{cap},\mathrm{body})=\eta$ and $`a\le\theta<D-W`$. In mode P the channel key is $K=H(\mathsf{keyP},s)$, so the handle serves one payer. In modes M and C the payer draws a nonce $`\nu\in\{0,1\}^n`$ and $(\bar{c},\bar{k})\gets\mathrm{Enc}(\mathrm{ek})$, and sets

```math
K=H(\mathsf{key},\mathrm{pk},\nu,\bar{c},\bar{k}),\qquad\mathrm{conf}=[H(\mathsf{conf},s,K,\nu,\bar{c},\beta)]_{\tau}.
```

The handshake is $\mathrm{blob}=(\mathrm{box},\nu,\bar{c},\beta,\mathrm{conf})$. In mode M, $\beta$ is the 4-byte height that follows the last final block, and in mode C it is empty. The $s$ in $\mathrm{conf}$ lets only holders of the handle open a channel. The $\mathrm{pk}$ in $K$ ties the channel to one address, and nothing sent under $K$ may change $\mathrm{pk}$.

**Accept.** The receiver checks $\mathrm{box}$, checks that $\beta$ has the length that the handle's mode fixes, and decapsulates $\bar{c}$, rejecting on failure. It recomputes $K$, and returns it if $\mathrm{conf}$ matches.

**The start block** is where the receiver begins to look for the channel's notes.

- In mode P it is the first block of epoch $a$.
- In mode M the handshake goes to off-chain mailboxes, and the start block is $\beta$.
- In mode C the handshake goes on chain, in a transaction of expiry epoch $`\theta+W<D`$. It is either *inline* with the first payment, or *detached* in a carrier transaction that pays nobody else. The start block is the first final block with epoch in $[a,D)$ that holds a handshake which Accept maps to $K$.

### B.2 Keys and notes

Within a channel, a note is named by a pair $(e,m)$: its expiry epoch, and a counter that starts from 0 for each $e$. Each pair gets a note key and a tag. They come from two copies of one key schedule, a binary tree over the epochs with a hash chain over the counters at each leaf.

Let $\mathrm{cid}=H(\mathsf{cid},K)$. For $`\xi\in\{\mathsf{view},\mathsf{det}\}`$, the tree has depth 20 and the nodes

```math
T_{0,0}^{\xi}=H(\xi,K),\qquad T_{d,y}^{\xi}=H(\mathsf{node},\mathrm{cid},\xi,d,y,T_{d-1,\lfloor y/2\rfloor}^{\xi}).
```

The leaf for epoch $e$ starts the chain

```math
z_0=H(\mathsf{ch0},\mathrm{cid},\xi,e,T_{20,e}^{\xi}),\qquad(o_{e,m}^{\xi},z_{m+1})=H(\mathsf{ch},\mathrm{cid},\xi,e,m,z_m)\in\{0,1\}^{2n}.
```

The note key is $`k_{e,m}=o_{e,m}^{\mathsf{view}}`$, and the tag is $`t_{e,m}=[o_{e,m}^{\mathsf{det}}]_{64}`$.

Values are encrypted by a permutation $F_k$ of 64 bits. It is the four-round Feistel network $(X_0,X_1)\mapsto(X_4,X_5)$ on 32-bit halves, with $`X_{b+1}=X_{b-1}\oplus[H(\mathsf{f},k,b,X_b)]_{32}`$ for $b=1,\ldots,4$.

**Note** takes a pair $(e,m)$, a value $v$, a memo class $`\chi\in\{0,1,2,3\}`$, a memo $\mu$ and associated data $\mathrm{ad}$. The class fixes the memo's padded length, and class 0 means that there is none. With $`k=k_{e,m}`$, the header and commitment are

```math
w=F_k(v\,\Vert\,\chi\,\Vert\,0^{11}),\qquad\mathrm{hdr}=(t_{e,m},w),\qquad r=H(\mathsf{rcm},k,\mathrm{hdr}),\qquad c=\mathsf{Com}(r,\mathrm{pk},v),
```

and the memo is sent as

```math
\mathrm{mac}=[H(\mathsf{mac},k,c,\mathrm{ad},\mu)]_{\tau},\qquad\mathrm{ct}=\mu\oplus H(\mathsf{pad},k,\mathrm{mac}).
```

Dummy outputs carry uniform headers.

**Try** tests whether a record is the note $(e,m)$. Its input is $(e,m,u,p,w,\sigma,i,f)$, where the record $(p,w,f)$ has a prefix $p$ of $u\le 64$ bits and stands at position $i$ in a block with salt $\sigma$. Try rejects if $`p\ne[t_{e,m}]_u`$, or if the last 11 bits of $F_k^{-1}(w)$ are not zero. Otherwise it parses $v$ and $\chi$, and computes $\mathrm{hdr}$, $r$ and $c$ as above. It returns $(v,\chi,\mathrm{hdr},r,c)$ if $\mathsf{Nd}(\sigma,0,i,c\Vert e\Vert\mathrm{hdr})=f$, and rejects if not.

**Memo** takes $(e,m,c,\mathrm{ad},\mathrm{ct},\mathrm{mac})$, computes $\mu=\mathrm{ct}\oplus H(\mathsf{pad},k,\mathrm{mac})$, and returns it if the MAC verifies.

**The payer's rule.** The receiver watches only a few pairs at a time, and the payer must stay among them. It always sets a transaction's expiry to the last block of epoch $e=\theta+W$. So the public $e$ depends only on the time of signing, and the transaction stays valid for at least one epoch less the finality depth, which lets it [cross an epoch boundary](../../goals.md#r25). For $m$ the payer takes the least counter that it has not used with $e$.

Call a note *final* when a final block contains the payer's transaction for it. The payer sends only if all three of these conditions hold:

1. $`e<D`$, or $`e<e'+\Lambda`$ for a note $(e',m')$ of its own that it knows to be final;
2. $`m<g`$, or $m\le m'+g$ for such a note $(e,m')$ with the same $e$;
3. in mode C, the note is in the handshake's transaction, or that transaction is final.

A party that loses count has only to wait for the next epoch. Suppose that a payer keeps $K$, but finds at tip epoch $\theta_0$ that its counters are gone. It sends again only when $\theta>\theta_0$. Its earlier notes had $e\le\theta_0+W$ and its later ones have $e>\theta_0+W$, so no pair is used twice. In the same way, a receiver restored at $\theta_0$ issues only indices with $a>\theta_0$.

### B.3 The block tree and the scan

**The block tree.** A block has $B$ outputs, up to a limit set by consensus. They are sorted by $(t,c)$, and the one at position $i$ is written $`y_i=c_i\Vert e_i\Vert\mathrm{hdr}_i`$, which takes 51 bytes. The salt is

```math
\sigma=\Sigma(\mathcal{D}),\qquad\text{where }\mathcal{D}=(\mathrm{height},y_0,\ldots,y_{B-1}).
```

The tree has four children to a node, and depth $d=\lceil\log_4B\rceil$. Position $(l,i)$ at level $l\le d$ is *present* if $`i\,4^l<B`$, and an absent position has the value $0^{\tau}$. The *canonical input* at a present position is $y_i$ for $l=0$, and otherwise the concatenation of the values at $(l-1,4i),\ldots,(l-1,4i+3)$. The position's value is $\mathsf{Nd}(\sigma,l,i,\cdot)$ of that input. The fingerprint $f_i$ is the value at $(0,i)$, and the root is the value at $(d,0)$.

Validators compute this tree outside any circuit, and the triple $(\sigma,\mathrm{root},B)$ enters the core's *history tree* over all blocks, whose hashes have full width. A path for $(i,y)$ must have $`i<B`$ and exactly $d$ triples of siblings. For $B=0$ we set $d=0$, and no path is accepted.

**The stream** of a block is $(\mathrm{height},e_0,\sigma,B)$ followed by the records $`([t_i]_u,w_i,f_i)`$, where $u=\lceil\log_2B\rceil+6$. The sorted prefixes are in Elias–Fano code, which writes out the six low bits of each and gives the increments of the rest in unary. The block header holds an $n$-bit digest of the stream and of the handshake list, made by a further random oracle. Validators and wallets check both against it.

**Scan** takes a channel's $(K,\mathrm{pk},D,\Lambda)$ and the streams from a start block on. It mirrors the payer's rule. In a block of epoch $e_0$, a pair $(e,m)$ is *open* if all of these hold:

- $e_0\le e\le e_0+W$;
- $`e<D`$, or $`e<e'+\Lambda`$ for a pair $(e',m')$ accepted in an earlier block;
- $`m<g`$, or $m\le m'+g$ for a pair $(e,m')$ accepted in an earlier block.

A new channel thus has at most eight open pairs, four counters in each of two epochs. Scan runs Try on each open pair and each record, and computes the path of an accepted note from the $f_i$. A channel with no open pair in some block has none later, and is dropped. A wallet credits only what Scan accepts, and each commitment $c$ once.

**Sync** runs the scans. The wallet keeps the height $\zeta$ of the last block that it has processed, and the last $\Delta$ streams. Each sync has two steps.

1. The wallet polls the mailboxes of its mode-M handles, and runs Accept on what it finds. It takes a new key, or a smaller $\beta$ for a known key, exactly when $\beta>\zeta-\Delta$ and the height $\beta$ has epoch in $[a,D)$. It then scans the kept streams afresh from $\beta$, or waits for block $\beta$ if $\beta>\zeta$. If it ignored a smaller $\beta$, a holder of $K$ and $s$ could post a late $\beta$ first and hide the channel's notes.
2. It downloads the handshake list and the stream of each new final block, in order. It runs Accept on the handshakes that bear the $\mathrm{box}$ of one of its mode-C handles, if the block's epoch lies in that handle's $[a,D)$, and Scan for all channels.

No scan begins before its channel's start block. For a handle of mode P or C, the wallet also ignores the blocks that it had already processed when it issued the handle.

## C. Channels are private and unforgeable

We compare the real protocol with an ideal one, in which a channel's headers, commitment randomness and encrypted memos are uniform strings, and the receiver accepts on that channel only what the payer sent. An adversary that cannot tell the two apart can neither read such a channel nor forge on it.

### The game

The adversary $A$ declares in advance at most $N$ handles $h$, and at most $N$ honest channels $j$, each on one handle. For each handle it chooses the name of a seed, a distinct index, $`\mathrm{meta}_h`$, $`\mathrm{pk}_h`$ and one of three kinds. The keys $`\mathrm{pk}_h`$ and the input of $A$ are independent of $H$ and of the PRF seeds, but may depend arbitrarily on $\mathsf{Cm}$, $\mathsf{Adj}$, $\mathsf{Nd}$ and $\Sigma$. The challenger runs every Issue, and every Open as far as $K$. What $A$ then learns depends on the kind.

- For a *secret* handle, $A$ is an outsider who watches the directory, the mailboxes and the chain. It gets $\mathrm{loc}$, $\mathrm{ent}$, $\mathrm{box}$ and each channel's $(\nu,\bar{c})$.
- For a *known* handle, $A$ has what another payer would have. It gets $s$, $\mathrm{ek}$ and each channel's $(\nu,\bar{c})$, but not $\rho$. Since it can compute and check $\mathrm{box}$ itself, handshakes are exchanged without that field.
- For an *exposed* handle, $A$ gets $s$ and $\rho$. Such a handle has no honest channel.

A mode-P handle is secret or exposed, and has at most one channel. The kind belongs to the handle, so one malicious payer makes a shared handle known for all its payers. And against an adversary that records traffic, a handle is secret only if it traveled confidentially. The kinds are fixed at the start, but $A$ may declare many handles and choose adaptively which to use.

**The real world.** If the receiver would not recompute the payer's key from some honest $(\nu,\bar{c})$, the game ends with output 1. Otherwise $A$ makes classical queries to the following oracles, choosing all their arguments, and outputs a bit.

- Post, once for each channel of mode M or C, takes $\beta$ (4 bytes in mode M, empty in mode C) and returns $\mathrm{conf}$. This completes the channel's *posted handshake*.
- Accept runs at a secret or known handle of mode M or C. A query is a *repeat* if it has the $(\nu,\bar{c})$ of an honest channel of that handle, and then Accept returns only its verdict. Otherwise it returns the key or a rejection, so the channels that $A$ opens itself need no further oracle.
- Send runs Note on channel $j$, at most once for each *triple* $(j,e,m)$, and returns $(\mathrm{hdr},r,\mathrm{ct},\mathrm{mac})$.
- Try and Memo run on channel $j$.

**The ideal world.** All $s$ and $\rho$ are uniform, and each $(\nu,\bar{c})$ is made as in Open. For a secret handle, $\mathrm{loc}$, $\mathrm{ent}$ and $\mathrm{box}$ are uniform, and only the ciphertexts $\bar{c}$ depend on $\rho$.

- Post returns a uniform string.
- Accept accepts the posted handshakes. At a secret handle it rejects all others. At a known handle it rejects any other that has the ciphertext of an honest channel of that handle, and is real on the rest.
- Send returns fresh uniform $t$, $w$, $r$, $\mathrm{ct}$ and $\mathrm{mac}$. It stores them with $v$, $\chi$, $\mu$, $\mathrm{ad}$ and $c=\mathsf{Com}(r,\mathrm{pk},v)$.
- Try accepts exactly when a Send is stored at its triple with the same $w$, with $`p=[t]_u`$, and with $\mathsf{Nd}(\sigma,0,i,c\Vert e\Vert\mathrm{hdr})=f$. Memo accepts exactly the stored $(c,\mathrm{ad},\mathrm{ct},\mathrm{mac})$. Both return the stored values.

A wallet runs Try on a great many records, nearly all of which fail the prefix test. So we count a Try query by its probability of passing that test. Its *weight* is $2^{-u}$ if no Send at its triple precedes it, 1 if one does and $`p=[t]_u`$, and 0 otherwise.

The bound also needs the cost of hiding a secret that one hash query finds with probability $p$. Against $q$ queries this will be $\Omega(q,p)$, defined as $qp$ for classical queries and $2q\sqrt{p}$ for quantum ones.

**Theorem 1 (secrecy and unforgeability).** Let $A$ make $q$ classical or quantum queries to $H$, and query $\mathsf{Cm}$, $\mathsf{Adj}$ and $\mathsf{Nd}$ freely. Let it make $q_A$ queries to Accept, $q_M$ queries to Memo, and Try queries whose total weight in the ideal world has mean at most $q_T$. Let its Send, Try and Memo queries name at most $Y$ distinct triples. Then the probabilities of output 1 in the two worlds, taken also over the random oracles, differ by at most

```math
\begin{aligned}\varepsilon_1={}&\varepsilon_{\mathrm{prf}}+N(\varepsilon_{\mathrm{cca}}+\delta)+N^2\varepsilon_{\mathrm{col}}+(5N^2+Y^2)/2^{n+1}\\&+\Omega(q+2q_A,\,2N/2^n+2^{-\kappa})+\Omega(q,\,Y/2^n)\\&+(2q_A+2q_T+q_M)/2^{\tau}+2^{-800},\end{aligned}
```

where $`\varepsilon_{\mathrm{prf}}`$ is the multi-user PRF advantage. Both it and $`\varepsilon_{\mathrm{cca}}`$ are taken against reductions that run $A$ and the challenger once and query the same random oracles. If every handle has mode P, no KEM is run, and the terms in $`\varepsilon_{\mathrm{cca}}`$, $\delta$, $`\varepsilon_{\mathrm{col}}`$ and $2^{-\kappa}$ vanish.

The first line of the bound covers the PRF, the KEM and accidental collisions. The second covers offline search, for a secret of a handle or channel and then for a note key. The third covers forgery. Only there does the short length $\tau$ appear, and it meets only online queries, which an honest wallet must process. Section F puts in numbers.

### Three lemmas

The proof gives $A$ a copy of $H$ that has been resampled wherever the input contains a secret. The first lemma says that $A$ notices only by querying such an input.

**Lemma 1 (reprogramming).** Let a set $S$, functions $G$ and $G'$, and a string $z$ have any joint distribution with $G=G'$ outside $S$. Let $M$ make at most $q$ oracle queries. Suppose that measuring any one query of $M^{G'}(z)$ gives a point of $S$ with probability at most $p$. Then the acceptance probabilities of $M^G(z)$ and $M^{G'}(z)$ differ by at most $\Omega(q,p)$.

*Proof.* Classically, the two runs agree until a query lands in $S$, which has probability at most $qp$. The quantum case is the one-way-to-hiding theorem, Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). ∎

Most of our secrets are themselves hash values, so the set $S$ will depend on $G$. That does no harm, as long as $S$ contains every point that was read in computing it.

**Lemma 2 (independence).** Let $G$ be uniform and independent of the randomness $\omega$. Let $S$ be computed from $\omega$ by reading $G$ only at points of $S$. Let $G'$ equal $G$ outside $S$, and be fresh and uniform on $S$. Then $G'$ is uniform and independent of $`(\omega,S,G|_S)`$.

*Proof.* Fix $\omega$ and a possible value $(S_0,\gamma_0)$ of $`(S,G|_S)`$. Any $G$ with $`G|_{S_0}=\gamma_0`$ makes the computation read the same points and values, so the event $`(S,G|_S)=(S_0,\gamma_0)`$ is just the event $`G|_{S_0}=\gamma_0`$. Given this event, $G$ is uniform outside $S_0$, and $G'$ is fresh on $S_0$. ∎

To forge, $A$ will have to guess a short hash of a value that it knows nothing about. It controls the other inputs, and may have studied the hash at length to choose them. The third lemma says that no choice does more than double its odds.

**Lemma 3 (spread).** Let $\mathsf{Cm}$, $\mathsf{Adj}$, $\mathsf{Nd}$ and $G'$ be independent uniform functions, except that $\mathsf{Adj}$ may be the identity. Both of the following hold, except with probabilities that sum to at most $2^{-800}$.

(a) For all $\mathrm{pk},v,\sigma,i,e,\mathrm{hdr},f$, a uniform $r$ gives $\mathsf{Nd}(\sigma,0,i,\mathsf{Com}(r,\mathrm{pk},v)\Vert e\Vert\mathrm{hdr})=f$ with probability at most $2^{1-\tau}$.

(b) For all $s,\nu,\bar{c},\beta,f$, a uniform $K$ gives $`[G'(\mathsf{conf},s,K,\nu,\bar{c},\beta)]_{\tau}=f`$ with probability at most $2^{1-\tau}$.

*Proof.* We first show that no commitment has many openings $r$. A uniform map on $n$ bits has a point with 256 or more preimages with probability at most

```math
2^n\binom{2^n}{256}2^{-256n}\le\frac{2^n}{256!}<2^{n-1683}.
```

A union bound over $\mathsf{Adj}$ and the $2^{n+51}$ maps $\mathsf{Cm}(\cdot,\mathrm{pk},v)$ gives less than $2^{-860}$. Outside this event, fix the parameters of (a). Each $c$ has fewer than $2^8$ preimages under $\mathsf{Adj}$, and each of those fewer than $2^8$ under $\mathsf{Cm}$. So $c$ has $a_c\le 2^{16}$ preimages $r$, and $\sum_c a_c=2^n$. The number of $r$ that lead to $f$ is $\sum_c a_cZ_c$, where the $Z_c$ are independent bits of mean $2^{-\tau}$. So its mean is $2^{n-\tau}=2^{128}$. Divide by $2^{16}$ and apply the Chernoff bound for variables in $[0,1]$: the sum reaches twice its mean with probability at most $\exp(-2^{112}/3)$. This easily survives a union bound over the parameters, which take fewer than $2^{2000+\ell}$ values. Part (b) is the case $a_c=1$. ∎

### The proof of Theorem 1

*Proof.* We replace the secrets by uniform strings in the order in which they are derived. Games 1 to 3 deal with the PRF and the KEM, Games 4 and 5 with handles and channel keys, and Games 6 and 7 with single notes. Write $H_2$ for the restriction of $H$ to the labels $\mathsf{f}$, $\mathsf{rcm}$, $\mathsf{mac}$ and $\mathsf{pad}$, which take a note key, and $H_1$ for the rest. The two are independent. Reductions forward the oracle queries. Section K6 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md) prices one that has to simulate $H$ itself.

Three of the games introduce a collision event, which is decided before $A$ starts. From that game on, the challenger *halts* with output 0 if the event occurs. Introducing a halt can only lower the probability of output 1, and removing it at the end can only raise it, each time by at most the bound on the event. So each event is paid for once.

*Game 1 (the PRF).* Replace the PRF's outputs by uniform strings. This costs $`\varepsilon_{\mathrm{prf}}`$.

*Game 2 (honest ciphertexts are not decapsulated).* Drop the initial check, and give the receiver the payer's key. Primes will mark the fields of an Accept query. On a repeat for channel $j$, check the length of $\beta'$, check $\mathrm{box}$ if the handle is secret, and compare $\mathrm{conf}'$ with $`[H(\mathsf{conf},s_h,K_j,\nu_j,\bar{c}_j,\beta')]_{\tau}`$. Call any other query a *hit* if $\bar{c}'$ is the ciphertext of an honest channel of the handle. On a hit, use that channel's stored $\bar{k}$ in place of decapsulating. Decapsulation is deterministic, so nothing changes unless an honest encapsulation decapsulates wrongly. This costs $N\delta$.

*Game 3 (the KEM).* Halt if two honest channels share $\bar{c}$, which costs $`N^2\varepsilon_{\mathrm{col}}`$. Then replace the stored $\bar{k}$ of each channel of mode M or C by a uniform $`k_j^{*}`$, one channel at a time. The reduction plants its key and challenge at channel $j$, and makes the other encapsulations itself. It answers hits from its table, and sends every other $\bar{c}'$ for that handle to its decapsulation oracle, so it never needs that handle's $\rho$. This costs $`N\varepsilon_{\mathrm{cca}}`$.

*Game 4 (hiding the secrets of handles and channels).* Write $G$ for $H_1$. Halt if two values coincide within one of five families: the $s_h$, the $\nu_j$, the $\eta_h$ of secret handles, the $K_j$, and the $`\mathrm{cid}_j`$. Sampled in that order, each is a uniform string or a value of $G$ at a new point, as long as there has been no earlier coincidence. So this halt costs $5N^2/2^{n+1}$. Let $S$ consist of the following points.

| Label | Argument |
|-|-|
| $\mathsf{cap}$, $\mathsf{box}$, $\mathsf{conf}$, $\mathsf{keyP}$ | $s=s_h$, for a secret handle $h$ |
| $\mathsf{loc}$, $\mathsf{dir}$ | $\eta=\eta_h$, for a secret handle $h$ |
| $\mathsf{key}$ | $`(\bar{c},\bar{k})=(\bar{c}_j,k_j^{*})`$ |
| $\mathsf{conf}$, $\mathsf{cid}$, $\mathsf{view}$, $\mathsf{det}$ | $K=K_j$ |
| $\mathsf{node}$, $\mathsf{ch0}$, $\mathsf{ch}$ | $`\mathrm{cid}=\mathrm{cid}_j`$ |

Each of these $\eta_h$, $K_j$ and $`\mathrm{cid}_j`$ is a value of $G$ on $S$, so Lemma 2 applies. Let $G'$ be as there.

The challenger calls $G$ too, and we split its calls by their role, which needs no test on secrets. Two kinds are *public*. One is the $\mathsf{key}$ call of an Accept query that is neither a repeat nor a hit. The other is the $\mathsf{conf}$ call on the recomputed key $K'$, when an Accept query at a known handle is not a repeat. There are at most $2q_A$ of these. After Game 2 the challenger needs no call for an exposed handle, and no $\mathsf{cap}$, $\mathsf{loc}$, $\mathsf{dir}$ or $\mathsf{box}$ call for a known one. All its remaining calls are *private*, and lie in $S$.

In Game 4 the private calls use $G$, while $A$ and the public calls use $G'$. By Lemma 2, $G'$ is a uniform function, independent of all the private values. We apply Lemma 1 to $A$ together with the challenger, with $q+2q_A$ queries, putting $`G|_S`$, $H_2$ and all the randomness in $z$. It remains to bound $p$.

To do so, we rewrite the game so that it never touches the secrets. Give each private call a *name*. This consists of its label, its handle or channel (the handle, for $\mathsf{conf}$), and its arguments other than $s$, $\eta$, $K$, $\mathrm{cid}$, $`k^{*}`$, tree nodes and chain states. If the challenger has not halted, different names are different points: the handle is fixed by $s$ or $\eta$, the channel by $\bar{c}$, $K$ or $\mathrm{cid}$, and the position in the key schedule is an argument. Equal names are also equal points, since for $\mathsf{conf}$ the handle and $(\nu,\bar{c})$ fix the key. So unless there is a coincidence, Game 4 has the same distribution as the *named game*, which answers private calls by a uniform function $P$ of the name and does not halt for the five families.

In the named game, consider everything on which $A$ and the public calls depend.

- The strings $`k_j^{*}`$ and $`\mathrm{cid}_j`$, and the $\eta_h$ of secret handles, are never used.
- The $s_h$ of a secret handle occurs only in $\mathrm{ent}$, under the pad $P(\mathsf{dir},h)$, which is used once.
- The key $K_j$ is never used, and its name is called only in the setup. Indeed a hit has another $\nu$, while a repeat makes no $\mathsf{key}$ call and returns only a verdict.

So all these strings are uniform and independent of the state before any query. Now measure a query. If its label is $\mathsf{key}$, its $\bar{c}$ belongs to at most one channel, whose $`k_j^{*}`$ it matches with probability $2^{-\kappa}$. If its label is $\mathsf{conf}$, it matches some secret $s_h$ or some $K_j$ with probability at most $2N/2^n$. Other labels give at most $N/2^n$, and a halted run makes no query. Hence $p\le 2N/2^n+2^{-\kappa}$.

*Game 5 (no forged handshakes).* Reject every repeat other than the posted handshake, every Accept query at a secret handle that is not a repeat, and every hit at a known handle. Working in Game 5, we bound the probability that Game 4 would have accepted one of these.

A repeat with the posted $\beta$ is answered as before. For any other repeat, and for the other queries at secret handles, the value $P(\mathsf{conf},h,\nu',\bar{c}',\beta')$ has affected no answer so far. It therefore matches with probability $2^{-\tau}$. For a hit at a known handle, $K'$ is the value of $P$ at a name that affects no answer. It is thus uniform given $G'$ and the query, and by Lemma 3(b) Game 4 would have accepted with probability at most $2^{1-\tau}$. The cost is $2q_A/2^{\tau}$, plus the exception in Lemma 3(b).

Now nothing is decapsulated at a secret handle, and $\mathrm{ent}$ is uniform under its pad. So the setup, Post and Accept are ideal. Moreover, the $`o_{e,m}^{\xi}`$ are the first halves of values of $P$ at distinct names, so all note keys and tags are independent and uniform.

*Game 6 (hiding the note keys).* Sample $Y$ uniform keys in advance, and assign them to triples $(j,e,m)$ in order of first use, which keeps the distribution. Halt if two coincide, which costs $Y^2/2^{n+1}$. Let $S_2$ be the set of points of $H_2$ whose key argument is one of these keys. It contains all of the challenger's calls to $H_2$. As in Game 4, Lemmas 1 and 2 let us give $A$ an independent function. Each triple then has private uniform functions of its own: $\phi_1,\ldots,\phi_4$ for the Feistel rounds, and $\mathcal{R}$, $\mathcal{M}$ and $\mathcal{X}$ for $\mathsf{rcm}$, $\mathsf{mac}$ and $\mathsf{pad}$. In the named form of this game the keys are never used, so $p\le Y/2^n$.

*Game 7 (no forged notes or memos).* Answer Try and Memo by the ideal rule. Then a triple's tag and functions affect the view of $A$ only through its one Send. There $t$ is fresh. The half $X_4=X_2\oplus\phi_3(X_3)$ is uniform given $\phi_1$, $\phi_2$ and the input, and $X_5=X_3\oplus\phi_4(X_4)$ is uniform given $\phi_3$ as well. Finally, $r$, $\mathrm{mac}$ and the pad are single values of $\mathcal{R}$, $\mathcal{M}$ and $\mathcal{X}$. So Send is ideal.

Game 7 is therefore the ideal world, extended by unused samples that decide whether to halt. A halted run makes no Try query, and any other run is a run of the ideal world. Since weights are never negative, the mean total weight in Game 7 is at most its mean in the ideal world, and so at most $q_T$. We now bound the probability, in Game 7, that the real rule would answer some query differently.

Take a Try query, with $\mathrm{hdr}'=(t,w')$. If an earlier Send at its triple has $w=w'$, then $v$, $\chi$, $r$ and $c$ are the stored ones, and the two rules agree. Otherwise the ideal rule rejects. The real prefix test passes with probability equal to the query's weight, because $t$ is uniform given the view before the Send, and known after it. The value $\mathcal{R}(\mathrm{hdr}')$ is uniform given the view, $t$ and the $\phi_b$, and hence given the decrypted value, $\mathrm{hdr}'$ and the query. So by Lemma 3(a), the fingerprint then matches with probability at most $2^{1-\tau}$.

For a Memo query, look at the input $(c,\mathrm{ad},\mu')$ to $\mathcal{M}$. If it is not the Send's input, its value is uniform given the view and $\mathcal{X}$, and equals $\mathrm{mac}$ with probability $2^{-\tau}$. If it is the Send's input, acceptance forces the stored $\mathrm{mac}$, and hence the stored pad and $\mathrm{ct}$. So this game costs $(2q_T+q_M)/2^{\tau}$, plus the exception in Lemma 3(a).

Removing the halts leaves the ideal world, and the costs sum to $\varepsilon_1$. ∎

### Anonymity follows from secrecy

In the ideal world, the only part of an output that depends on the receiver is the commitment, and its randomness is uniform. So an observer cannot tell which of two channels a payment belongs to.

To state this, add a *challenge oracle* with a hidden bit $b$ to the real world. It takes two Send inputs, on channels $j_0$ and $j_1$, with equal $e$, $\chi$ and $\mathrm{ad}$. It runs input number $b$ and returns what the chain would show, $(\mathrm{hdr},c,\mathrm{ct},\mathrm{mac})$, without $r$. For each $b$, the triples of the Sends and of the inputs numbered $b$ must all differ, as the payer's rule ensures. At both triples of a challenge, the challenger refuses Try queries with the returned $w$ and Memo queries with the returned tuple.

An *inline challenge* models a first payment that carries its handshake. Here $j_0$ and $j_1$ are the only channels of two secret mode-C handles. The setup withholds their $\mathrm{box}$ strings and their $(\nu,\bar{c})$ from $A$, and $A$ may never call Post on either channel. Instead, the challenge oracle adds the handshake of $j_b$ to its answer, and Accept queries with that handshake are refused at both handles. Each handle serves at most one such challenge.

**Corollary 1 (anonymity from secrecy).** Let $A$ meet the conditions of Theorem 1 for each $b$, counting challenges as Sends. Let the $`\mathrm{pk}_h`$ and the input of $A$ be independent of $\mathsf{Cm}$. If $A$ makes $Q$ challenges, inline or not, and $q'$ queries to $\mathsf{Cm}$, then the probabilities of output 1 for $b=0$ and $b=1$ differ by at most

```math
2\varepsilon_1+2\Omega(q'+Y,\,Q/2^n)+Q^2/2^n.
```

*Proof.* For each $b$, simulate the game from the oracles of Theorem 1 and pass to the ideal world, at a cost of $\varepsilon_1$. There $\mathrm{hdr}$, $\mathrm{ct}$ and $\mathrm{mac}$ are fresh and uniform, and no Try or Memo query that $A$ is allowed accepts a challenge's note. An inline handshake is uniform apart from its ciphertext, which is the one encapsulation under a generated key on which nothing else depends. Every allowed Accept query at its two handles is rejected, since the simulation never posts the other handshake.

That leaves $r$, which is uniform and is used only in $\mathsf{Cm}(r,\mathrm{pk},v)$. Sample the $Q$ values of $r$ in advance, and halt if two coincide, which costs $Q^2/2^{n+1}$. Apply Lemmas 1 and 2 to the points of $\mathsf{Cm}$ that contain them, counting the calls of other Sends, at most $Y$ in number, as queries. Then $\mathsf{Cm}(r,\mathrm{pk},v)$ is fresh and uniform, and nothing depends on $b$. ∎

The inline case is what sealing buys. For a secret handle with one payer, the entry does not lead the directory to the first payment, even though that payment carries the handshake. Someone who knows the body can compute $\mathrm{box}$ and find the handshake. Detaching helps against them, since they then find the carrier transaction instead of the payment.

The corollary is about contents. It does not hide when or from where an entry, a handshake or a memo is posted or fetched, nor how a receiver visibly reacts. In particular, the directory sees both the post and the fetch at $\mathrm{loc}$, and PIR would hide only the fetch. Also, $\mathrm{box}$ is fixed and in the clear. Anyone can group the handshakes of a shared handle, or post junk under a $\mathrm{box}$ that they have seen, costing the receiver one decapsulation each time.

### Addresses are unlinkable and binding

Two properties of handles remain. Payers who compare addresses of the same mode and epoch should not be able to tell whether they share a receiver. And nobody should be able to swap the body behind an honestly issued handle. For quantum attackers, the second needs a standard bound on search.

**Lemma 4 (quantum search).** Let $F$ have fixed values on a fixed set, and independent uniform values at all other points $x$. For each such $x$, let $Z_x$ be a fixed set of values, of density $`\lambda_x\le\lambda_0<1`$. Suppose that a quantum algorithm with $Q$ queries outputs 1 only if $F(x)\in Z_x$ for some such $x$. Then it outputs 1 with probability at most $8\lambda_0Q^2$.

*Proof.* For $\lambda\in[0,1]$, let $F(x)$ be uniform in $Z_x$ with probability $\lambda\lambda_x/\lambda_0$, and otherwise uniform outside it. At $\lambda=\lambda_0$ this is the distribution of $F$, and at $\lambda=0$ the output is never 1. The probability of any $2Q$ prescribed values is a product of at most $2Q$ factors, each of degree at most 1 in $\lambda$. So the advantage in telling the two distributions apart is at most $2\lambda_0(2Q)^2$, by a theorem of Zhandry that [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) state as their Lemma 2. ∎

**Proposition 1 (addresses).** (a) Give $A$ the tuples $(\mathrm{meta},\mathrm{pk},s,\rho)$ of $N$ handles with the same $\mathrm{meta}$, few enough for one seed to issue within the cap $J$. Whether they come from one seed or from $N$ seeds changes its probability of output 1 by at most $`2\varepsilon_{\mathrm{prf}}+\varepsilon_{\mathrm{pk}}`$, where $`\varepsilon_{\mathrm{pk}}`$ is the corresponding advantage for the core's payment keys.

(b) Give $A$ all the secrets of $N$ honestly issued handles, and $q$ queries to $H$. It makes Open accept another body under one of their $\eta$ with probability at most $((q+1)N+N^2/2)/2^n$ for classical queries, and $(8(q+1)^2N+N^2/2)/2^n$ for quantum ones.

*Proof.* (a) Replace the PRF's outputs by uniform strings in each world. Then only the payment keys differ. Every algorithm of Section B is a function of one handle's tuple, so oracles would add nothing.

(b) If the other body is also honest, then two distinct honest bodies collide, which has probability at most $N^2/2^{n+1}$. Otherwise it is one of at most $q+1$ new points, each of which hits one of the $N$ targets with probability at most $N/2^n$. For quantum queries, fix the honest bodies and their hashes, and apply Lemma 4 with $\lambda_0=N/2^n$ and one more query for the check. ∎

The cap in (a) is state that all of a receiver's handles share, so a refusal to issue more can link them. Part (b) authenticates a body only relative to its handle, and is no help if the handle itself came from an untrusted server.

## D. The tree binds, and the scan finds the notes

Theorem 1 protects a payer and a receiver from those who lack their key. But the receiver also needs protection from the payer, who knows $K$, and the ledger needs protection from both. That falls to the block tree and to the rules of the scan.

### Why 16-byte nodes are enough

An attacker who looks for a collision is free to choose both inputs. The salt takes one of those choices away. To hash under a block's salt, the attacker must know the salt, and so must already have chosen every output in the block. By then each position of the tree has its canonical value. A query names its salt and its position, so it aims at one target, however large the tree and however long the chain.

**Theorem 2 (short salted tree).** An adversary $A$ outputs a list $`\mathcal{D}=(\mathrm{height},y_0,\ldots,y_{B-1})`$, a present position $(l,i)$ of its tree, and an input $x$. It wins if $x$ differs from the canonical input at that position, but has the same value under $\mathsf{Nd}(\Sigma(\mathcal{D}),l,i,\cdot)$. Let $A$ make $q$ queries to $\Sigma$ and $\mathsf{Nd}$ in all, among them classical queries at $\mathcal{D}$ and at $x$, whose answers it records.

(a) With classical queries, $A$ wins with probability at most $q/2^{\tau}+q^2/2^{n+1}$.

(b) With quantum queries, $A$ wins with probability at most $(6q^2+4)/2^{\tau}+3q^3/2^n$.

(c) With $q$ quantum queries, counting recorded classical queries at the two inputs, a collision of $\Sigma$ or of any other $n$-bit random oracle is found with probability at most $(3q^3+4)/2^n$.

Any $y\ne y_i$ that has an accepted path at position $i$, or whose leaf hash there is the fingerprint $f_i$, yields a winning output.

*Proof.* We begin with the last claim. All positions on the path of $`i<B`$ are present, and the verifier's value at the root is canonical. Walk down from there. If the verifier's input at the current position differs from the canonical input, output it. Otherwise the child on the path has its canonical value, and we continue. The walk ends by level 0, where the inputs are $y$ and $y_i$. A matching fingerprint is the case of level 0 alone.

*Part (a).* Sample the oracles lazily. Let Bad be the event that a fresh answer of $\Sigma$ equals an earlier answer, or the salt in an earlier $\mathsf{Nd}$ query of $A$. The $b$-th query causes it with probability at most $(b-1)/2^n$, so Bad has probability at most $q^2/2^{n+1}$. Without Bad, each salt belongs to at most one queried $\mathcal{D}$, and all queries under that salt come after the query at $\mathcal{D}$. So we can sample the whole canonical tree at the moment when we sample its salt. A new query $(\sigma,l,i,x)$ off the canonical input then gets a fresh answer, which equals the one canonical value at $(l,i)$ with probability $2^{-\tau}$.

*Part (b).* We use [Zhandry](https://eprint.iacr.org/2018/276)'s compressed oracles, the quantum form of lazy sampling. The oracle is held in superposition, and viewed in a basis that shows which inputs the adversary has touched. The twist here is that the targets are themselves values of the oracle, which $A$ need never have queried. So we read the canonical tree in the ordinary basis, and take the compressed view of everything else. We define a space of states in which $A$ has found nothing, and show that each query moves only a little amplitude out of it.

Purify both oracles. Each input has a *slot* with basis $`\mathcal{Y}\cup\{\bot\}`$, where $\mathcal{Y}$ is the oracle's range, and the slot starts in the uniform superposition $\phi$ over $\mathcal{Y}$. Fix a value of the input register and a Fourier basis state of the response register. A query then acts on one slot by a diagonal operator $O$, which is a character on $\mathcal{Y}$ and 1 on $\bot$. Let $\alpha=\phi-\bot$. The reflection $`V=1-\alpha\alpha^{*}`$ swaps $\phi$ and $\bot$, and gives the compressed view. For a set $\mathcal{L}\subseteq\mathcal{Y}$, write $\mathcal{L}$ also for its projector, and let $\tilde{\mathcal{L}}=V\mathcal{L}V$.

*One slot.* If $\mathcal{L}$ has density $\lambda$ in $\mathcal{Y}$, then

```math
\Vert\tilde{\mathcal{L}}\,O\,(1-\tilde{\mathcal{L}})\Vert^2\le 6\lambda.
```

This is clear for $O=1$. Otherwise $`\phi^{*}O\phi=0`$, so $`\alpha^{*}O\alpha=1`$ and $`VOV=O-\alpha\alpha^{*}O-O\alpha\alpha^{*}+\alpha\alpha^{*}`$. Since $\mathcal{L}O(1-\mathcal{L})=0$ and $\mathcal{L}\alpha=\mathcal{L}\phi$, we get

```math
\mathcal{L}\,VOV\,(1-\mathcal{L})=-(\mathcal{L}\phi\,b_1^{*}+\mathcal{L}O\phi\,b_2^{*})(1-\mathcal{L}),\qquad b_1=O^{*}\phi-\phi,\quad b_2=\alpha.
```

The vectors $\mathcal{L}\phi$ and $\mathcal{L}O\phi$ have squared norm $\lambda$ each. The Gram matrix of $b_1,b_2$ has 2 on the diagonal and $-1$ off it, so its norm is 3. Together these give $2\lambda\cdot 3$.

*The good space.* A *row* is the set of $\mathsf{Nd}$ slots with one salt, and $\Phi$ is a row's initial state. Given a list $\mathcal{D}$, read the canonical slots of a row from the leaves up, in the ordinary basis, stopping at a $\bot$. The possible outcomes $\gamma$ are orthogonal projectors that sum to 1, and each acts only on the slots that it reads. For a complete outcome and an unread slot $x$ at a present position, let $`\mathcal{L}_x`$ hold the one canonical value of that position. Define $`G_{\mathcal{D}}`$ to be 1 on stopped outcomes, and on a complete outcome the product of $`1-\tilde{\mathcal{L}}_x`$ over these slots. This projector says that the row holds no forgery against $\mathcal{D}$. Since $\tilde{\mathcal{L}}\phi=0$, we have $`G_{\mathcal{D}}\Phi=\Phi`$.

Write the slots of $\Sigma$ in the basis $Vy$, for $`y\in\mathcal{Y}\cup\{\bot\}`$. A basis state is a *database*, whose entries are the pairs $(\mathcal{D},\sigma)$ with $\sigma\ne\bot$. The projector $G$ onto the good space is 0 on a database in which two entries have the same salt. On any other, it is the product over the entries of $`G_{\mathcal{D}}`$ on row $\sigma$. The initial state is good.

The projectors $`\Phi\Phi^{*}`$ of the rows commute with $G$. In the decomposition that they define, let $Z$ be the set of touched rows, those orthogonal to $\Phi$. Before the $b$-th query, the state lies in the subspace where the size of the database plus $|Z|$ is at most $b-1$, and $G$ preserves this subspace.

*One query.* An $\mathsf{Nd}$ query is diagonal in the ordinary basis. So it preserves the database, and the outcome $\gamma$ for the entry with its salt, if there is one. It commutes with $G$ unless its slot is one of the unread $x$, and there the one-slot bound gives $\Vert(1-G)OG\Vert^2\le 6/2^{\tau}$.

For a $\Sigma$ query at $\mathcal{D}$, fix the other entries, their factors of $G$, the set $Z$, and a joint eigenspace of $`G_{\mathcal{D}}`$ on all rows that belong to no other entry. The query preserves all of these. Now a salt can be bad for $\mathcal{D}$ only if another entry has it or its row is in $Z$. So $G$ is either 0, or $1-\tilde{\mathcal{L}}$ on the slot of $\mathcal{D}$ for a set $\mathcal{L}$ of at most $b-1$ salts, and $\Vert(1-G)OG\Vert^2\le 6(b-1)/2^n$.

With each query, the part of the state outside the good space grows by at most these norms. By Cauchy–Schwarz, the final state $\psi$ has

```math
\Vert(1-G)\psi\Vert^2\le q\sum_{b=1}^{q}6\left(\frac{1}{2^{\tau}}+\frac{b-1}{2^n}\right)\le\frac{6q^2}{2^{\tau}}+\frac{3q^3}{2^n}.
```

*Reading out the result.* Fix what $A$ recorded: the query $\mathcal{D}$ with answer $\sigma$, and the query $(\sigma,l,i,x)$ with answer $z$. Fix also an outcome $\gamma$ on row $\sigma$ under which these win. Later queries are diagonal, so in this component the two slots are in the states $\sigma$ and $z$, in product with the rest. The projector onto $\gamma$ and onto $V\sigma$ and $Vz$ in the two slots lies below $1-G$, and these projectors are orthogonal for different components. Since $`y^{*}Vy=1-1/|\mathcal{Y}|`$ for every $y\in\mathcal{Y}$, the winning probability times $1-2^{1-n}-2^{1-\tau}$ is at most $\Vert(1-G)\psi\Vert^2$. This gives (b).

*Part (c).* Omit the rows, and read out the two colliding slots. ∎

Grover's algorithm meets bound (b): it forges a path in our tree with about $2^{\tau/2}$ sequential queries, and a false path creates value. Bounds (a) and (b) [reach 1/2](../../code/delivery/sealed-address-handles/costs.out) at $2^{126.7}$ classical and $2^{62.2}$ quantum queries at P1, and at $2^{192}$ and $2^{126.1}$ at P2. So (b) stops about two bits short of each profile's aim. To raise $\tau$ later, one would rebuild the tree of every earlier block from its outputs.

The theorem relies on validators to compute the canonical tree, on the salt to cover all of $(c,e,\mathrm{hdr})$, and on $B$ to fix the depth. And since the spend circuit computes $\mathsf{Nd}$, supply integrity needs the game to be hard for the concrete pair $(\Sigma,\mathsf{Nd})$. That is an assumption of its own, which does not follow from collision resistance of the full-width hash.

### What the scan guarantees

The receiver watches a window of counters that grows as notes arrive. With $g=4$, the window for an epoch starts as 0 to 3. Once the note with counter 2 is accepted, it is 0 to 6. The payer, for its part, uses counter 6 only after it has seen a note with counter 2 or more become final, so it never outruns the window. Someone else who knows $K$ can send notes too, perhaps *dust* of negligible value. But whatever is accepted can only widen the window.

**Lemma 5 (monotone scan).** With an earlier start block, or larger $g$, $D$ or $\Lambda$, Scan accepts a superset in every block.

*Proof.* Try has no state. By induction on blocks, the pairs accepted earlier form a superset, so every open pair stays open. ∎

**Theorem 3 (scan).** Assume that final blocks are never reverted and that block headers are authentic. Exclude a collision in the digest of the stream and the handshake list. With $q$ queries, such a collision has probability at most $q^2/2^{n+1}$ classically, and $(3q^3+4)/2^n$ quantumly by Theorem 2(c).

(i) *Recoverability.* Whatever the payer does, every commitment that a wallet credits is also credited by a recovery procedure. In mode P this takes only the seed and all streams. In mode C it also takes all handshake lists. In mode M it takes the seed, the streams and a backup $(x,K,\beta)$ of the handle's index, the channel key and the least $\beta$ that the wallet took.

(ii) *Value.* Against any adversary, even one who holds $K$, each accepted record $i$ has $c_i=\mathsf{Com}(r,\mathrm{pk},v)$ for the returned $(r,v)$, has the recomputed $e$ and header, and has a valid path. This fails with at most the probability in Theorem 2, with the queries of wallets and validators counted.

(iii) *Completeness.* Let the payer follow its rule. Let Accept map its handshake, if any, to its key, which has probability at least $1-\delta$. In mode M, let the handshake reach the wallet while $\beta>\zeta-\Delta$. Then Sync accepts every final note, whatever else the chain holds and whoever knows $K$.

(iv) *Privacy.* Sync requests each final stream and handshake list once, in order. So these requests depend only on the times at which the wallet syncs.

(v) *Gap.* Fix $e$. A search that visits the counters $0,\ldots,g-1$, and then the $g$ counters above each accepted counter that it meets, reaches all accepted counters.

*Proof.* (i) The seed and each index give $s$, $\mathrm{pk}$, $D$, $\Lambda$, $\mathrm{box}$ and $\mathrm{dk}$, and in mode P also $K$. In mode C, running Accept on the handshake lists of the epochs in $[a,D)$ gives all keys and start blocks. In mode M the backup gives them. The wallet's own scan began at the start block or later, so Lemma 5 applies.

(ii) Try found a $y$ with $\mathsf{Nd}(\sigma,0,i,y)=f_i$, so $y=y_i$ by Theorem 2. The fingerprints determine the canonical tree, and with it the path.

(iii) Let the payer's transaction for $(e,m)$ lie in block $b$, of epoch $e_0$. We first check that the wallet scans this block, which was not yet final at Issue or at Open.

- In mode P, its epoch is at least $a$.
- In mode M, its height is at least the payer's $\beta$. The epoch of $\beta$ exceeds the tip epoch at Open by at most 1, and so lies in $[a,D)$. Hence the wallet's last scan starts at that $\beta$ or earlier.
- In mode C, the payer's handshake lies in $b$ or earlier, in a block that was not final at Issue and has epoch in $[a,D)$.

Next we check that $(e,m)$ is open there. If $\theta$ was the tip epoch at signing, then $\theta\le e_0\le e=\theta+W\le e_0+W$. The notes that the payer knew to be final lie in earlier blocks, and by induction on blocks they were accepted. So conditions (1) and (2) of the payer's rule make $(e,m)$ open. The record carries the note's prefix, its $w$ and its fingerprint, and Try recomputes the note.

(iv) A key from a handshake list starts at the current block. A key from a mailbox starts within the kept streams or later. A new handle ignores the blocks already processed. So nothing is fetched twice.

(v) The visited set is closed downward. By induction on blocks, an accepted counter is below $g$, or at most $g$ above a counter that was accepted earlier and is therefore visited. ∎

Adding the digest's collision term to part (ii), a wallet credits a false note with probability at most

```math
\frac{q}{2^{\tau}}+\frac{q^2}{2^n}\quad\text{classically},\qquad\frac{6q^2+8}{2^{\tau}}+\frac{6q^3}{2^n}\quad\text{quantumly}.
```

### Where payments wait or go missing

**The window limits the rate.** A channel runs at most four payments ahead of finality in an epoch, and a wallet's four self handles allow sixteen change outputs. At a finality depth of 10 to 100 blocks, that allowance renews every 12 minutes to 2 hours. Four abandoned or censored transactions in a row stall a channel until the tip epoch advances.

**Handles and channels expire.** Self handles aside, the receiver watches an unused handle for 32 epochs, or 114 days. A channel closes 128 epochs, or 455 days, after its last note.

**A reorganization past the finality depth can hide notes.** If a note that the payer saw as final is reverted, Scan can refuse the payer's later notes with the same $e$. If the notes that justified condition (1) are reverted, it can refuse all later ones. A reverted detached handshake must be posted again. A rescue scan with larger $g$, $D$ and $\Lambda$ is safe, by Lemma 5 and Theorem 3(ii). It finds a refused note $(e,m)$ once $D>e$ and $g>m$, provided that the note still lies at or after the start block, in a block with $e\le e_0+W$. But nothing tells the receiver to run it, and Theorem 3(i) covers its credits only if recovery uses the same values.

**Mode M depends on the mailboxes.** A handshake that arrives after its start block has left the kept streams is refused. Its payments then need a second download, which an observer can see. If every mailbox drops the handshake and the payer is gone, the payment is lost. A mailbox also sees $\mathrm{box}$ whenever the wallet polls it.

**A restored wallet waits** up to one epoch before it has new handles, and that includes the self handles for change. A payer that is restored from its seed has lost $K$, and needs a new handle.

## E. Three barriers

Could one mode have the advantages of all three? Could a lookup replace the scan? Could the record be much shorter? Each hope meets a barrier with a short proof.

### Why there are three modes

We would like a receiver who can be offline, who can recover a payment from its seed and the chain, and whose amounts are hidden from others who hold the same address. Together, these three wishes are public-key encryption, with the ciphertext on chain. Without such a ciphertext, we must pick two.

**Theorem 4 (pick two).** Let an offline receiver prepare $\alpha\gets\mathsf{Pre}(\mathrm{seed})$, which is all the data that the payer uses. Let $\Gamma\gets\mathsf{Pay}(\alpha,v)$ be the part of the payer's output that is retained. Suppose that the receiver, with no action in between, recovers $\mathsf{Rec}(\mathrm{seed},\alpha,\Gamma)=v$ with probability at least $1-\delta'$, for a uniform $`v\in\{v_0,v_1\}`$.

(a) If a holder of $(\alpha,\Gamma)$ guesses $v$ with probability at most $(1+\epsilon)/2$, then this is one-bit public-key encryption with ciphertext $\Gamma$, decryption error $\delta'$ on average over the bit, and IND-CPA advantage $\epsilon$.

(b) Let the algorithms be classical, and let their only oracle be a random one, with $n_R$ queries in $\mathsf{Pre}$ and $\mathsf{Rec}$ together and $n_P$ in $\mathsf{Pay}$. Then for $`0<\epsilon<1-\delta'`$, a holder of $(\alpha,\Gamma)$ with unlimited computation finds $v$ with probability at least $1-\delta'-\epsilon$, using $400n_Rn_P/\epsilon^2$ queries.

*Proof.* (a) Take $\alpha$ as the public key and $(\mathrm{seed},\alpha)$ as the secret key, and encrypt the bit $b$ as $\mathsf{Pay}(\alpha,v_b)$. The two games coincide.

(b) The receiver sends $\alpha$. The payer draws $v$, sends $\Gamma$ and outputs $v$, and the receiver outputs the result of $\mathsf{Rec}$. This is a key agreement that succeeds with probability at least $1-\delta'$. Theorem 3.1 of [Barak and Mahmoody](https://eprint.iacr.org/2008/032), who show that Merkle's puzzles are optimal, gives the eavesdropper. ∎

Mode C grants all three wishes, and keeps a ciphertext on chain. Mode P shows the amount to any holder of $\alpha=(\eta,\mathrm{ent})$, mode M gives up recovery, and a live exchange between the two parties would give up the offline receiver. The last two only move the exchange off chain: they still need public-key cryptography or a private channel.

The theorem gives no bound on size beyond that of public-key encryption. Several receivers may also share one $\Gamma$, as in the multi-recipient encryption of [Wang et al.](https://eprint.iacr.org/2025/1000).

### Why a cheap lookup links

Suppose that a public function sorts ciphertexts into cells, so that a receiver need read only a few. Anyone who holds Bob's address can make ciphertexts for him at home and note where they fall. They soon know his usual cells, and can watch for other ciphertexts that land there.

**Theorem 5 (a locator links).** Let $`(\mathrm{pk}_0,\mathrm{sk}_0)`$ and $`(\mathrm{pk}_1,\mathrm{sk}_1)`$ be independent addresses with their secret keys, in a scheme where anyone who holds an address can sample ciphertexts for it. Let a public function $\varphi$ assign a cell to each ciphertext, and let a receiver read a set $R(\mathrm{sk})$ of at most $T$ cells that depends only on its keys. Suppose that a ciphertext for $`\mathrm{pk}_0`$ falls outside $`R(\mathrm{sk}_0)`$ with probability at most $\delta'$, and that one for $`\mathrm{pk}_1`$ falls inside $`R(\mathrm{sk}_0)`$ with probability at most $p$. Then a holder of $`\mathrm{pk}_0`$, using $M\ge 1$ samples, tells which address a fresh ciphertext $\gamma$ is for, with advantage at least

```math
1-p-\frac{T}{2.7M}-(M+1)\delta'.
```

*Proof.* Let $Z$ be the cells of $M$ fresh ciphertexts for $`\mathrm{pk}_0`$, and answer 0 when $\varphi(\gamma)\in Z$. Fix the keys, and let $\pi$ be the distribution of the cell for $`\mathrm{pk}_0`$.

If $\gamma$ is for $`\mathrm{pk}_0`$, the answer is wrong with probability $\sum_x\pi(x)(1-\pi(x))^M$. The cells outside $`R(\mathrm{sk}_0)`$ contribute at most $\delta'$, on average over the keys. A cell inside it with $\pi(x)=y$ contributes at most $y\exp(-My)\le 1/(2.7M)$, since $a\le\exp(a-1)$ for all $a$.

If $\gamma$ is for $`\mathrm{pk}_1`$, a wrong answer needs either $`Z\nsubseteq R(\mathrm{sk}_0)`$, which has probability at most $M\delta'$, or $`\varphi(\gamma)\in R(\mathrm{sk}_0)`$, which has probability at most $p$. Subtract both errors from 1. ∎

Our own $\mathrm{box}$ is the case $T=1$: whoever holds a handle recognizes its handshakes. Reading the cells by PIR does not help, since this attacker never watches the reads.

The hypotheses show the ways out. The bound is vacuous when the cells are so crowded that $p$ is near 1, or when the receiver misses so much that $T\delta'\ge 0.68$. It does not cover adaptive reads, or tests of every ciphertext such as trial decryption and oblivious message retrieval. Nor does it cover routing that is evaluated under encryption, as in the oblivious signaling of [Shuhan, Baldimtsi and Ateniese](https://eprint.iacr.org/2026/1975).

### Why the fingerprint cannot shrink much

Our stream lets a wallet build a path for any output of the block, and for almost nothing else. So it is an approximate membership test, like a Bloom filter, whose false positives are forgeries. The usual lower bound for such tests applies.

**Proposition 2 (the approximate-membership bound).** Let $X_1,\ldots,X_B$ be independent and uniform in a set $U$. Let $\mathcal{W}$ be a string computed from them, from which a fixed deterministic procedure, given any $i$ and $X_i$, builds an accepted witness. Let $`\mathrm{Acc}_i(\mathcal{W})\subseteq U`$ be the elements for which the procedure succeeds at position $i$, and let $\bar{\phi}$ be the mean of $`|\mathrm{Acc}_i(\mathcal{W})|/|U|`$ over $\mathcal{W}$ and a uniform $i$. Then $\mathcal{W}$ has entropy at least $B\log_2(1/\bar{\phi})$.

*Proof.* Given $\mathcal{W}$, the tuple $(X_1,\ldots,X_B)$ lies in the product of the sets $`\mathrm{Acc}_i(\mathcal{W})`$. So its conditional entropy is at most $`\sum_i\mathbb{E}\log_2|\mathrm{Acc}_i(\mathcal{W})|\le B\log_2(\bar{\phi}|U|)`$, by Jensen's inequality. The entropy of $\mathcal{W}$ is at least the mutual information, which is $B\log_2|U|$ minus that. If there is an oracle, or other data independent of the $X_i$, condition on it throughout. ∎

Take the $X_i$ to be the commitments of a block, and condition on the headers. The prefixes and encrypted values are then fixed, so the bound falls on the part of the stream that depends on the commitments. An attacker who runs the procedure at a random position on a random element forges with probability at least $\bar{\phi}-1/|U|$. Suppose that a scheme limits forgery to $q/2^{128}$, and that its procedure makes $2^{13}$ queries, enough for a path in our block of 15,000 outputs. Then that part needs about 115 bits, or 14.4 bytes, per output. Our fingerprint takes 16.

## F. Costs

A day has 1,152 blocks and, at 100 transactions per second, $8.64\cdot 10^6$ transactions. We [compute](../../code/delivery/sealed-address-handles/costs.out) the figures below for that rate and for P1, except where we name others.

### Bytes

**Entries and handshakes.** An entry is the KEM key plus 70 bytes. A handshake is the KEM ciphertext plus 64 bytes in mode C, and 4 more in mode M. At P2 each grows by 32 bytes, and the handle takes 48. A detached handshake also costs a carrier transaction, its proof and a wait for finality.

| KEM | Entry | Handshake | Handshakes per day, if 1% of transactions carry one |
|-|-|-|-|
| ML-KEM-512 | 0.9 kB | 0.8 kB | 0.07 GB |
| ML-KEM-768 | 1.3 kB | 1.2 kB | 0.10 GB |
| ML-KEM-1024 | 1.6 kB | 1.6 kB | 0.14 GB |

**The record.** Elias–Fano code spends 6 low bits on each prefix, and $`B+2^{\lceil\log_2B\rceil}<3B`$ bits on all the high parts together. That is 8 to 9 bits per prefix, beside 8 bytes of encrypted value and 16 of fingerprint. [Our encoder](../../code/delivery/sealed-address-handles/sizes.out) takes 25.01 bytes per record at $B=15{,}000$, and 25.12 at $B=4{,}097$, just past a power of two. Each block adds 43 bytes. At P2 the fingerprint doubles, and the record takes 41.

On chain, the headers take 32 bytes for a payment with two outputs, or 80 with five records. A memo adds its length and a 16-byte MAC.

**The daily download.** Every wallet reads the whole stream, in place of PIR lookups of its values and paths. That is 432 MB per day with two records per transaction, 864 MB with one for each of four actions, and 1.08 GB with a fifth for a fee note. All of this is linear in the traffic: the 432 MB would be 4.3 MB at one transaction per second, and 216 GB at 50,000.

Every wallet also reads the handshake lists, in place of a PIR lookup of first contacts. They equal the 432 MB stream when 3% to 6% of transactions carry a handshake, depending on the KEM.

The stream shows neither spends nor memos. A wallet can learn which of its notes are spent by reading all the 32-byte tachygrams. At nine per transaction, two for each of four actions and one for the fee note, they make 2.5 GB per day. Two 512-byte memos per transaction, with their MACs, make 9.1 GB. Fetching single memos instead tells the server which notes the wallet found, a leak that [Liu and Tromer](https://eprint.iacr.org/2021/1256) discuss. A payer can prompt such a fetch, since it chooses the memo class $\chi$.

**Recovery from the seed** reads the archived streams, which take 158 GB per year of history at two records per transaction. The handshake lists, which must be archived too, add 26 to 52 GB if 1% of transactions carry one. Without PIR, the tachygrams that show what is spent add 909 GB, at nine per transaction.

### Work

**Wallets.** To scan a block, a wallet looks up one prefix for each open pair. Each such *probe* meets $B/2^u\le 1/64$ false matches on average. Fifty channels with eight open pairs each make 400 probes, and so on average at most 7,200 false matches per day, which cost Try at most 8 hashes each.

A path costs about $B/3$ hashes. A wallet that did this work only when it was paid would give off a timing signal, of the kind that [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) use to identify receivers. Building the tree of every block avoids it. This also yields each block's root, which the stream leaves out and a wallet needs for its paths in the history tree. Building the trees and checking the streams' digests take 13 million compressions per day at two records per transaction, counted as for validators below.

Spam can add to the work. A dust note opens up to four more pairs for its epoch, and a copied tag costs one Try. A holder of $s$ can open many channels, at 8 probes each. In mode M these are free until the deadline, and in mode C each costs a handshake on chain; one dust note per 128 epochs then keeps a channel alive. With $2^{17}$ channels and $B=15{,}000$, the wallet tries each record once on average.

**Validators.** A leaf or a node fits in one 64-byte compression, if the salt is the chaining value and the position goes in the counter field. With BLAKE3, this takes the assumption that [calls under public keys and counters](../systems/hash-modes.md) act as a random oracle. Each record then costs 1 compression for its leaf, 0.33 for nodes, 0.85 for the salt and 0.42 for the stream's digest. That is 2.6 in all, besides a sort and the digest of the handshake list. At P2 the count is 4.5, and a wider hash is needed, since BLAKE3's 256-bit chaining value cannot carry a 384-bit salt.

**The spend circuit** proves a path in the block tree, below its path in the history tree. Tachyon has no such path. The circuit takes $e$ and the header as 19 more bytes of witness, computes one leaf hash and $d$ node hashes, and checks that $`i<B`$ and that $d$ is the depth for $B$. So that [a note's age stays hidden](../../goals.md#r17), every path is padded to the largest depth. For two or five records per transaction, that is 7 or 8 at 100 transactions per second, and 12 or 13 at 50,000. A spend thus proves 8 to 14 more hashes, with no recursion. In the layout above, each is one compression at P1 and two at P2. If every action has a record, the circuit also computes the digest of its two tachygrams.

### The bound of Theorem 1 in numbers

Take $N=2^{30}$ handles and channels, and $Y=2^{40}$ note keys. At P1, the terms in $q$ reach 1 near $2^{216}$ classical or $2^{107}$ quantum hash queries. The terms in $\tau$ count only what honest wallets check. A year of scanning $2^{30}$ channels, at eight probes each, gives Try a total weight of about $2^{46}$, so $2q_T/2^{\tau}\approx 2^{-81}$.

Modes M and C add the KEM's terms, $`N(\varepsilon_{\mathrm{cca}}+\delta)+N^2\varepsilon_{\mathrm{col}}`$. Since $\delta$ is an average over keys, we can use the failure rates in FIPS 203, which are heuristic estimates, as [Barbosa et al.](https://eprint.iacr.org/2025/1562) explain. They give $N\delta=2^{-108.8}$, $2^{-134.8}$ and $2^{-144.8}$ for ML-KEM-512, ML-KEM-768 and ML-KEM-1024.

With two published bounds on the KEM, the term $`N\varepsilon_{\mathrm{cca}}`$ gives out sooner than the terms in $q$. Write $q_K$ for the number of queries to ML-KEM's own hashes, and $`\delta^{*}`$ for the failure rate at the worst message. As a difference of probabilities, the classical bound of [Almeida et al.](https://eprint.iacr.org/2024/843) (Theorems 4 and 5) includes two terms: about $`12q_K\delta^{*}`$, and 16 times the advantage against Module-LWE. Even at the average rates above, $N$ times the first reaches 1 near $2^{105}$, $2^{131}$ and $2^{141}$ queries for the three sets. For the second, let Module-LWE have advantage $T/2^{0.292b}$ at work $T$, after [the core-SVP estimate](../../conventions.md#block-sizes), with the primal attack's [block sizes](cell-labeled-kem.md) $b=405$ (for the key of ML-KEM-512), 625 and 877. Then $N$ times that term reaches 1 near $T=2^{84}$, $2^{148}$ and $2^{222}$. So at this $N$, the bound for ML-KEM-512 falls short of P1's $2^{128}$ classical queries.

For quantum queries, Theorem 4.1 of [Xagawa](https://eprint.iacr.org/2021/1323) bounds the advantage in telling a ciphertext and its key from a keyless sample and a uniform key, and $`\varepsilon_{\mathrm{cca}}`$ is at most twice that. The theorem applies by Lemma X in Appendix D of [the standard-parts design](../systems/standard-parts-design.md), whose proof serves all three sets. By that route the expansion of ML-KEM's 32-byte randomness alone adds about $4q_K^2/2^{128}$ to the bound on $`\varepsilon_{\mathrm{cca}}`$, and $N$ times this reaches 1 near $2^{48}$ queries for every set, short of P1's $2^{64}$. These limits come from the KEM's proofs, from the estimates of its failure rate and of Module-LWE, and from Game 3, which pays for the KEM once per channel.

At P2, secrets that remain 256 bits long cap the bound before the terms in $n$ do. With $2^{30}$ wallet seeds of 256 bits, an attacker who guesses seeds, looks up their $\mathrm{box}$ strings and checks each match against $\mathrm{loc}$ brings $`\varepsilon_{\mathrm{prf}}`$ near 1 with $2^{226}$ classical or $2^{113}$ quantum guesses.

Longer wallet seeds lift this cap for mode P. In modes M and C, however, ML-KEM derives each $\mathrm{ek}$, and the secret that decrypts under it, from a 256-bit seed of its own (FIPS 203). An attacker who knows $2^{30}$ of our handles can guess those seeds and look up $\mathrm{ek}$ instead, so $`N\varepsilon_{\mathrm{cca}}`$ reaches 1 with about as many guesses as before. With any KEM, a shared key of $\kappa=256$ bits caps the bound for these two modes at $2^{256}$ classical or $2^{127}$ quantum queries.

## G. Lean, an executable model and open problems

[The Lean proofs](../../lean/delivery/sealed-address-handles/) check the combinatorial steps. For the tree, that is the walk down a false path in Theorem 2, with absent positions. For the scan, it is Lemma 5, the induction in Theorem 3(iii), Theorem 3(v) and the rule for dropping a channel, with Try abstracted to the set of pairs that pass in each block. For the barriers, it is the $T/(2.7M)$ step of Theorem 5 and a worst-case counting form of Proposition 2. The games, the reductions and the bounds over oracles are proved on paper.

[An executable model](../../code/delivery/sealed-address-handles/) runs the algorithms of Section B and recovery, with BLAKE3, ML-KEM-1024, and short epochs and lifetimes. One hash stands in for the core, there is no directory service, only outputs have records, and wallets are handed authentic streams. We [ran](../../code/delivery/sealed-address-handles/histories.out) 24 random histories with 893 channels of all modes, subject to delay, censorship, abandoned transactions, lost counters, copied and malformed outputs, forged handshakes and dust made with $K$. The wallets found all 7,285 final notes that Theorem 3(iii) covers, credited nothing false and recovered every credit. Another 543 final notes lie outside the theorem, on mode-M channels whose handshake came too late.

The model also shows why the rules are there. It misses thousands of notes if the payer ignores condition (1) or condition (2), and 147 if Sync ignores a smaller $\beta$. If a payer that has lost count does not wait for the next epoch, pairs are reused.

We leave these problems open.

- **Adaptive exposure and forward secrecy.** Theorem 1 fixes in advance which secrets the attacker learns. What holds when it chooses them as it goes, or learns one later?
- **Viewing keys.** The key schedule is built from trees so that a receiver could show a range of epochs, or a single note, and nothing else. That property still needs a proof.
- **Reused pairs.** A cloned or rolled-back wallet, or a second live device, can use a pair $(e,m)$ twice. The tag then repeats on chain. What else is lost?
- **Composition.** We show that the commitment randomness $r$ looks uniform. It remains to combine this with the core's own proofs of security.
