# Routed nullifiers: proving a note unspent in a few lookups

To spend a shielded note, a wallet publishes a *nullifier*, and validators refuse any nullifier that they have seen before. [Tachyon](../../01-tachyon.md), a proposed protocol for Zcash, lets validators forget the old ones. Following [Bowe and Miers](https://eprint.iacr.org/2025/2031), it gives a note a new nullifier in each *epoch*, a fixed run of blocks. A spender shows a pair of them, for this epoch and the next, and proves *exclusion*: that the note was not spent in any of the forgotten epochs. A service extends that proof for the wallet, epoch by epoch, using recursion ([the chapter on sets](../../05-sets.md) has the background).

Can a wallet make the whole proof itself, from hashes and without recursion, if servers only hand out pieces of static files? Here is a design in which it can. As long as someone builds the files on time, seven Merkle lookups prove exclusion for any note up to 2.45 years old. The main price is that a note's published values change slowly. A spend that is broadcast and then dropped can share one with a retry as much as 15 months later.

## The idea

The plain way to prove exclusion is to sort each epoch's nullifiers into a Merkle tree. A value is absent if two neighbors in the tree lie on either side of it. The wallet can even ask a server for those neighbors in the clear, since the nullifier of a finished epoch can no longer be published. But our epochs last 3.6 days, so a year-old note needs [about a hundred lookups](pruned-epoch-nonspend.md). One nullifier for all time would need only one lookup, but the server that answered it would recognize the spend.

We can have both large trees and private lookups if each spend goes into several trees. Fix some overlapping intervals of epochs, and give a note a separate pseudorandom *label* for each. A spend publishes the note's labels for the intervals that contain the current epoch, and these route it into those intervals' trees. When an interval is over, its values are sorted into a Merkle tree, which we call a *tile*. A later spender covers the note's lifetime with a few tiles, and shows that the note is absent from each.

Here is a schedule for six epochs, in which nobody publishes more than two labels or makes more than two lookups.

| A spend in epoch | publishes labels for the intervals | and proves absence from the tiles |
|-|-|-|
| 0 | 0–2 and 0 | none |
| 1 | 0–2 and 1 | 0 |
| 2 | 0–2 | 0 and 1 |
| 3 | 3–4 and 3 | 0–2 |
| 4 | 3–4 | 0–2 and 3 |
| 5 | none | 0–2 and 3–4 |

Suppose that a note is spent in epoch 1, and its owner tries again in epoch 4. The first spend put the note's label into the tile 0–2, so the second proof fails. Now take an honest owner, who first spends in epoch 4. They ask a server about their labels for 0–2 and for 3, and then publish their label for 3–4, which the server has never seen. A label is published only while its interval is open, and queried only after it has closed.

Two labels and two lookups span $\binom{4}{2}=6$ epochs. With four labels and five lookups the same pattern spans $\binom{9}{5}=126$ epochs, which we call an *era*, and then it starts again. Each era also gets a tile of its own, for which a note has a 256-bit *identifier* in place of a label. So a spend publishes one identifier and four labels, which make up its *entry*. The identifier tells notes apart, and the labels need only steer a lookup to the right part of a tile, so they can be about 32 bits long. A proof reads at most five tiles of the latest era and one for each earlier era, so seven lookups reach back at least 252 epochs.

Three more pieces complete the design.

**Recent spends.** Tiles take time to build, so they reach only as far as an epoch called the *frontier*. Validators keep the most recent entries, at most four epochs' worth, in a *window*, and check new entries against these directly. Two spends of a note in one era share an identifier. To catch two that straddle the end of an era, an entry in an era's last three epochs also shows the next identifier, as a *bridge*.

**Older notes.** An input can end in a *checkpoint* instead of a spend. This is a hash that records, without revealing the note, how far its exclusion has been proved. Another input carries on from there, in the same transaction or a later one.

**Long tiles.** The window is too short to build a long tile from. So third parties, the *builders*, keep the entries and post a *certificate*, a proof that a tile is correct. If no builder turns up, validators make short tiles from their window, and notes stay spendable at a cost linear in their age.

## What it gives and costs

No note can be spent twice, on any fork and whatever the builders do (Theorem 1). Nobody can *block* someone else's note, by publishing an entry that looks like its spend (Theorem 3). And a wallet's lookups, entries and proofs can be simulated from an explicit list of leakage (Theorem 4). Lean proves the three steps of Theorem 1, with proofs, inclusion in the note tree and tiles taken as ideal (section 10).

All three rest on the assumptions of section 1 about the hash and the proof system. None tests where the value goes, which the signed data must fix (section 10). The last two also need reorganizations to be at most 128 blocks deep, and need it to be hard to make an entry that matches another note's value in a tile. We bound the probability of such a match only when the hash is a random oracle.

In that model, suppose that proof of work limits miners to $2^{24}$ valid blocks, which is 40 years' worth. Then the hash terms in these bounds stay below 1 up to about $2^{127}$ classical evaluations, or $2^{124}$ if tiles are certified. For quantum attackers we have only estimates, near $2^{63}$ queries (section 6).

An entry takes 48 bytes, or 80 with a bridge, against Tachyon's 64 bytes of nullifiers per spend. Each proof publishes another 32 bytes. Section 9 computes the other costs at two loads. A *hash call* is one compression inside a proof, and the counts leave out signatures and the rules on value.

| | 100 transactions per second | 50,000 transactions per second |
|-|-|-|
| Hash calls for a year-old input | 221 | 269 |
| … with [pairs of epoch nullifiers, in trees of two epochs](flat-evolving-tags.md) | 1,005 | 1,317 |
| … with a static nullifier, and all of history kept at hand | 36 | 42 |
| Download per lookup, if it returns 64 values | 4.0 kB | 4.8 kB |
| Validators' window, at its largest | 17.9 GB | 9.0 TB |
| … if it held two epochs at 64 bytes per spend | 8 GB | 4 TB |

A server core proves our circuit for two inputs and two outputs in 0.1 s, or in 0.2 s if the circuit is sized to fit two signature checks. Each input accounts for 9 to 13 ms of that. Builders must prove what we estimate at 9.4 hash calls a transaction on average and 88 at the peak, and their certificates recurse to a fixed depth. At the lower load, validators who keep one era of entries (0.37 TB) can build every tile themselves, and then nothing is recursive unless wallet proofs are aggregated.

## Where it stops

**Healing is slow.** A scheme *heals* when the retry of a dropped spend shows nullifiers that cannot be linked to the exposed ones. Our entries are sure to heal only after 129 epochs, against two for pairs of epoch nullifiers (section 9 of [the barriers on healing](healing-exposed-nullifiers.md)). Some trade of this kind is forced in the model of section 8, where there is one proof and each lookup sends a label that entries show. Healing within $\theta$ epochs then takes a lookup for every $\theta$ epochs of age (Theorem 5), so a scheme that covers 252 epochs in seven lookups cannot heal in fewer than 36.

**Privacy needs a stateful wallet.** A wallet must remember which labels it has shown and queried, so its [files are more than a cache](../../goals.md#r39). A restored or cloned wallet that lacks them lets lookup servers name its spends. Its notes stay as hard to block or steal as under the limit on mining below, since that bound uses none of these files, provided that the authorization layer survives the same loss (section 6).

**Some things still leak.** They include the times of syncs, dropped broadcasts and a wallet's reaction to refused service. A note older than 2.45 years may need a checkpoint, and the extra input shows on chain. Every lookup needs an anonymous connection, and receiving a note needs private information retrieval (PIR) or a private channel.

**Protection from blocking leans on proof of work.** A tile keeps only 184 bits of each entry, its *tile key*, so an entry that matches a note in those bits blocks it. A miner may know a note's secret keys, as with change made through a delegated prover. Without a limit on mining, our bound for such a note falls to $2^{88}$ evaluations, and a birthday attack on our design comes close to that. For other notes the bound on finding a match stays at about $2^{128}$, as long as wallets accept at most ten years' traffic of notes, counted over all forks. That holds for ten years' worth of blocks if they accept only notes with at least 128 blocks above them. Section 6 gives the attack, and the repair by longer tile keys. It also shows how a delegated prover can hold up a transaction through a dummy entry.

## 1. Notation, parameters and assumptions

**Hashes.** $`H_{\tau}(k;m)`$ is one compression, with a 58-bit tweak $\tau$, a 256-bit key slot $k$, a 512-bit message $m$ and a 256-bit output. A tweak is a domain name with a counter, in fields of fixed width. The relation checks that a counter taken from the witness, such as the epoch of a checkpoint, fits its field. Each domain fixes one injective encoding of its arguments, padded with zeros. We write $`[y]_n`$ for the first $n$ bits of $y$, and $q$ for the number of evaluations of $H$.

Our default instance is BLAKE3 in keyed mode, with the tweak as the output offset. It fits profile P1 of [the conventions](../../conventions.md), which has 256-bit digests; section 9 also prices profile P2, with 384-bit digests. Our figures for a random oracle assume that [BLAKE3 under public keys and counters](../systems/hash-modes.md) acts as one. On this page, a figure in bits is the work at which a bound reaches 1.

A second hash, $S$, is evaluated only by consensus and never by a circuit. We model it as a random oracle, and use it only for certificates and block salts, in separate domains.

**Time.** Blocks have heights $t=0,1,\ldots$. The epoch of a height is $\mathrm{ep}(t)=\lfloor t/L\rfloor$, and the era of an epoch is $\mathrm{era}(e)=\lfloor e/Q\rfloor$. A transaction is proved against an *anchor*, a snapshot of the chain, and needs time to be mined. So an epoch accepts entries for $G$ blocks after its end. Let $\mathrm{cl}(b)=bL+G$. Epoch $x$ is *closed for block $t$* if $t\ge\mathrm{cl}(x+1)$.

After an epoch closes, we allow $\phi$ blocks for reorganizations to settle, $\Lambda$ more for tiles to be built, and $\Delta$ more for wallets to fetch their lookups.

| Symbol | Meaning | Default |
|-|-|-|
| $L$ | blocks per epoch (75 s each) | 4,096 |
| $G$ | life of an anchor, in blocks | 512 |
| $\phi,\Lambda,\Delta$ | finality margin, build lag and sync delay, in blocks | 128, 2,432, 512 |
| $n_b$ | cap on entries and on outputs per block | 15,000 or 7,500,000, by load |
| $X$ | epochs by which the frontier may fall behind | 2 |
| $w_0,k_0$ | labels per entry, and lookups within an era | 4, 5 |
| $Q=\binom{w_0+k_0}{k_0}$ | epochs per era | 126 |
| $W=w_0+1$ | most intervals that contain one epoch | 5 |
| $B\le Q$ | epochs per era that carry a bridge | 3 |
| $K$ | tiles that one input can read | 7 |
| $`n_{id}\ge\kappa`$ | bits of an identifier, and of a key in a tile | 256, 184 |
| $g$ | gaps between keys in one leaf of a tile, with $(g+1)\kappa\le 768$ | 3 |
| $\ell_4,\ell_3,\ell_2,\ell_1$ | bits of the four labels | 35, 33, 31, 29 |

**Assumptions.** The theorems are stated in terms of the following errors.

- *Collision resistance.* $\mathrm{Adv}^{cr}$ bounds the probability of finding $(\tau,k,m)\ne(\tau',k',m')$ with equal hashes. The key slot carries adversarial data, so this is stronger than collision resistance under a fixed key. For a random oracle it is at most $q^2/2^{257}$.
- *Multi-user PRF.* $\mathrm{Adv}^{prf}$ bounds the advantage in distinguishing the functions $`(\tau,m)\mapsto H_{\tau}(k_i;m)`$, for up to $n_s$ independent uniform keys, from independent random functions. For a random oracle it is at most $qn_s/2^{256}+n_s^2/2^{257}$.
- *Extraction.* When an adversary outputs a chain, an extractor outputs a valid witness for every accepted transaction proof and certificate on it, except with probability $`\varepsilon_{ext}`$. The extractor is straight-line: it does not rewind the game's oracles, and does not reprogram $S$. For certificates made by bounded-depth recursion, this is [the usual assumption on a recursive system](../../07-recursion.md).
- *Zero knowledge and simulation extraction.* Replacing all honest proofs of true statements by simulated ones changes any game by at most $`\varepsilon_{zk}`$. When such simulated proofs are available, the extractor still succeeds on every accepted statement that was not simulated, except with probability $`\varepsilon_{se}`$.
- *Aggregation.* Our rules and games verify each proof directly. If consensus verifies an aggregate instead, the theorems hold word for word, with $`\varepsilon_{ext}`$ and $`\varepsilon_{se}`$ read for every statement that an accepted aggregate covers. We then assume extraction through aggregates made by the adversary.
- *Authorization* is a separate layer. It supplies a predicate $\mathrm{Auth}(ak,sd;\sigma)$, checked inside the proof, which says that $\sigma$ authorizes the public digest $sd$ of the signed data under the key $ak$. Section 6 defines its error $`\varepsilon_{auth}`$, and section 10 says what must be signed.

Witness indistinguishability for the plain relation would not be enough, because entries are part of the statement. So we add a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): the relation also accepts a preimage under $H$ of a public random string. Nobody generates a secret, but whoever found a preimage could forge proofs. Lemma 12 derives $`\varepsilon_{ext}`$, $`\varepsilon_{zk}`$ and $`\varepsilon_{se}`$ from witness indistinguishability, extraction and non-malleability for this relation, given that $H$ also resists preimages. It programs no oracle, and the trapdoor costs one hash call per proof. Our circuit has a constant target instead, which section 10 also treats.

**Quantum attackers.** Our bounds on the errors are for classical attackers, since their proofs count queries, read them or rerun the attacker. These are the counts above, Lemma 6, Theorem 3(b) and (c), and Lemma 12.

Theorems 1, 3(a) and 4 are inequalities between the errors, and they also hold for a quantum attacker who calls the challenger classically. Each error is then taken against such attackers, with access to $S$ and to any oracle of the proof system. This needs a simulator that neither observes nor programs an oracle, and an extractor that, joined with the attacker into one quantum algorithm, leaves the distribution of the messages unchanged. The reductions run the attacker once, extract once when it stops or first wins, and replace only proofs and functions whose keys the challenger alone holds. So [the one-run lift](../../12-quantum-proofs.md) applies to them.

## 2. Construction

### 2.1 Notes and keys

All of a note's identifiers and labels come from one key $mk$, which depends on the note's place in the chain as well as on its contents.

A wallet has a uniform 256-bit nullifier key $nk$, and addresses $`pk=H_{pk}(nk;ak)`$. The commitment to a value $val$, with randomness $rcm$, is $`cm=H_{cm}(rcm;pk\Vert val)`$. A transaction publishes *output strings*, which are commitments or checkpoints. For each output string $x$, consensus computes the leaf

```math
\lambda=H_{leaf}(x;\mu\Vert amt\Vert pos\Vert\eta).
```

Its four fields take 1, 8, 8 and 32 bytes.

- $`\mu\in\{\text{proved},\text{public}\}`$ separates the outputs of proofs from coinbase outputs, which carry no proof.
- $amt$ is a public amount set by consensus. For a coinbase output it is the value. For a proved output it is a deduction, such as [a fee taken from the change](../recursion/subset-closed-stamps.md).
- $pos=(\text{height},\text{index})$ never repeats on a chain.
- $\eta$, the *block salt*, is $S$ of the solved header of the block that holds $x$. Nobody can therefore compute the leaf before the block is mined, a fact that only Theorem 3(c) uses. It also means that a header can commit only to the leaves of earlier blocks.

A *note* is a leaf whose string is a commitment. Its *birth* is the epoch $s_0=\mathrm{ep}(\text{height})$, and its key is $`mk=H_{mk}(nk;rcm\Vert\lambda)`$. So one commitment published twice gives two notes with different keys.

A note's *checkpoint string* for an epoch $s$ is $`ck(s)=H_{ck,s}(mk;ctr)`$, with a free counter $ctr$. It stands for the claim that the note was not spent before epoch $s$. An input that spends nothing makes its entry from a *dummy key* $`mk^{*}=H_{dum}(\rho;0)`$, for a free 256-bit $\rho$.

### 2.2 Schedule

The six-epoch example has a recursive shape. In epochs 0 to 2, one label goes to the interval 0–2, which leaves one label and two lookups for finer intervals. In epochs 3 to 5, one lookup goes to that interval, which leaves two labels and one lookup. In general, the span of $w$ labels and $k$ lookups obeys Pascal's rule, $T(w,k)=T(w-1,k)+T(w,k-1)$, and is $T(w,k)=\binom{w+k}{k}$. This is the binomial transform of Bentley and Saxe.

We call the intervals *nodes*. A node $v$ spans the epochs $I_v=[a_v,b_v)$, and has a *label slot*, the field of an entry that carries its label. The *segment* $\mathcal{B}(a,w,k)$ spans $[a,a+T(w,k))$. If $w=0$ or $k=0$, it is one epoch and has no node. Otherwise let $m=a+T(w-1,k)$. The segment then has a top node $[a,m)$ in label slot $w$, the nodes of the left segment $\mathcal{B}(a,w-1,k)$, and the nodes of the right segment $\mathcal{B}(m,w,k-1)$.

For an epoch $e$ of the segment, $\mathrm{Cov}(e)$ lists the nodes that a spender at $e$ reads. It is empty in a one-epoch segment. If $`e<m`$, it is the left segment's $\mathrm{Cov}(e)$. Otherwise it is the top node followed by the right segment's $\mathrm{Cov}(e)$. The example is $\mathcal{B}(0,2,2)$, and its last column is $\mathrm{Cov}$.

Era $j$ has the nodes of $\mathcal{B}(jQ,w_0,k_0)$, and an *era node* $[jQ,(j+1)Q)$, to which we give the slot number $w_0+1$. These are the *schedule nodes*. By Lemma 1, exactly one schedule node $v[b]$ ends at each $b\ge 1$.

To manage without builders, we also want every epoch $x$ to have a node of its own, $\mathrm{unit}(x)$. Let $w$ be the label slot of $v[x+1]$. If $w=1$, that node is already one epoch long, and it is $\mathrm{unit}(x)$. Otherwise $\mathrm{unit}(x)$ is an extra node $[x,x+1)$ in label slot $w-1$, which turns out always to be free.

All nodes other than era nodes are *inner*. We write $\ell_v$ for the length of the label slot of $v$, $A(e)$ for the set of nodes that contain $e$, and $N$ for the number of nodes in an era. At the default, an era has 125 nodes in its segment, one era node and 56 extra nodes, so $N=182$.

### 2.3 Entries

For a key $mk$, the identifier of era $j$ and the label of an inner node $v$ are

```math
p_j=[H_{id,j}(mk;0)]_{n_{id}},\qquad r_v=[H_{lab,v}(mk;0)]_{\ell_v}.
```

Labels are short, so many notes share one. A tile therefore holds *tile keys*, in which the label is followed by the identifier. For an inner node of era $j$ the tile key is $`\mathrm{Key}(mk,v)=[r_v\Vert p_j]_{\kappa}`$, and for the era node it is $`\mathrm{Key}(mk,v)=[p_j]_{\kappa}`$.

Each entry is *filed at* an epoch $e$, which its transaction names. With $j=\mathrm{era}(e)$, the entry $\mathrm{Pub}(mk,e)$ consists of:

- the identifier $p_j$;
- for each label slot $w\le w_0$, the label of the node of $A(e)$ in that slot, or the *pad* $`[H_{pad,e,w}(mk;0)]_{\ell_w}`$ if there is no such node;
- the bridge $`p_{j+1}`$, if $e\ge(j+1)Q-B$.

Its length depends only on $e$. For $v\in A(e)$, anyone can assemble a tile key $\mathrm{Ext}(E,e,v)$ from the fields of an entry $E$, so that $\mathrm{Ext}(\mathrm{Pub}(mk,e),e,v)=\mathrm{Key}(mk,v)$.

Two filed entries $(E,e)$ and $(E',e')$ *conflict* in either of two cases. In the first, they are in the same era, and have equal identifiers and equal labels on $A(e)\cap A(e')$. In the second, they are in adjacent eras, and the one in the earlier era has a bridge equal to the other's identifier.

### 2.4 Trees, tiles and covers

One compression takes three digests, so our trees are ternary. A *tagged tree* of domain $d$ and depth $D$ has $3^D$ values at level 0, and values $`H_{d,l}(y_0;y_1\Vert y_2)`$ at the levels $l=1,\ldots,D$. Every level-0 value is an output of $H$ on an input known to consensus. Where nothing has been appended, the value is $`H_{empty}(0;0)`$ rather than a bare constant. A *path* is a value $y$ with a digit in $`\{0,1,2\}`$ and two siblings for each level $1,\ldots,D$.

**Tiles.** Let $J\subseteq I_v$ be an interval whose epochs are all closed. The tile $(v,J)$ of a chain is the multiset of $\mathrm{Ext}(E,e,v)$ over all accepted entries filed at some $e\in J$. It is *whole* if $J=I_v$, and the whole tile of $\mathrm{unit}(x)$ is a *unit tile*.

Sort the tile's $n$ keys as $u_1\le\ldots\le u_n$, allowing duplicates, and add the sentinels $u_0=0$ and $u_i=2^{\kappa}-1$ for $i>n$. *Tile leaf* $i$ is the 96-byte string $`(u_{gi},\ldots,u_{gi+g},\text{zeros})`$. Neighboring tile leaves overlap in one key, so every gap between keys lies within one of them. Their hashes under $`H_{tl}`$ form level 0 of a tagged tree, whose depth $D$ is the least with $`g\,3^D\ge n+1`$. The tile's *canonical record* is the root together with $(v,J,n,D,\ell_v)$, 64 bytes in all.

The non-membership check $\mathrm{NM}(\text{record},\text{key})$ accepts a tile leaf with adjacent keys $`u<\text{key}<u'`$, and a path of exactly $D$ levels to the root. The circuit has $`D_{max}\ge D`$ levels, and those above $D$ pass the value through.

**Serving.** The key for an inner tile contains much of the era's identifier, which the wallet may yet publish. So a wallet never sends a whole key, and asks instead for every key with a given prefix. A *query* is a record and a prefix, of at most $\ell_v$ bits for an inner node and at most 40 bits for an era node. The answer is a run of consecutive tile leaves, with the paths of the first and the last. The wallet accepts it if:

- the keys are sorted, and neighboring tile leaves share their boundary key;
- the first key is 0 or has a smaller prefix than the query, and the last is all ones or has a larger prefix;
- the recomputed root matches the record.

This *accept bit* depends only on the record, the prefix and the answer. A *hit* is an accepted answer that contains the wallet's key. If an accepted answer is not a hit, the key lies strictly between its first and last keys, and so strictly between two adjacent keys of one tile leaf. The wallet then reads a witness for $\mathrm{NM}$ off the values that it recomputed.

**Covers.** A *cover* is a tuple of $K$ records, each either admitted by consensus (rule C4 below) or a fixed null record. Its digest is $y_K$, where $y_0=0$ and $`y_i=H_{cov,i}(y_{i-1};\text{record}_i)`$. The *cover list* is an append-only tagged tree of fixed depth over these digests, so one path authenticates all the records that an input reads. Every wallet downloads all records, about two per epoch, and recomputes this tree.

**The note tree** is a tagged tree of fixed depth that holds all leaves $\lambda$, addressed by epoch, block and index. The *anchor* at height $h$ is the pair of roots of the note tree and the cover list after block $h$.

### 2.5 Consensus rules

The rules divide the past between the spender and the validators. The spender proves exclusion up to a *target* epoch $`f^{*}`$, validators check their window, and no epoch may fall between the two.

Let $F(t)$ be the frontier after block $t$, as set by rule C5, with $F(t)=0$ for $`t<0`$. Let $f_0(h)=F(h-\Delta)$ be the frontier that wallets have had time to catch up with at height $h$. A transaction is a list of *parts*, with one proof each, and is accepted or rejected as a whole. Its parts share the anchor height $h$, the filing epoch $e$, the target $`f^{*}`$ and the digest $sd$.

**C1 (timing).** A transaction in block $t$ has its anchor on the chain at a height $`h<t`$. Its entries are filed at an epoch $e$ that is not closed for $t$, with $\mathrm{ep}(h)\le e\le\mathrm{ep}(t)$. Its target satisfies

```math
f^{*}\ge\max(f_0(t-G),\,Q\,\mathrm{era}(e)-B).
```

The first term is where the window starts, and the second is where the bridges into this era start. The *basic form* of the rule takes $`t-G\le h<t`$, $e=\mathrm{ep}(h)$ and $`f^{*}=f(h):=\max(f_0(h),Q\,\mathrm{era}(e)-B)`$. For privacy, $`f^{*}`$ must be a canonical value such as $f(h)$.

**C2 (proofs).** Each part's proof verifies on its statement. This consists of the anchor at $h$, the values $e$, $`f^{*}`$ and $sd$, the entries, the output strings with their $amt$, an input digest, and ports.

- The 32-byte *input digest* is a salted hash of the notes that the part spends (section 2.6). Consensus computes $sd$ with $H$ from the number of parts, their input digests in order and the other signed data, so that two such lists with one $sd$ give a collision.
- A 32-byte *port* can carry a checkpoint from one part to the next. Each part but the last exports one, which the next part imports. The first part imports $`H_{empty}(0;0)`$.

**C3 (conflicts).** Entries are processed in order. An entry is rejected if it conflicts with an earlier entry of the same transaction, or with an earlier accepted entry filed at epoch $f_0(t-G)$ or later. The latter form the window, and older entries may be dropped.

**C4 (admission).** The record of a tile $(v,J)$ enters a cover at block $t$ only if $J\subseteq I_v$, $t\ge\mathrm{cl}(b_v)+\phi$, and validators have either recomputed the record or checked a certificate for it (section 2.7). It is then *admitted*.

**C5 (the frontier).** Consensus keeps a list of consecutive tiles, the *main tiling*. Its *boundaries* are 0 and the ends of its tiles, and the frontier $F$ is the last boundary. The rule takes long tiles when they arrive, and patches in short ones when builders are late.

Tiles are due up to $U(t)$, the largest $b\ge 0$ with $t\ge\mathrm{cl}(b)+\phi+\Lambda$, or 0 if there is none. Every validator builds the whole tiles of at most $`S_{nat}`$ epochs, where $`S_{nat}\ge 1`$ is a network-wide bound. A whole tile $(v,I_v)$ is *available* at $t$ if $b_v\le U(t)$, and it is either that short or has a valid certificate on chain. After each block, repeat these two steps until nothing changes.

- (i) Consider the available whole tiles of schedule nodes $v$ that have never entered the main tiling, for which $a_v$ is a boundary, and $b_v$ is a boundary or exceeds $F$. A one-epoch tile with $b_v>F$ counts only while the main tiling is the *canonical tiling* of $[0,F)$, which is the era nodes below $\mathrm{era}(F)$ followed by $\mathrm{Cov}(F)$. If there are any, the one with the least $b_v$ enters, and replaces the tiles inside $I_v$.
- (ii) If (i) does not apply and $U-F>X$, take the node $v\in A(F)$ with the largest $b_v\le U$, preferring $\mathrm{unit}(F)$ on a tie. Validators build the *fragment* $(v,[F,b_v))$ and append it.

Then append to the cover list every run of $K$ consecutive tiles of the main tiling, and the run of the last $K$ available unit tiles, unless they are already listed. Where there are fewer than $K$ tiles, the run is padded with null records.

**C6 (caps).** A block has at most $n_b$ entries and $n_b$ leaves. The cap satisfies $`(QL+G)\,n_b<g\,3^{D_{max}}`$, and $n_b$ leaves fit in one block's share of the note tree.

### 2.6 The relation of a part

A part has *input slots*, or just *slots*. Each has a public entry $E$ and a secret mode, which is spend, checkpoint or dummy. Spend and checkpoint slots are *real*. A real slot starts a pointer at the note's birth or at a checkpoint, and moves it forward across tiles that lack the note. Rules 1 to 3 apply to real slots.

1. **The note.** The values $pk$, $cm$, $\lambda$ and $mk$ are computed as in section 2.1 from the witness $(nk,ak,rcm,val,\mu,amt,pos,\eta)$. We call $\lambda$ the slot's *note leaf*.
2. **The source.** The pointer starts at an epoch $s$ that has one of four sources.
   - *Birth:* $\lambda$ has a path to the root of the note tree, and $s=s_0$.
   - *Tree:* $`H_{leaf}(ck(s);\text{proved}\Vert 0\Vert pos'\Vert\eta')`$ has a path to the root of the note tree.
   - *Previous:* the previous slot of the part is a checkpoint slot that emits $ck(s)$.
   - *Port:* $ck(s)$ equals the imported port.
3. **The lookups.** A cover has a path to the root of the cover list. Set $z_0=s$. Each position $i$ of the cover is either skipped, with $`z_i=z_{i-1}`$, or *checked*. At a checked position the record is not null, its interval $[\alpha_i,\beta_i)$ has $`\alpha_i\le z_{i-1}`$, $`\mathrm{NM}(\text{record}_i,\mathrm{Key}(mk,v_i))`$ accepts, and $`z_i=\max(z_{i-1},\beta_i)`$. The pointer ends at $z=z_K$. The checked inner tiles lie in at most two eras, a condition that only saves hash calls.
4. **The mode.**
   - *Spend:* $`z\ge f^{*}`$, $E=\mathrm{Pub}(mk,e)$, and $\mathrm{Auth}(ak,sd;\sigma)$ holds. The slot contributes the value $val-amt$ for a proved leaf, or $amt$ for a public one.
   - *Checkpoint:* the slot emits $ck(s')$ for some $s'\le z$. It has $`E=\mathrm{Pub}(mk^{*},e)`$ and value 0.
   - *Dummy:* the slot emits nothing. It has $`E=\mathrm{Pub}(mk^{*},e)`$ and value 0.
5. **The outputs.** An output string is either a commitment with its opening, whose value is counted and has $amt\le val$, or a string emitted by a checkpoint slot of this part, with value 0 and $amt=0$. Proved leaves arise only from output strings. An exported port is either such an emitted string, or $`H_{port}(mk^{\circ};0)`$ for a free key $mk^{\circ}$.
6. **The input digest.** Let the part have $m$ slots, and let $m'=\max(1,\lceil m/2\rceil)$. For $1\le j\le 2m'$, let $\omega_j$ be the note leaf of slot $j$ if that is a spend slot, and $`H_{empty}(0;0)`$ otherwise. Set $y_0=\omega_1$, and $`y_i=H_{ch,i}(y_{i-1};\omega_{2i}\Vert\omega_{2i+1})`$ for $`1\le i<m'`$. The input digest is $`H_{pin,m}(\zeta;y_{m'-1}\Vert\omega_{2m'})`$, for a free 256-bit salt $\zeta$. It costs $m'$ hash calls.

The input digests make a signature say which notes it spends, and the signer recomputes them outside the circuit. So a new signature is needed if a new proof changes the number of slots, or if a reorganization moves a spent note. A checkpoint needs no authorization. It costs one input slot when it is chained inside a transaction, and also an output when it is left on chain. Ports carry no value, so each part balances either alone or through a separate layer for value.

### 2.7 Certificates

A builder must prove that a tile holds the same keys as the chain, in sorted order. It does so by comparing two polynomials, whose roots are the two lists of keys, at a random point.

For each closed epoch $x$, consensus keeps the number $n_x$ of entries filed at $x$, and a digest $d_x$ of their list. It computes the digest with $H$, so that two lists of length $n_x$ with one digest give a collision. Let $\mathbb{F}$ be a field with $|\mathbb{F}|\ge 2^{\kappa}$ into which keys embed injectively, by default $GF(2^{192})$.

A certificate's statement is $`\chi=(v,J,(d_x,n_x)_{x\in J},\text{root})`$. From it, consensus computes the challenge $\gamma=S(\chi)\in\mathbb{F}$, the size $n=\sum n_x$ and the depth $D$. The witness is the lists of entries, and keys $u_1,\ldots,u_n$. The relation checks the digests, that the keys are sorted, and that the root is the one built from them as in section 2.4, with the sentinels and the zero fill fixed. Last, it checks that

```math
\prod_{(E,e)}(\gamma-\mathrm{Ext}(E,e,v))=\prod_{i=1}^n(\gamma-u_i).
```

The honest root is unique, so every honest builder gets the same $\gamma$. Independent builders can therefore prove separate shards of the work, which are combined off chain into one proof. A certificate shows that a root is correct, but not that anyone will serve the tile.

### 2.8 Wallet rules

Lookups go in the clear, so privacy depends on what a wallet asks and when. The wallet aims never to show one value both in a query and in an entry, and to send the same pattern of queries whatever it holds. It *adopts* a note when it has received the note and checked its leaf.

- **W1.** Query a prefix of $r_v$ or $p_j$ only for a record that is admitted on the verified chain.
- **W2.** Never hand out an entry that shows a value already queried. This rule matters only after a reorganization deeper than $\phi$.
- **W3.** Choose tiles by time alone. At each sync, query the tiles of the main tiling that entered it after the wallet was created and have no cached answers, and cache the answers. For a tile of node $v$, send a fixed number $n_w$ of queries: one for each adopted note with $`s_0<b_v`$ that W4 allows, and the rest for the first keys of a fixed list of uniform *decoy* keys. Use one anonymous connection per query, and a prefix whose length is fixed by the record at $\log_2(n/64)$ bits or less.
- **W4.** Learn checkpoints, and which notes are spent, from the wallet's own memos. Never query node $v$ for a note whose spend on the current chain is filed below $b_v$, and build no real slot for a spent note. A hit has no effect until a slot needs that witness, and then the transaction fails. A lookup that is meant to hit uses PIR or a private channel. This covers a note's path within its block, recovery, a second device and a viewer.
- **W5.** When proving a transaction again, keep $\rho$ and $\zeta$, but redraw them whenever the values $\omega_j$ change. Use a fresh counter for each checkpoint, and a fresh uniform $mk^{\circ}$. Authorize $sd$ only after recomputing all its input digests.
- **W6.** If a spend filed at $e$ is not mined, file it again or spend the note to self, at the same epoch $e$ and so before $e$ closes.
- **W7.** A *patient* wallet spends only when all its queries under W3 are answered. An *eager* wallet spends once it has the answers that it needs.

## 3. Schedule and frontier

The schedule behaves in general as it does in the example. The nodes open at any epoch fit in the label slots, and a few closed ones tile the past.

**Lemma 1 (schedule).** For every epoch $e$ of a segment $\mathcal{B}(a,w,k)$:

- (a) the nodes that contain $e$ have distinct label slots in $`\{1,\ldots,w\}`$;
- (b) $\mathrm{Cov}(e)$ has at most $k$ nodes, and tiles $[a,e)$;
- (c) each $b$ with $`a<b<a+T(w,k)`$ is the end of exactly one node, and no node has another end, so no node contains the last epoch;
- (d) every node with $b_v\le e$ lies inside a node of $\mathrm{Cov}(e)$.

In the full schedule:

- (e) exactly one schedule node ends at each $b\ge 1$;
- (f) $\mathrm{unit}(x)$ spans $[x,x+1)$, the inner nodes of $A(e)$ have distinct label slots, and $|A(e)|\le W$.

*Proof.* For (a) to (d), induct on $w+k$. A one-epoch segment has no node, and $e=a$. Otherwise let $v=[a,m)$ be the top node. The nodes of each subsegment lie inside that subsegment.

If $`e<m`$, the nodes that contain $e$ are $v$, in label slot $w$, and nodes of the left segment, in distinct label slots below $w$. Here $\mathrm{Cov}(e)$ is that of the left segment. Every node that ends by $e$ belongs to the left segment, since $v$ ends at $m>e$ and right nodes end later.

If $e\ge m$, only right nodes contain $e$. Here $\mathrm{Cov}(e)$ is $v$ followed by at most $k-1$ nodes that tile $[m,e)$. The node $v$ and all left nodes lie inside $v$, and induction handles the right nodes.

For (c), the left segment supplies the ends in $(a,m)$, the top node supplies $m$, and the right segment supplies those in $(m,a+T(w,k))$. Part (e) follows, with era nodes supplying the multiples of $Q$.

For (f), let $v=v[x+1]$ have label slot $w$. We show that the label slots below $w$ are free at $x$. If $v$ is an era node, then by (c) no node of the era's segment contains $x$. Otherwise $v$ is the top node of a subsegment $\mathcal{B}(a,w,k)$, and $x$ is the last epoch of its left segment, which no left node contains. Any other node of the era's segment that contains $x$ is the top node of an enclosing segment whose left side contains the subsegment, and so has a label slot above $w$. If $w=1$, the left segment is one epoch and $v=[x,x+1)$. Finally, the only extra node that can contain $x$ is $\mathrm{unit}(x)$. ∎

Rule C5 has to work whether or not builders do. The next lemma says that the frontier never falls more than $X$ epochs behind the tiles that are due, which bounds the window. It also says that the main tiling becomes canonical again once the late certificates have all arrived.

**Lemma 2 (frontier).** Under C5, after every block $t$:

- (a) the main tiling tiles $[0,F(t))$, and $F$ is monotone;
- (b) $U(t)-X\le F(t)\le U(t)$;
- (c) every tile satisfies C4;
- (d) a fragment spans at most $X+1$ epochs, and fragments and unit tiles can be computed from the window when they are added;
- (e) if every schedule node with $b_v\le F(t)$ is available, the main tiling is canonical, and if every one with $b_v\le U(t)$ is available, then $F(t)=U(t)$;
- (f) the window holds entries of epochs that start less than $(1+X)L+2G+\phi+\Lambda+\Delta$ blocks before $t$, so under C6 it has at most $n_b$ times that many entries, of which at most $n_b(BL+G)$ per era carry a bridge;
- (g) if $BL\ge G+\phi+\Lambda+\Delta+XL$, then $f(h)=f_0(h)$ for all $h$.

At the default, the span in (f) is four epochs. The condition of (g) holds too, so the bridges reach back as far as the frontier, and a wallet never has to prove exclusion beyond it.

*Proof.* (a) Step (i) replaces either a run of tiles between two boundaries, or all tiles after the boundary $a_v$ by one that ends above $F$. Step (ii) appends at $F$. The loop ends, since each node enters once and (ii) raises $F\le U$.

(b) Every added tile ends at some $b_v\le U$. Step (ii) always has a candidate, because $\mathrm{unit}(F)$ qualifies when $U>F$. So the loop ends with $U-F\le X$. The choice in each step is unique, by Lemma 1(e) and the rule for ties.

(c) From $b_v\le U(t)$ we get $t\ge\mathrm{cl}(b_v)+\phi$. For a fragment, $v\in A(F)$ gives $[F,b_v)\subseteq I_v$.

(d) We have $U(t)\le U(t-1)+1\le F(t-1)+X+1$. A fragment ends by $U(t)$, and starts at or after $F(t-1)\ge f_0(t-G)$. The unit tile of $x$ becomes available at a block $t$ with $U(t-1)=x$, so $x\ge F(t-1)$ as well.

(e) Every tile of the main tiling belongs to a node $v$ and ends at $b_v\le F$. By Lemma 1(d), or because an extra node is one epoch long, $I_v$ lies inside one node of the canonical tiling. So no tile straddles a canonical boundary, and both ends of each canonical node $c$ are boundaries. Step (i) no longer applies, and its restriction on one-epoch tiles concerns only ends above $F$. Hence $c$ has entered. It could have been replaced only by a schedule node $c'\ne c$ with $`I_c\subseteq I_{c'}`$ and $`b_{c'}\le F`$. But such a $c'$ lies inside a canonical node that meets $I_c$, which is $c$ itself. Then the intervals are equal, and $c'=c$ by Lemma 1(e).

For the second claim, suppose that $`F<U`$. The main tiling is canonical by the first claim. The node $v[F+1]$ is the last node of the canonical tiling of $[0,F+1)$, and every present tile lies inside a node of that tiling, so $v[F+1]$ starts at a boundary. It has not entered, since $F$ is monotone. So step (i) still applies, a contradiction.

(f) For any height $t'$ we have $U(t')\ge\lfloor(t'-G-\phi-\Lambda)/L\rfloor$. By (b), the window's first epoch therefore starts at height

```math
Lf_0(t-G)\ge L(U(t-G-\Delta)-X)>t-2G-\Delta-\phi-\Lambda-L-XL.
```

An entry filed at $e$ lies in a block whose height is in $[eL,(e+1)L+G)$, which gives both counts.

(g) In the same way,

```math
f_0(h)\ge\lfloor(h-\Delta-G-\phi-\Lambda-XL)/L\rfloor\ge\mathrm{ep}(h)-B\ge Q\,\mathrm{era}(\mathrm{ep}(h))-B.
```

When an argument of $F$ is negative, the lower bounds in (f) and (g) are negative too, and hold trivially. ∎

**Lemma 3 (basic form).** A transaction in the basic form satisfies C1.

*Proof.* We have $`t\le h+G<(e+1)L+G`$, so $e$ is not closed. Since $F$ is monotone, $f(h)\ge f_0(h)\ge f_0(t-G)$. ∎

## 4. Trees and certificates

A lookup is worth something only if the path is genuine, the gap is real, and the tile holds what the chain holds. There is a lemma for each.

**Lemma 4 (paths).** Take a path of depth $D$ from $y$ to the root of a tagged tree of the same domain and depth. Either it yields a collision, or $y$ is a level-0 value of the tree. If $y$ is also presented as the hash of an input, then that input is the one that consensus hashed, or there is a collision.

*Proof.* The path's value at level $D$ is the root. Suppose that its value at a level $l\ge 1$ is one of the tree's values at that level. The triple that the path hashed either equals the tree's triple or collides with it. If they are equal, the path's value at level $l-1$ is one of the three children, and we descend in this way to level 0. Every level-0 value has a known input, which gives the last claim. In particular, an empty position has the known input of $`H_{empty}(0;0)`$, with which any other input for it collides. ∎

**Lemma 5 (sorted leaves).** If $\mathrm{NM}$ accepts a key against a canonical record, then the key is not in the tile, or there is a collision. Conversely, under C6, a witness exists for every key that is not in the tile and is neither 0 nor all ones.

*Proof.* By Lemma 4 the tile leaf is genuine, so $`u_i<\text{key}<u_{i+1}`$ for some $i$. The sequence is sorted, so every key of the tile is at most $u_i$ or at least $`u_{i+1}`$.

For the converse, $`u_0<\text{key}<u_{n+1}`$. Take the largest $i$ with $`u_i<\text{key}`$. Then $`i\le n<g\,3^D`$ and $`u_{i+1}>\text{key}`$, and both neighbors lie in tile leaf $\lfloor i/g\rfloor$. A tile receives entries from at most $QL+G$ blocks, so C6 gives $`n+1\le g\,3^{D_{max}}`$, and hence $`D\le D_{max}`$. ∎

Two lists of $n$ keys that differ in more than their order pass a certificate's product test at fewer than $n$ points. But the challenge $\gamma$ is computed from digests of the lists, so we must also show that a builder cannot choose the lists after seeing it. We do this in two ways: by rewinding, which needs only collision resistance of $H$, and more tightly for a random oracle.

**Lemma 6 (certificates).** Let an algorithm that makes $q_S$ queries to $S$ output a chain, with tiles of at most $`n_{max}`$ keys, and valid witnesses for its certificates. Let $`\varepsilon_{cert}`$ be the probability that some certified record is not canonical.

(a) For a collision finder that runs the algorithm twice,

```math
\varepsilon_{cert}\le\mathrm{Adv}^{cr}+\sqrt{q_S(\mathrm{Adv}^{cr}+n_{max}/|\mathbb{F}|)}.
```

(b) Let $H$ be a random oracle with $q$ evaluations in all, and let the digests $d_x$ place child digests on 256-bit word boundaries. Then

```math
\varepsilon_{cert}\le\frac{q_Sn_{max}}{|\mathbb{F}|}+\frac{4q^2+(Q+1)qq_S}{2^{256}}.
```

*Proof.* Take the first certificate whose record is not canonical. Its lists of entries are the chain's, or else a digest collides. If its two multisets of keys were equal, the sorted list would be the honest one, and the relation would give the canonical root. So without a collision, the witness has two different multisets of size $n$. The two monic products are then different polynomials, by unique factorization and because the embedding is injective. Their difference $P$ is nonzero, has degree below $n$, and has $P(\gamma)=0$. Call this event *success*, and its probability $\varepsilon$. Let $I$ be the index of the first query of $\chi$, counting the verifier's query among the $q_S$.

(a) Run the algorithm once. On success, run it again from just before the answer to query $I$, with fresh answers. Let $Y_i$ be the probability of success at index $i$, given the algorithm's randomness and the first $i-1$ answers. Both runs succeed at the same index with probability

```math
\sum_i\mathbb{E}[Y_i^2]\ge\sum_i\mathbb{E}[Y_i]^2\ge\varepsilon^2/q_S.
```

The two runs then share $\chi$. If their witnesses differ, we have a collision under a shared digest or root. Otherwise $P$ is the same in both, and the second challenge is a root of it. That challenge is uniform given the first run, so this has probability at most $`n_{max}/|\mathbb{F}|`$. Hence $`\varepsilon^2/q_S\le\mathrm{Adv}^{cr}+n_{max}/|\mathbb{F}|`$.

(b) Let Bad be the event that a new evaluation of $H$ returns a value that has already appeared: an earlier output, a 256-bit word of its own or an earlier input, or a digest or root inside an earlier query to $S$. There are at most $4q+(Q+1)q_S$ such values, which gives the second term. Without Bad, every evaluation needed to check the final witness was made before its output appeared in a parent's input or in $\chi$. So all of them were made before query $I$, and we can find them uniquely by descending the oracle's table from $\chi$. Thus $P$ is fixed before $\gamma$ is drawn, and a union bound over the $q_S$ queries gives the first term. ∎

With $q_S=q$, part (b) gives about 124 bits. It idealizes a function that circuits evaluate, so we use it only as the generic strength of a property of $(H,S)$, against algorithms that output witnesses. Part (a) does not idealize $H$, but rewinding is costly. At the generic strength for collisions its bound is about $\sqrt{q^3/2^{255}}$, which is 85 bits. Tiles that validators build need neither part.

## 5. No double spend

The argument is short once hashing is out of the way. If a note has two spends, each has proved exclusion up to its own target, so each is filed at or after the other's target. That puts the earlier one in the window, and makes the two close enough to share an identifier or a bridge.

**The game.** The adversary outputs a chain that is valid under C1 to C6, on any fork that it likes. It wins if extraction fails, or if the extracted witnesses show one of these events:

- (i) two spend slots have the same note leaf;
- (ii) the note leaf of a real slot is not a leaf that consensus appended with the same $(cm,\mu,amt,pos,\eta)$;
- (iii) the note leaf of a real slot is a proved leaf whose output did not hold a commitment with the same opening.

The first lemma says that the pointer cannot jump over an epoch.

**Lemma 7 (pointer).** If a real slot has $`s\le x<z`$, then some checked position has $`\alpha_i\le x<\beta_i`$.

*Proof.* Take the least $i$ with $z_i>x$. Then $i\ge 1$ and $`z_{i-1}\le x`$. So position $i$ is checked, with $`\alpha_i\le z_{i-1}\le x`$ and $z_i=\beta_i$. ∎

The second says that, without a collision, each hash in a witness means what it should. In particular, every checkpoint leads back to a real note.

**Lemma 8 (binding).** Fix a chain with valid witnesses and canonical admitted records, and with no collision among the evaluations made by consensus and the witnesses. Order the slots by block, transaction, part and position. Then:

- (a) real slots with the same note leaf have the same $mk$ and $s_0$, and real slots with the same $mk$ have the same note leaf;
- (b) if a real slot's source is not its birth, then there is an earlier checkpoint slot with the same note leaf, with $s'=s$, and with an anchor height at most its own;
- (c) events (ii) and (iii) do not occur, and the height of a slot's note leaf is at most the slot's anchor height;
- (d) each checked record was admitted at or below the anchor height, and the slot's key is not in that tile;
- (e) if two transactions, on the chain or not, have valid witnesses and the same $sd$, and the hypothesis on collisions covers their evaluations, then they have spend slots in the same places, with the same note leaves, keys $mk$ and salts.

*Proof.* (a) Equal $\lambda$ gives equal $(cm,\mu,amt,pos,\eta)$, then equal $(rcm,pk,val)$, then equal $(nk,ak)$, and so equal $mk$. Conversely, equal $mk$ gives equal $(nk,rcm,\lambda)$.

(b) We find a slot that emitted $ck(s)$. If the source is the previous slot, this is immediate.

If the source is the tree, then by Lemma 4 consensus appended a proved leaf with the string $ck(s)$, in a block $t'\le h$. By rule 5 that string was either a commitment, which would be a collision across tweaks, or emitted by a checkpoint slot of block $t'$, whose anchor is below $t'$.

If the source is a port, the slot is not in the first part, since C2 would then give the collision $`ck(s)=H_{empty}(0;0)`$. In a later part, C2 and rule 5 say that the string is either a hash under $`H_{port}`$, again a collision, or was emitted in the previous part, under the same anchor.

In each case, equal checkpoint strings give equal $(s,mk)$, and (a) gives the note leaf.

(c) If the source is the birth, use Lemma 4. A proved string that is a commitment cannot also be a checkpoint string, and has only one opening. For the other sources, induct through (b) and (a).

(d) By Lemma 4 the cover's digest is in the cover list at height $h$. Unwinding the hash chain from $y_K$ gives the same $K$ records. A checked record is not null, so it was admitted, and its $v$, $J$, $D$ and $\ell_v$ are genuine. Now apply Lemma 5.

(e) Equal $sd$ gives equal lists of input digests. Equal input digests give equal $m$, $\zeta$, $`y_{m'-1}`$ and $`\omega_{2m'}`$, and unwinding the hash chain gives equal $\omega_j$ for all $j$. A note leaf equal to $`H_{empty}(0;0)`$ would be a collision, so the spends are in the same places. The argument of (a) gives the keys. ∎

**Theorem 1 (no double spend).** The adversary wins with probability at most

```math
\varepsilon_{ext}+\mathrm{Adv}^{cr}+\varepsilon_{cert},
```

and $`\varepsilon_{cert}=0`$ if validators build all tiles. This holds for any $0\le B\le Q$, and even if identifiers, labels and tile keys collide. It assumes no finality, honesty or liveness, and of C5 it uses only that $F$ is monotone.

*Proof.* Outside the three events whose probabilities make up the bound, Lemma 8 applies, and it rules out (ii) and (iii). For (i), fix a note leaf, with key $mk$ and birth $s_0$.

*Step 1: no spend comes before the birth.* Every spend of the note is filed at some $e\ge\mathrm{ep}(h)\ge s_0$, by C1 and Lemma 8(c).

*Step 2: no spend lies behind a pointer.* Let a real slot with this note leaf move its pointer from $s$ to $z$. We claim that no spend of the note is filed in $[s_0,z)$, whether it comes earlier on the chain, comes later, or is this very slot. Induct on the order of slots, and let $x\in[s_0,z)$.

If $`x<s`$, the source is not the birth. Lemma 8(b) gives an earlier checkpoint slot whose pointer reached at least $s$, and the claim holds by induction.

If $x\ge s$, Lemma 7 gives a checked tile $(v,J)$ with $x\in J\subseteq I_v$. By C4, epoch $x$ was closed when the tile was admitted, and by C1 no block from then on files an entry at $x$. So a spend filed at $x$ would have put $\mathrm{Ext}(\mathrm{Pub}(mk,x),x,v)=\mathrm{Key}(mk,v)$ in the tile, which contradicts Lemma 8(d).

*Step 3: two spends conflict.* Suppose that spend 1 comes before spend 2 in the order of slots, and that spend 2 is in block $t$. Steps 1 and 2 give

```math
e_1\ge z_2\ge f_2^{*},\qquad e_2\ge z_1\ge f_1^{*}.
```

By C1, $e_1\ge f_0(t-G)$. So entry 1 is in the same transaction or in the window, from which it cannot have been dropped earlier, since $F$ is monotone.

If the two eras are equal, the entries conflict, because both are derived from $mk$. If $`\mathrm{era}(e_1)<\mathrm{era}(e_2)=j`$, then C1 gives $e_1\ge jQ-B\ge(j-1)Q$. So entry 1 is in era $j-1$, and carries the bridge $p_j$. If $`\mathrm{era}(e_2)<\mathrm{era}(e_1)`$, the same holds with the roles exchanged, using $`f_1^{*}`$. In each case C3 rejects entry 2. ∎

At the default parameters, C5 keeps the frontier so close that the era term of C1 never exceeds the frontier term. But Theorem 1 lets the frontier lag freely, and then both terms are needed. In that setting, a [model checker](../../code/sets/routed-nullifiers/native/check_rule.rs) for small configurations finds a double spend if the era term is dropped, or uses the anchor's epoch in place of the filing epoch. It also finds one if the frontier term is lowered by one, or is read at an anchor that may be more than $G$ blocks old. The port that the first part imports matters too. A free value would let an invented note be spent, and a bare constant would need preimage resistance.

It remains to show that an honest owner can spend, and with how many lookups. The distance that one slot is sure to cover is its *horizon*.

**Theorem 2 (completeness and horizon).** Let $`t-G\le h<t`$. Let a note be on the chain at height at most $h$, with a source that starts its pointer at $s$. Call the note *unblocked* if $\mathrm{Pub}(mk,\mathrm{ep}(h))$ conflicts with no entry in the window and, for each admitted tile $(v,J)$, $\mathrm{Key}(mk,v)$ is outside the tile and is neither 0 nor all ones.

Assume C6, canonical records, the condition of Lemma 2(g), room under the caps and in both the note tree and the cover list, and dummy entries that conflict with nothing. Then an unblocked note has a valid spend slot whose entry passes C3 in block $t$:

- (a) with no lookup, if $s\ge f_0(h)$;
- (b) with at most $K$ lookups, if the main tiling was canonical at height $h-\Delta$ and $f_0(h)-s\le(K-k_0)Q$;
- (c) after $i$ chained checkpoint slots, if it was canonical then and $f_0(h)-s\le(K-k_0+iK)Q$;
- (d) with no certificates at all, using $\lceil(f_0(h)-s)/K\rceil$ chained slots on unit tiles, if $K\le Q$ and $`s<f_0(h)`$.

*Proof.* Use the basic form. By Lemma 2(g) the target is $f(h)=f_0(h)=F(h-\Delta)$, which we write as $F$. For (a), skip every position.

Part (b) is the case $i=0$ of (c). Let $j=\mathrm{era}(F)$, and take the main tiling at height $h-\Delta$. It has at most $k_0$ inner tiles, all in era $j$. The hypothesis gives $\mathrm{era}(s)\ge j-K+k_0-iK$, so at most $(i+1)K$ of its tiles end after $s$. Every run of $K$ consecutive tiles is a listed cover. So each slot can check the next $K$ of these tiles in order, or take the last run and check those that remain. The tiles are contiguous and Lemma 5 supplies witnesses, so the pointer reaches $F$ within $i+1$ slots.

For (d), $U$ grows by single steps, so for every $b\le U(h-\Delta)$ the last $K$ unit tiles that end by $b$ were listed. Also $F\le U(h-\Delta)$. Since $K\le Q$, each such cover touches at most two eras. ∎

At the default, the horizon is $2Q=252$ epochs, and each chained slot adds seven eras, or 8.6 years. On unit tiles a slot covers only seven epochs. So without builders a spend is more costly but still possible, as long as its slots fit in a block and someone serves the tiles since the note's birth or last checkpoint. Nothing in the rules makes certificates arrive on time, and section 9 estimates the capacity that builders would need.

## 6. No blocking

Theorem 2 lets an owner spend a note that is unblocked. Could someone else block it? They might copy the entry of a dropped spend, but an entry must come with a proof that it was derived from a key. Even the note's own key is of no direct use, since a spend needs authorization and dummy keys are hashed under another tweak. What remains is to search for a different key whose entry matches the note in the $\kappa$ bits that a tile keeps.

The cost of that search depends on how many notes the attacker can aim at. An attacker who knows a wallet's $nk$ can pay that wallet, and compute the identifiers of the notes that it makes. If it could try out as many notes as it liked, it would need only a birthday collision, at about $2^{\kappa/2}$ evaluations. The block salt is there to prevent this. A note has no key until its block is mined, so each mined block yields at most $n_b$ targets.

### The game

The challenger runs the consensus rules, and honest wallets that follow W1, W2, W4 and W5. The adversary plays all miners, builders, servers and other users, through these oracles.

- *Chain* replaces the current chain by a valid one. The new chain must keep all but at most the last $\phi$ blocks of every earlier current chain.
- *Mine* takes a whole block that meets C6, with its parent, and returns a fresh uniform 256-bit salt $\eta$. Chains consist of mined blocks, and there are at most $n_h\le q$ calls.
- *Address* returns a $pk$. Each $ak$ belongs to one wallet.
- *Adopt* gives a wallet a leaf of the current chain and its path within the block. It also gives an opening of the adversary's choice, or names an honest output. The wallet checks the leaf and adopts the note. Notes are identified by $(x,\mu,amt,pos,\eta)$, and a second adoption is ignored. The same oracle supplies the paths of checkpoint leaves.
- *Sync* makes a wallet send queries, which the adversary answers.
- *Tx* names slots, modes, outputs, values $`(h,e,f^{*})`$ that are valid for the next block, and the other signed data. An output string in that data is named by its place, and the wallet fills it in. One wallet builds all parts, computes $sd$, authorizes it under the keys $ak$ of the notes that it spends, and hands the transaction to the adversary, or else returns failure. We then say that $sd$ is *authorized for* those notes. Outputs to honest wallets use a uniform hidden $rcm$.
- *Reveal* returns a chosen $nk$, $rcm$, $\rho$, $\zeta$, decoy key, port key or issued $\sigma$. It models what a delegated prover learns.

Mine stands for proof of work. Its limit $n_h$ counts the valid headers ever hashed with $S$, published or not, whose blocks can still lie on a current chain. Like $\phi$, it is an assumption about mining power. Adopt stands for the retrieval of positions and paths, so the game does not model what that retrieval leaks. Memos are ideal too, and $ak$ and $\sigma$ do not depend on this layer's secrets.

A note is *retired* on a chain if an accepted transaction has an $sd$ authorized for it. Wallets treat a retired note as spent at that transaction's epoch. A note is *blocked* if, for some filing epoch that is valid in the next block, it fails to be unblocked in the sense of Theorem 2. One bad tile is enough for this, even if other tiles cover the same epochs. The adversary wins as soon as:

1. an adopted note that is not retired is blocked;
2. an admitted record is not canonical; or
3. a transaction filed at $e$ retires a note, but does not contain $\mathrm{Pub}(mk,e)$.

We need two more errors. The first, $`\varepsilon_{auth}`$, is for forged authorization. In the game with simulated proofs, it bounds the probability that an extracted spend slot satisfies $\mathrm{Auth}(ak,sd;\sigma)$ for an honest $ak$ and an $sd$ that was never authorized under it.

The second, $\mathrm{Adv}^{hit}$, is for the search. It is the probability of winning the *game given witnesses*, which has no proofs and so measures a property of $H$ alone. There the adversary can win only by event 1. It must also output valid witnesses for all accepted parts that no wallet made, the records must be canonical, and no spend slot on the chain may have the blocked note as its note leaf.

For some notes the search is hard with no limit on mining. Call a note *eligible* if its $nk$ or its $rcm$ was hidden when it was adopted. This leaves out change made through a delegated prover, a revealed note that is mined again after a reorganization, and a payment from a sender who knows $nk$. An eligible note is *exposed* in era $j$ once an entry that shows its $p_j$, as identifier or bridge, is handed out, or once both $nk$ and $rcm$ are known.

### The bound

A query reveals part of a note's tile key, but it comes too late to help an attacker, because the tile is already final. In the next lemma, an *occurrence* is an entry at a given index of a given block.

**Lemma 9 (order of events).** An occurrence filed at $e$ first appears on a current chain before any query for a node $v$ with $b_v>e$. After a query for $v$, every transaction handed out is filed at some $e'\ge b_v$, and all current chains agree on the leaves born and the entries filed below $b_v$.

*Proof.* Let the first query for $v$ be made on the chain $C$. By W1 and C4, its tip is at least $\mathrm{cl}(b_v)+\phi$, so every later chain shares the blocks of $C$ up to height $\mathrm{cl}(b_v)$. These blocks hold all entries filed, and all leaves born, below $b_v$. So such an occurrence on a later chain was already on $C$. Later tips are at least $\mathrm{cl}(b_v)$, so all epochs below $b_v$ are closed for the next block. ∎

**Theorem 3 (no blocking).**

(a) The adversary wins with probability at most $`\varepsilon_{zk}+\delta`$, where

```math
\delta=\varepsilon_{se}+\varepsilon_{auth}+\varepsilon_{cert}+\mathrm{Adv}^{cr}+\mathrm{Adv}^{hit}
```

bounds the game with simulated proofs.

(b) Let $H$ be a random oracle, and let $q$ count the evaluations by all parties, including those that check witnesses. Let there be $n_s\le q$ secrets, $u$ adopted notes, $n_E$ occurrences ever on a current chain, and $\nu$ nodes in the chain's life. Let at most $\xi\le u$ notes be exposed in any one era. Then, whatever $n_h$ is, the game given witnesses is won on an eligible note with probability at most

```math
\frac{Nq\xi+(W+1)\,u\,n_E+2u\nu}{2^{\kappa}}+\frac{q^2+2qn_s}{2^{256}}.
```

(c) In the same model, let $\xi'=\min(q,n_hn_b)$. Then for all notes, eligible or not,

```math
\mathrm{Adv}^{hit}\le\frac{(Nq+2\nu)\,\xi'}{2^{\kappa}}+\frac{3q^2+q}{2^{256}}.
```

(d) If a call to Mine costs no more than an evaluation, our design has a birthday attack. By trying about $2^{\kappa/2}$ notes and as many dummies, an adversary wins on an ineligible note with constant probability.

The leading terms of (b) and (c) have the same shape. The adversary tries $q$ keys against $\xi$ or $\xi'$ targets, and each pair can match at any of the $N$ nodes of an era.

*Proof.* (a) The challenger can test for a win, and only true statements are simulated, so simulating the proofs costs $`\varepsilon_{zk}`$. Extract at the first win. A part whose statement a wallet made keeps the wallet's witness. Exclude the events of $`\varepsilon_{se}`$, $`\varepsilon_{auth}`$ and $`\varepsilon_{cert}`$, and any collision among the evaluations of consensus, wallets and witnesses. Then event 2 does not occur.

Suppose that an accepted transaction has an $sd$ authorized for a note. Lemma 8(e), applied to it and to the wallet's transaction, gives it a spend slot with that note's key. So event 3 does not occur. Conversely, suppose that a spend slot has an adopted note as its note leaf. Then it has the note's $ak$, so the owner authorized $sd$. By Lemma 8(e) the owner's transaction spends the same note, which is therefore retired. So the win is by event 1, on a note that no slot spends, and the adversary, together with the simulator and the extractor, wins the game given witnesses.

(b) *Step 1: hide the keys.* The secrets are $nk$, $\rho$, $\zeta$, each hidden $rcm$, the decoy and port keys, and the keys $mk$ and $`mk^{*}`$ of eligible notes and honest dummies. A key $mk$ is hidden while $nk$ or $rcm$ is, and $`mk^{*}`$ while $\rho$ is.

Consider a game $G'$ in which wallets draw $mk$ at adoption, and answer their evaluations under a hidden secret from a private table for that secret. A table is copied into the oracle when its secret is revealed, and the evaluation that defines $mk$ is copied once both $nk$ and $rcm$ are known. Let Bad be the event that two secrets are equal, or that any other evaluation, made at any time before a secret is revealed, has that secret in the key slot or in the first half of the message. Let Col be a collision.

Wallets use secrets only under tweaks that trees and digests do not use, and without Col distinct notes have distinct $\lambda$. So the two games agree until Bad or Col. In $G'$ a secret is uniform and independent of the adversary's view until it is revealed. So Bad has probability at most $(n_s^2/2+2qn_s)/2^{256}$, and Col at most $q^2/2^{257}$.

We also let wallets ignore hits for eligible notes. By W4, a hit matters only when a slot for an unretired note needs a record that is admitted on the current chain. By Lemma 4, either Col has then occurred or the note is already blocked, so the first blocking of an eligible note is unchanged. Now a value in an eligible note's table affects the view only when it is shown.

*Step 2: describe a win.* A tile key is a sentinel with probability $2\cdot 2^{-\kappa}$ for each note and node. In any other win, an occurrence $E=\mathrm{Pub}(mk',e)$ blocks the note. Here $mk'\ne mk$, since a dummy key equal to $mk$ would be a collision across tweaks, and by Lemma 8(a) a spend slot with key $mk$ would have the note as its note leaf.

If $E$ blocks a tile, then $\mathrm{Key}(mk',v)=\mathrm{Key}(mk,v)$ for some $v\in A(e)$. If it causes a conflict, then the identifiers are equal for an era whose identifier $E$ shows. Since $`\kappa\le n_{id}`$, the same equation then holds for that era's node. In both cases $v$ is one of at most $W+1$ nodes fixed by $e$, the value $\mathrm{Key}(mk',v)$ can be read from $E$, and $b_v>e$. Let $j$ be the era of $v$, whose era node also ends after $e$, and let $`t^{*}`$ be the time when the occurrence first appears. By Lemma 9, no prefix of the note's $r_v$ or $p_j$ was queried before $`t^{*}`$.

*Step 3: notes not exposed in era $j$ at $`t^{*}`$.* No entry has shown $r_v$ or $p_j$ either, since an entry that shows $r_v$ shows $p_j$. So $\mathrm{Key}(mk,v)$ is uniform given the view at $`t^{*}`$, even for a note adopted later. A union bound over occurrences, notes and nodes gives $(W+1)un_E2^{-\kappa}$.

*Step 4: notes exposed at a time $`t_x\le t^{*}`$.* For a key $k$, let the *era table* $\mathcal{T}(k,j)$ hold its identifier and labels for era $j$. Each evaluation touches at most one era table. Fix the $a$-th table touched, first at time $t'$, the $b$-th note exposed in that table's era, and the $c$-th node of the era, where $a\le q$, $b\le\xi$ and $c\le N$. In a win, this table $\mathcal{T}(mk',j)$ is not the note's.

If $`t'<t_x`$, draw all of $\mathcal{T}(mk',j)$ at $t'$. Just before $t_x$ the note's key for $v$ has not been shown, so it is uniform. Otherwise draw the note's table at $t_x$, and then $\mathcal{T}(mk',j)$ is fresh at $t'$. Either way the tile keys agree with probability $2^{-\kappa}$, and a union bound gives $Nq\xi 2^{-\kappa}$.

(c) We use no secrecy here, and count the possible targets instead. Sample $H$ lazily in the game given witnesses. Let Early be the event that a new evaluation returns an earlier output or a 256-bit word of its own or an earlier input, or that Mine returns a salt found in an earlier input to $`H_{leaf}`$. It has probability at most $(2q^2+q+qn_h)/2^{256}$.

Call a first evaluation $`H_{mk}(nk;rcm\Vert\lambda)`$ a *candidate* if three things have happened by then: $`H_{leaf}`$ has returned $\lambda$ on an output of a mined block, some $`H_{cm}(rcm;pk\Vert val)`$ has returned that output's string, and some $`H_{pk}(nk;ak)`$ has returned $pk$. Suppose that Early does not occur. Then each mined output has at most one candidate, so by C6 there are at most $\xi'$. The key of every adopted note comes from a candidate, because $\lambda$, $cm$ and $pk$ were each returned before they were used as inputs, and $\eta$ was drawn before the leaf was hashed. And no era table of that key was touched before the key was returned.

A win is as in step 2 of (b). Sentinels give $2\nu\xi'2^{-\kappa}$. Otherwise fix the $a$-th table touched, the $b$-th candidate and the $c$-th node of that table's era. Draw the whole table when it is first touched, and all tables of the candidate's key when that key is returned. The keys differ and the later draw is fresh, so the tile keys agree with probability $2^{-\kappa}$. A union bound gives $Nq\xi'2^{-\kappa}$.

(d) An adversary that knows $nk$ mines $M/n_b$ private blocks, each with $n_b$ payments to the victim. It computes $`[p_j]_{\kappa}`$ for these $M$ leaves, at up to four evaluations each, and for $M$ values of $\rho$, at two each. At $M=2^{\kappa/2}$, the two lists have a match with constant probability. The adversary publishes the matching block and files the dummy entry in era $j$. That era's tile then holds the note's key. ∎

Parts (a) and (c) use one wallet rule only, the last clause of W5: a wallet authorizes $sd$ after recomputing its input digests. They need step 2 of (b) without its last sentence, and so do not need Lemma 9. Hence they also hold for a wallet that has lost or rolled back its files, and breaks W1, W2 or W4. The error $`\varepsilon_{auth}`$ is then that of the authorization layer under the same loss.

The game protects notes, and not the dummy entries that Theorem 2 assumes to be free of conflicts. While $\rho$ is hidden, the proof of (b) bounds such a conflict too, if honest dummy keys are counted in $u$ and $\xi$. But a delegated prover knows $\rho$, and can file the dummy entry itself, since that needs neither authorization nor a lookup. While the copy is in the window, rule C3 rejects any proof filed in its era that keeps $\rho$, as W5 asks, and the copy can be filed again later. The wallet can draw a new $\rho$ under the same signature, but this shows whoever saw both proofs that the slot was not a spend.

### Are 184 bits enough?

We [evaluate the bounds](../../code/sets/routed-nullifiers/costs.py) at 50,000 transactions per second. Reveal can expose a note in every era, so in (b) we take $\xi=u$.

| Notes | Limit | $\kappa$ | Evaluations at which the leading term reaches 1 |
|-|-|-|-|
| eligible | $u=2^{45}$ adopted notes | 184 | $2^{131.5}$ |
| all | $n_h=2^{24}$, or 40 years of blocks | 184 | $2^{129.7}$ |
| all | none | 184 | $2^{88}$ |
| all | none | 256 | $2^{124}$ |

In the first two rows the short keys are not the weakest link. The terms for 256-bit digests reach 1 sooner, at about $2^{128}$ in (b) and $2^{127.2}$ in (c).

The first row puts no limit on mining, but $u$ counts adoptions on every fork. A miner who could replace the newest blocks at will could have wallets adopt notes without end, and the bound would fall to the third row. If wallets adopt only leaves with at least $\phi$ blocks above them, each adopted note lies on all later chains. Then $u$ is at most $n_b$ times the height of the chain, and $2^{45}$ covers ten years of full blocks. Consensus hashes each occurrence into a digest $d_x$ as it arrives, at 0.75 evaluations that count in $q$. So $n_E\le 4q/3$, and the term in $un_E$ adds at most 4.4% to the leading one.

The second row gives mining and hashing separate budgets. Suppose instead that a header costs $2^d\ge n_b$ evaluations, and that all $q$ may go to mining. The leading term then reaches 1 at $q=2^{76.8+d/2}$. For $`d<100`$, a miner with that budget outmines the whole chain, and so also violates the bound $\phi$ on reorganizations.

The third row applies if nothing bounds $n_h$, as under proof of stake. It also applies without the block salt, when the proof of (c) must count every first evaluation of $`H_{mk}`$ as a candidate. It falls short of profile P1, and it is nearly tight. In the attack (d) on our design, let $M_1$ notes at four evaluations each meet $M_2$ dummies at two. One match in an era tile is expected at $M_1M_2=2^{\kappa}$, and $4M_1+2M_2$ is then at least $2\sqrt{8}\cdot 2^{\kappa/2}=2^{94.5}$. Such a hit lasts. A pair can also match at any of the $N$ nodes of the era, so by a heuristic count one hit in some tile is expected at $M_1M_2=2^{\kappa}/N$, or $2^{90.7}$ evaluations. The labels add little to this, since they are needed only for the $2^{27.5}$ pairs whose identifiers already agree in $\kappa-\ell_4=149$ bits. The repair is the last row, with $\kappa=256$ and $g=2$, and section 9 gives its cost.

For quantum attackers we have only estimates. The search bound of [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) is about $8q^2N\xi/2^{\kappa}$ here. It suggests $2^{64.2}$ and $2^{63.3}$ queries for the first two rows, against $2^{62.5}$ for a 128-bit key, where the bound is $8q^2/2^{128}$. For the third row, the generic collision search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) suggests $(2^{\kappa}/N)^{1/3}$ to $2^{\kappa/3}$, or $2^{59}$ to $2^{61}$.

A close relative does have quantum bounds. The [registry design](../systems/registry-specification.md) builds a whole payment protocol on these rules, with full-width tile keys and conflicts on identifiers alone. Theorem 5 of [its quantum analysis](../quantum-proofs/quantum-layer-ledger-bounds.md) bounds double spending and blocking given witnesses, for ideal oracles and validator-built tiles. It takes two facts about the listing of tiles as hypotheses and theft as a term, and a lemma and a proposition there supply both for that design, while its constants and eras stay fixed. The proposition covers notes whose keys all stay on uncorrupted signing devices, with the signature checked inside the wallet proof, under a few rules added to the design and with the devices' other hashes as random oracles, and it leaves out faults and timing.

## 7. Forward privacy

A lookup made now should not help a server to recognize a spend made later. We call this *forward privacy*. The notion comes from searchable encryption, where an update must stay hidden from a server that has seen earlier queries. [Wang and Chow](https://eprint.iacr.org/2019/497), who call it forward security, cite Stefanov, Papamanthou and Shi for it, and Bost for its formal definition.

A wallet's identifiers and labels are PRF outputs under its secrets, so they should tell an observer nothing except where one is repeated. The observer also sees the times and shapes of the wallet's messages. We first show that this is all, and then ask which repeats occur.

**The game.** The real world is that of section 6, without Reveal. A *point* is a place at which a wallet evaluates the PRF: the name of a secret, and an input $(\tau,m)$. A label in an entry and a prefix of that label in a query, for example, show the same point. The points that can be shown are addresses, hidden commitments, identifiers, bridges, labels, pads, checkpoint strings, port hashes and input digests. The digest $sd$ is computed from shown strings. Memo ciphertexts and public authorization data belong to other layers.

The *leakage* $\mathcal{L}$ lists:

- for each message that a wallet sends, its time and connection;
- for a query, the record and the length of the prefix;
- for a call to Tx, whether it returns a transaction, $`(h,e,f^{*})`$, the other signed data as the call names it, the numbers of parts, slots and outputs, the public amounts, and the outputs opened to the adversary;
- for each shown field, its length and a *serial number*, which is equal for two fields exactly when they show the same point.

In the ideal world the same wallet code runs, with three changes. Hits are treated as successful lookups, proofs are simulated, and each string that the wallet shows comes from a simulator that receives only $\mathcal{L}$.

**Theorem 4 (privacy).** The real and ideal views can be distinguished with advantage at most

```math
\varepsilon_{zk}+\delta+2\mathrm{Adv}^{cr}+2\mathrm{Adv}^{prf}.
```

Hence two sequences of calls with the same leakage can be distinguished with at most twice this advantage.

The blocking error $\delta$ appears because a wallet whose note is blocked fails visibly. Without Reveal all notes are eligible, so Theorem 3(b) bounds $\mathrm{Adv}^{hit}$ here, whatever $n_h$ is.

The theorem says nothing once a secret of an honest wallet is revealed, as to a delegated prover. Nor does the past then stay hidden. Whoever later learns $nk$ and a note's $rcm$ can compute $mk$ from the note's leaf, and recognize all of its entries and the queries made for it.

*Proof.* We pass through five games.

Game $G_1$ simulates the proofs, at cost $`\varepsilon_{zk}`$.

Game $G_2$ ignores hits. By W4 it agrees with $G_1$ until a slot for an unretired note needs an admitted record whose answer was a hit. By Lemma 4, the record is then not canonical, or the key is in a genuine tile leaf, or there is a collision. The first two are wins in section 6, so this step costs $\delta+\mathrm{Adv}^{cr}$. An accepted answer without a hit gives the wallet its witness (section 2.4). So from here on, the control flow depends only on the calls, the chain, the accept bits and the shown strings.

Game $G_3$ replaces $H(nk;\cdot)$ and $H(\rho;\cdot)$ by random functions. These keys are used only in the key slot, so this costs $\mathrm{Adv}^{prf}$.

Game $G_4$ draws $mk$ independently for each note. It agrees with $G_3$ unless two notes share $\lambda$, which costs $\mathrm{Adv}^{cr}$.

Now $mk$, $`mk^{*}`$, $mk^{\circ}$, $\zeta$, the decoy keys and each hidden $rcm$ are independent, uniform and used only in the key slot. Game $G_5$ replaces their functions by random ones, at cost $\mathrm{Adv}^{prf}$. Each shown field is then a prefix of an independent uniform 256-bit value attached to its point. This is the ideal world, with a simulator that keeps one such value for each serial number. ∎

Parts (a) to (c) of the next lemma limit the repeats that involve entries. Part (d) bounds the size of an answer, and part (e) says when decoys hide what a wallet holds.

**Lemma 10 (what the pattern contains).**

- (a) A point that was queried is never shown in a later entry.
- (b) Let just one spend entry be handed out for a note, filed at $e$, and let it be on the current chain whenever a node with $b_v>e$ is queried. Then each serial number of that entry occurs only once, as for a dummy or checkpoint entry that is handed out once.
- (c) Two entries of one key that are filed at least $Q+B$ epochs apart share no point.
- (d) In the ideal world, take a query with an $\ell$-bit prefix to a tile of $n$ keys, on a point that was never shown before. It matches $n/2^{\ell}$ keys in expectation, and more than $y$ keys with probability at most $n/(y2^{\ell})$.
- (e) Let a wallet follow W3. Suppose that each of its notes is mined after the wallet is created, and adopted before the first query for any node with $b_v>s_0$, and that no node has more than $n_w$ notes to query. Then all tiles of one node are queried on the same $n_w$ points. So the pattern of serial numbers among the wallet's queries depends only on the chains, the times of syncs and the accept bits. After a completed sync, the wallet holds an answer for every unretired note and every tile of the main tiling with $b_v>s_0$.

*Proof.* (a) After a query for $v$, Lemma 9 says that entries are filed at some $e'\ge b_v$. Such an entry shows pads, and points of nodes that end after $e'$, so it does not show the point of $v$. If reorganizations can be deeper than $\phi$, W2 enforces the claim directly.

(b) An entry's points occur only in entries and queries. Apart from pads they belong to nodes with $b_v>e$, which W4 forbids querying for this note.

(c) Let the entries be filed at $`e<e'`$, and let $j=\mathrm{era}(e)$. They share no pad, and can share a label only within an era. If $\mathrm{era}(e')=j$, then $`e'-e<Q`$. Otherwise they share an identifier only if the first has a bridge and $\mathrm{era}(e')=j+1$, and then $`e'-e\le(j+2)Q-1-((j+1)Q-B)<Q+B`$.

(d) The prefix is uniform and independent of the tile. Use linearity of expectation and Markov's inequality.

(e) The notes queried for $v$ are those born below $b_v$ and not spent below $b_v$. By Lemma 9 this set is fixed from the first query for $v$ on, and so are the decoys. Different nodes have different points. A tile that entered before the wallet was created has $b_v\le s_0$ for all the wallet's notes, as in Lemma 9. Every other tile of the main tiling has been answered, and an unretired note born below $b_v$ is in its set. ∎

### What leaks

Theorem 4 hides nothing that $\mathcal{L}$ determines. Rules W3, W6 and W7 are there to make $\mathcal{L}$ uninformative, and they leave these cases.

1. *Syncs.* The tiles that a wallet requests show when it last synced. A fragment and the whole tile of one node repeat the wallet's queries, which links two sessions, and censoring certificates forces fragments. Under the conditions of Lemma 10(e), the repeat does not date spends or receipts. A wallet that loses its cache repeats its queries for every tile of the main tiling that it had fetched.
2. *Dropped transactions.* Two entries of one note can be linked within $Q+B=129$ epochs, and a miner can provoke the second by dropping the first. Two proofs of one transaction also share $sd$, at any distance. And a dropped entry filed at $e$ has shown the note's point for $v[e+1]$, the schedule node that ends with that epoch. A server can link a query on this point to the dropped entry, however late the query is made. Rule W4 forbids the query only if a spend filed at $e$ or earlier is mined, so a retry filed at $e+1$ does not help, even if it is mined at once. That is why W6 keeps the epoch. Censorship defeats it by lasting until $e$ closes, which for a spend at the very end of the epoch takes only $G=512$ blocks.
3. *Refused service.* If an eager wallet is refused old tiles and still pays, it shows that its note is young or its answers are cached. A tile that is certified and then withheld has the same effect. Whether a patient wallet pays depends only on the time and the answers, but it needs a server even to spend a young note.
4. *Shape.* A transaction shows its numbers of inputs and outputs. Beyond the horizon, the number of slots is correlated with a note's age.
5. *Departures from the routine.* It shows when a wallet has more than $n_w$ notes, gets a memo late or uses covers of unit tiles, and when a reorganization moves an input. Rules W2 and W6 need files that a restored wallet or a second device lacks.
6. *Timing.* The delay between lookups and a spend is visible.
7. *Receipts.* A leaf's position, block salt and path are fixed only after the memo is written. So each receipt, and each checkpoint left on chain, needs one retrieval that hits, which the game treats as ideal.

For a random oracle, the PRF terms of Theorem 4 are about $qn_s/2^{256}$. Ten years at the higher load have $2^{43.8}$ transactions, each with about five secrets (two keys $mk$, two values $rcm$ and a salt $\zeta$). With $n_s=2^{46}$, the search bound in section 6 [suggests](../../code/sets/routed-nullifiers/costs.out) $2^{103.5}$ quantum queries for these terms, in either profile as long as the secrets have 256 bits. By the same count, the $2^{128}$ at which profile P2 aims would need secrets of about 305 bits.

## 8. Bounds in the label-lookup model

Could a cleverer schedule use fewer lookups, heal sooner, or get by with shorter labels? We can answer for a model that keeps only the routing.

**The model.** The epochs are $0,\ldots,T-1$. Each node has a table, which is ready with no delay, and validators keep a window of one epoch. An entry filed at $i$ is written to the tables of a set $A(i)$ of at most $W$ nodes. A spend at $j$, of a note born at 0, reads the tables of a set $R(j)$ of at most $K$ nodes, in one proof. It sends each table the note's label for that node, which anyone can derive from any entry of the note that is written to the node. Both sets depend only on the epoch. Let $\epsilon_v$ be the probability that two independent notes have the same label for $v$.

The model has one requirement for safety and one for privacy.

- **(S)** $A(i)\cap R(j)\ne\emptyset$ for $`i<j`$. Otherwise a spend at $i$ leaves the tables read at $j$ unchanged, and the note can be spent again.
- **(P)** $A(i)\cap R(j)=\emptyset$ for $i\ge j$. Otherwise comparing labels links a query to the later entry, with advantage $1-\epsilon_v$.

PIR, proofs made by servers, checkpoints, and writes that depend on a published age class are all outside this model.

### Writes, reads and healing

Pairs of sets that meet in this triangular pattern are well known in combinatorics. The bound on their number is the skew form of [Bollobás](https://doi.org/10.1007/bf01904851)'s theorem, due to [Frankl](https://doi.org/10.1016/s0195-6698%2882%2980025-5) and to [Kalai](https://doi.org/10.1007/bf02761162).

**Lemma 11 (skew set pairs).** Let $|A(i)|\le W$ and $|R(j)|\le K$. If $A(i)\cap R(j)\ne\emptyset$ for $`i<j`$, and $A(j)\cap R(j)=\emptyset$ for all $j$, then $T\le\binom{W+K}{K}$.

*Proof.* Give each node $x$ a distinct rational $t_x$, and let $t_0$ be a rational different from all of them. Regard the polynomial $`a_i=\prod_{x\in A(i)}(Y-t_x)`$ as a vector of $W+1$ coefficients. Then

```math
f_j(a)=a(t_0)^{K-|R(j)|}\prod_{x\in R(j)}a(t_x)
```

is a homogeneous polynomial of degree $K$ in the coefficients of $a$. We have $f_j(a_i)=0$ for $`i<j`$, and $f_j(a_j)\ne 0$. If $\sum c_jf_j=0$ and $j$ is least with $c_j\ne 0$, then evaluating at $a_j$ gives $c_jf_j(a_j)=0$, a contradiction. So the $T$ polynomials $f_j$ are independent, in a space of dimension $\binom{W+K}{K}$. ∎

**Theorem 5 (writes, reads, healing).**

- (a) In the model, $T\le\binom{W+K}{K}$. The segment $\mathcal{B}(0,W,K)$, with $R=\mathrm{Cov}$, attains this.
- (b) Say that a scheme *heals in $\theta$ epochs* if two entries of one note, filed at least $\theta$ apart, can be linked only with advantage below $1-\max_v\epsilon_v$. Such a scheme has $|R(j)|\ge j/\theta$.

*Proof.* (a) The bound is Lemma 11. By Lemma 1(a) and (b), the segment has sets of the right sizes and $\mathrm{Cov}(j)$ tiles $[0,j)$, which gives (S) and (P).

(b) If $v\in A(i)\cap A(i')$, then comparing the labels for $v$ links the two entries with advantage $1-\epsilon_v$. So $`|i-i'|<\theta`$, and $v$ is written in at most $\theta$ epochs. By (S), the nodes of $R(j)$ must between them be written in all $j$ earlier epochs. ∎

Our schedule is not optimal for (a). With $(W,K)=(5,7)$ it guarantees 252 epochs for any birth, whereas a single segment would span $\binom{12}{5}=792$ and then end. For (b), which concerns only links between entries, our schedule has $\theta=Q+B$ and reads at most $k_0+j/Q$ tiles. At the default that is $5+j/126$, against the bound of $j/129$. So the count grows at nearly the least rate possible for this healing time, with five lookups extra.

The era length thus trades lookups against healing. At the other extreme, $Q=B=1$, an entry is an identifier for its epoch and a bridge to the next. That is a pair of epoch nullifiers, with $\theta=2$.

Part (b) speaks of the worst case, and the same count bounds an average. Let $\Psi(i)$ be the number of later epochs $i'$ with $A(i)\cap A(i')\ne\emptyset$, at which a retry can be linked to an entry filed at $i$. Let $\alpha\ge 0$ be nonincreasing weights on the epochs, such as the chance that the note is spent in each, if that falls with age. Then for every $j$,

```math
\sum_{i<j}\alpha(i)\Big(\Psi(i)+\frac{1}{2}\Big)\ \ge\ \frac{1}{2K}\Big(\sum_{i<j}\sqrt{\alpha(i)}\Big)^2.
```

To see this, use (S) to assign each $`i<j`$ to one node of $A(i)\cap R(j)$. This splits $[0,j)$ into at most $K$ sets $\mathcal{I}$, and $\Psi(i)$ is at least the number $\psi(i)$ of later epochs in the same set. Since $\sqrt{\alpha(i)\alpha(i')}\le\alpha(i)$ for $`i<i'`$, we have $`\big(\sum_{i\in\mathcal{I}}\sqrt{\alpha(i)}\big)^2\le\sum_{i\in\mathcal{I}}\alpha(i)(1+2\psi(i))`$. Now sum over the sets, and apply the Cauchy–Schwarz inequality to the left side. With $\alpha=1$, the mean of $\Psi(i)$ is at least $j/(2K)-\frac{1}{2}$.

### Shorter labels

One might pack the four labels into fewer bits, say by deriving them from a short seed. But then they are correlated. A server can test a queried label against the labels of longer intervals, which the eventual spend still shows.

**Theorem 6 (label bits).** Let the nodes $v_1,\ldots,v_W\in A(e)$ be written over intervals with ends $`b_1<\ldots<b_W<T`$, and have collision probabilities $\epsilon_1,\ldots,\epsilon_W$. Let an entry filed at $e$ be a pair $(s,y)$, where $y$ has $n$ bits and $s$ can be derived from every entry of the note filed in $[e,b_W]$. Suppose that

```math
n\le\sum_i\log_2(1/\epsilon_i)-2.
```

Then for some $i$, an algorithm that derives $W2^n$ labels can tell whether a label for $v_i$ and an entry filed at $b_i$ come from the same note, with advantage at least $1/(2W)$.

*Proof.* Let $Z_s$ be the set of tuples of labels derived from $(s,y)$, over all $y$. It has at most $2^n$ elements, and our test is whether a tuple lies in it. In the hybrid $`\mathcal{H}_i`$, the labels $r_1,\ldots,r_i$ come from $i$ independent notes, and $`(r_{i+1},\ldots,r_W,s)`$ comes from one more. In $`\mathcal{H}_0`$ the test always passes. In $`\mathcal{H}_W`$ the tuple has a product distribution $\pi$ that is independent of $s$, and Cauchy–Schwarz gives

```math
\pi(Z_s)\le\Big(|Z_s|\sum\pi^2\Big)^{1/2}\le\Big(2^n\prod\epsilon_i\Big)^{1/2}\le 1/2.
```

So some step from $`\mathcal{H}_{i-1}`$ to $`\mathcal{H}_i`$ has a gap of at least $1/(2W)$. Take a label $r$ and an entry filed at $b_i$. For $k>i$ we have $`a_{v_k}\le e<b_i<b_k`$, so the entry yields $`r_{i+1},\ldots,r_W`$ and $s$. Sample $`r_1,\ldots,r_{i-1}`$ from fresh notes, set $r_i=r$, and run the test. This is $`\mathcal{H}_{i-1}`$ if the label and the entry come from one note, and $`\mathcal{H}_i`$ otherwise. ∎

Labels cannot collide too often, because a lookup in a table of $n_i$ independent notes returns $n_i\epsilon_i$ entries on average. Answers of $\beta$ entries therefore need $\epsilon_i\le\beta/n_i$. At the first epoch of an era, our four inner nodes are 1, 6, 21 and 56 epochs long. We apply the theorem to these, with $W=4$ and $s=p_j$. With $\beta=64$ and 50,000 transactions per second, $\sum\log_2(n_i/\beta)-2=126.1$. So against unlimited computation the labels need more than 126 bits, and ours have 128. The threshold is 90 bits at 100 transactions per second, and falls by 4 with each doubling of $\beta$.

The test costs $4\cdot 2^n$ derivations for an advantage of $1/8$. If we ask only for a ratio of work to advantage of $2^{128}$, the theorem rules out $n\le 122$ at the higher load. It says nothing about the identifier, which takes 256 of an entry's 384 bits.

### Ratchets

A ratchet suggests another saving: publish a single key, from which anyone can hash their way to the keys for several tables. The next theorem treats hashes symbolically, and shows that a circuit that starts from one committed key then grows linearly with the note's age. We say that a key is *below* another if it equals that key or descends from it.

**Theorem 7 (ratchets, symbolic model).** Let keys form a forest, in which each key other than a root is a hash of one parent key and constants, and no key is obtained by decryption. Let an entry publish at most $W$ keys, let the keys in tables be derived along at most $d$ edges, and let a proof read at most $K$ keys. Assume that:

- for $`i<j`$, some key read at $j$ is at most $d$ edges below a key published at $i$;
- for $i\ge j$, no key read at $j$ is below a key published at $i$.

Then $T\le\binom{W+K(d+1)}{W}$. Suppose also that $W=1$, and that a circuit starts from one committed key that serves for spends at all epochs from $c$ on. If at epoch $e$ it derives the published key and, for every $x\in[c,e)$, a read key below the one published at $x$, then it evaluates at least $e-c$ hashes.

*Proof.* Let $A'(i)$ be the keys published at $i$, and let $R'(j)$ be the keys at most $d$ steps above a key read at $j$. Then $|R'(j)|\le K(d+1)$, and Lemma 11 applies.

For $W=1$, let $P_x$ be the key published at $x$. If $`x<y`$, then some key read at $x+1\le y$ is below $P_x$ but not below $P_y$. So $P_c,\ldots,P_e$ are $e-c+1$ distinct keys, all below the committed key. The circuit derives $P_e$, and each earlier $P_x$ lies on the unique path from the committed key to a key that it derives. At most one of them is the committed key itself. ∎

## 9. Parameters and costs

We [compute the costs](../../code/sets/routed-nullifiers/costs.py) at two loads, 100 and 50,000 transactions per second. Each transaction has two entries and two leaves, which fills the cap $n_b$. An era then has $2^{32.8}$ entries at the lower load and $2^{41.8}$ at the higher, and a year has 102.7 epochs. Where a cost depends on the load, we give it for the lower one first.

### The wallet's proof

Most of the circuit goes to the seven lookups. We count only hash calls, with a commitment as one call, and leave out comparisons, selectors, authorization and the rules on value.

| Hash calls | 100 per second | 50,000 per second |
|-|-|-|
| Keys and labels | 23 | 23 |
| The cover | 21 | 21 |
| Seven lookups | 147 | 189 |
| The path in the note tree | 30 | 36 |
| **One input slot** | **221** | **269** |
| A part with two inputs and two outputs | 446 | 542 |

The rows are made up as follows.

- *Keys and labels.* Eight calls compute $pk$, $cm$, $\lambda$, $mk$, $`mk^{*}`$, the incoming checkpoint, its leaf and the outgoing checkpoint. Seven compute the labels that are read, and two the identifiers that the inner tiles share. The entry takes five, and its bridge one.
- *The cover* takes seven calls for its digest and 14 for its path. An epoch brings one schedule node and on average at most one fragment, each of which lies in up to seven new runs, and also one run of unit tiles. At 15 covers per epoch, a tree of $3^{14}$ lasts 3,100 years.
- *A lookup* takes $`1+D_{max}`$ calls, where $`D_{max}`$ is 20 or 26.
- *The note tree* has 9 or 15 levels within a block, 8 within an epoch, and 13 over $2^{20}$ epochs.
- *A part* adds one call for each output, one for every two slots in its input digest, and one for the simulation trapdoor. A part that exports a port adds one more.

We [built this circuit](../../code/sets/routed-nullifiers/circuit/) on [our prover for BLAKE3 circuits](../short-proofs/blake3-leaf-proof.md), and it [has the counts](../../code/sets/routed-nullifiers/circuit/test.out) above. That prover takes one digest as its public input, so a part also hashes its statement, in five to eight more calls in the next table. The [proofs](../../code/sets/routed-nullifiers/circuit/prove.out) are hiding and have round error $2^{-128}$. Times are means of 20 proofs on one core of a Xeon 8375C, and repeated runs differ by 10 to 20%. In the last two rows, 1,308 *filler* calls stand in for two signature checks. Each pair of figures is for 100 / 50,000 transactions per second.

| Part with two outputs | Hash calls | Proving time | Size | Hash calls to verify |
|-|-|-|-|-|
| One input | 232 / 280 | 81 / 87 ms | 61 / 63 kB | 1,040 / 1,076 |
| Two inputs | 454 / 550 | 94 / 100 ms | 68 / 70 kB | 1,153 / 1,192 |
| Filler only | 1,317 | 0.18 s | 81 kB | 1,326 |
| Filler and two inputs | 1,762 / 1,858 | 0.20 / 0.21 s | 87 / 89 kB | 1,430 / 1,455 |

Most of the time is a fixed cost of the proof. An input adds 9 to 13 ms and 3 to 7 kB. The time steps up where a circuit outgrows a power of two, so that four inputs without filler take 0.17 s. Verifying takes 2 to 3 ms.

Two simpler designs lie on either side of this one in cost. In the same accounting, [pairs of epoch nullifiers](flat-evolving-tags.md), with tiles of two epochs and no padding, cost 1,005 or 1,317 calls for a year-old input. A [static nullifier](static-nullifier-exclusion.md), whose exclusion others prove in the clear, costs only 36 or 42, but they must keep all of history at hand.

In our design one slot is enough up to the horizon of 252 epochs, or 2.45 years, if certificates are on time. With no builders, chained slots on unit tiles cost about 3,240 or 3,950 calls per year of age. Fragments help somewhat. In [a simulation of step (ii) of C5](../../code/sets/routed-nullifiers/no_builders.py) they cut a year's lookups from 103 to 45, and a slot always covers at least 10 epochs.

### Bytes on chain and downloads

An entry has a 32-byte identifier and 16 bytes of labels, so it takes 48 bytes, or 80 with a bridge. With the 32-byte input digest and no bridges, one input takes 80 bytes and two take 128. Cutting identifiers to $`n_{id}=184`$ bits gives entries of 39 bytes, or 62 with a bridge, and the theorems still hold.

We size the labels for answers of about 64 keys. A label's length is $\log_2(n/64)$, rounded, where $n$ is the size of the largest tile for its label slot at the higher load. An answer with 64 keys of 23 bytes, and two paths of $64D$ bytes each, takes 4.0 or 4.8 kB at the greatest depth, and this is our figure for a lookup. A prefix has a whole number of bits, though, so the longest that W3 allows can match up to twice as many keys on average. That adds up to 1.5 kB, and an era tile's answer averages 5.2 or 5.9 kB.

A wallet makes $n_w$ lookups in each new tile. With certificates on time, a sync fetches one tile after one epoch, and on average 2.9 after a month and 4.8 after a year. A wallet that stays ready to spend, with $n_w=16$, makes 1,640 anonymous connections per year and, at 64 keys per answer, downloads 6.6 or 7.9 MB, besides the headers that W1 needs.

Each receipt also needs the note's position, block salt and path within the block, 0.6 or 1.0 kB in all. The wallet can get these by PIR, or from the sender after mining. Or it can download all the block's leaves, which takes 0.5 or 240 MB and reveals the block. The upper part of the path needs a second retrieval once the epoch ends, or else the roots of all blocks, at 13 MB per year. PIR from a single server would go beyond the assumptions of section 1. [Di Crescenzo, Malkin and Ostrovsky](https://doi.org/10.1007/3-540-45539-6_10) show that it implies oblivious transfer, if its total communication is less than the size of the table (see also [private proving at a server](../zero-knowledge/private-server-proving.md)).

### Validators

By Lemma 2(f), the window holds at most four epochs' worth of entries, of which at most 3.125 epochs' worth carry bridges. It is half as long when certificates are on time.

| Size of the window | 100 per second | 50,000 per second |
|-|-|-|
| At its largest | 17.9 GB | 9.0 TB |
| … away from the end of an era | 11.8 GB | 5.9 TB |
| With certificates on time, at its largest | 9.8 GB | 4.9 TB |
| … away from the end of an era | 5.9 GB | 2.9 TB |
| At its largest, if anchors live a whole epoch ($G=L$, $B=4$) | 26.8 GB | 13.4 TB |
| For comparison, a two-epoch window with pairs of epoch nullifiers (four 32-byte values per transaction) | 8 GB | 4 TB |

For each entry, a validator probes the window once, or twice if there is a bridge or an era has just begun, and spends 0.75 compressions on the digest $d_x$. It also sorts one epoch's keys per epoch, or an estimated 1.85 epochs' worth without builders. Sorting a unit tile needs another 1.4 GB or 0.7 TB. A fragment needs up to three times that, and must be built before it is known to be needed.

[Our program for building tiles](../../code/sets/routed-nullifiers/native/tile_build.rs) sorts and hashes [8.5 million keys per second](../../code/sets/routed-nullifiers/native/tile_build.out) on one core, for a tile of $2^{26}$ keys in memory, which is about an epoch at the lower load. At this rate, which leaves out disk time, a unit tile takes 7 core-seconds or 1.0 core-hour, and an era tile 0.25 or 126 core-hours.

So at the lower load, validators could do without builders. If they keep one era of entries, 0.37 TB, they can set $`S_{nat}=Q`$, and then there are no certificates, and no recursion unless the wallets' proofs are aggregated.

These figures leave out an index for the window, the note tree and the proofs themselves. The tree takes about 1.5 compressions per output, one for the leaf and a half for the ternary levels above it. Without aggregation, two-input proofs [take](../../code/sets/routed-nullifiers/costs.out) 0.51 GB per block and 0.2 cores to verify at the lower load, or 0.65 GB and 0.3 cores with the filler. At the higher load they take 3.5 GB per second and 105 cores, or 4.4 GB per second and 145 cores.

### Builders and servers

On average, an entry lies in 3.78 nodes that are longer than an epoch. For each, a builder proves 0.75 hash calls to read the entry and 0.5 to put its key in the tree. That is 9.4 calls per transaction, not counting products in the field.

The work comes in bursts, because the challenge $\gamma$ depends on the root, and so proving starts only after a node closes. We [simulate builders](../../code/sets/routed-nullifiers/builder_capacity.py) that start at height $\mathrm{cl}(b_v)+\phi$. To keep the full horizon at all times, we estimate that they need a capacity of 88 calls per transaction, for the peak at the end of each era. That capacity handles 35.1 epochs' entries in one epoch, so the era tile, which holds 126 epochs, arrives 3.6 epochs after proving starts. The main tiling is not canonical for the last epoch of that wait, but [running C5](../../code/sets/routed-nullifiers/frontier.py) shows that seven tiles still reach back 252 epochs. If the frontier could not lag ($X=0$), builders would need 236.

There is less than one certificate per epoch. If it is merged from shards of $2^{18}$ entries, 32 at a time, its recursion has depth 4 or 6.

| Data kept off the validators | 100 per second | 50,000 per second |
|-|-|-|
| One era of entries, held by builders | 0.37 TB | 186 TB |
| Era tiles, with their upper levels cached, per year | 0.16 TB | 79 TB |
| Unit tiles, which Theorem 2(d) needs, per year | 0.16 TB | 79 TB |
| Leaves of the note tree, per year | 0.20 TB | 101 TB |

### Longer keys and digests

Keys of 192 bits fit the same tile leaves and the same field, at one more byte each. They raise the third row of section 6 from $2^{88}$ to $2^{92}$. The full repair, with $\kappa=256$ and $g=2$, is still cheap for wallets. A slot takes 228 calls in place of 221 at the lower load, and still 269 at the higher. Tiles store 32 bytes per key in place of 23. Builders prove 11.3 calls per transaction in place of 9.4, and use the field $GF(2^{256})$.

Profile P2 has the same counts per slot as that repair, with $`n_{id}=\kappa=384`$, $g=2$ and $\mathbb{F}=GF(2^{384})$. Our proofs depend on these widths only through constants. Entries take 64 bytes, or 112 with a bridge, and input digests take 48.

For its hash we use BLAKE2b-384. Three digests take 144 bytes, against a message block of 128, so the salt and personalization fields carry data too. As in section 1, we assume collision resistance in all the inputs jointly. Such a call takes several times as long to prove as a BLAKE3 call (section 6.1 of [the page on the hiding proof](../zero-knowledge/hiding-binary-iop.md)).

## 10. Other layers, the trapdoor, related work, Lean and code

### Conditions on other layers

Whoever builds on this design has a few things to preserve.

- *Signatures.* The signed data must contain the input digests, so that $sd$ fixes the spent notes and their places (Lemma 8(e)). It must also fix where the value goes: the output strings that carry value, and any fee that the wallet chooses. Our games do not test outputs, and a prover who holds the witness and $\sigma$ could otherwise prove the same $sd$ with outputs of its own. If all output strings are signed, a new checkpoint string among them needs a new signature. If some are left out, everyone sees which, and learns that they carry no value. Theorem 4 counts that choice as leakage, with the other signed data. Our games have one wallet per transaction. With several, we would have each sign $sd$ together with the index of its part, but that is not proved secure here.
- *Aggregation.* An aggregator that lifts proofs to a newer anchor must keep $e$, and must expose the least $`f^{*}`$ for consensus to check by C1.
- *Trees.* Tiles must allow duplicate keys, each level must be bound in the tweak, and empty positions must be hashes.
- *Lookups.* Rule W4 is what keeps a query from showing a value of a mined entry. A lookup that is meant to hit, such as for a note's path within its block, must not be routed by a label.

The design also gives up part of five goals that we read in Tachyon.

- A transaction can [cross an epoch boundary](../../goals.md#r25), but at the default it lives for 10.7 hours rather than a whole epoch.
- Validators [prune](../../goals.md#r30), but they must also sort.
- A tile is built after its interval closes, rather than [while the epoch runs](../../goals.md#r24).
- Spends and outputs do not [look alike](../../goals.md#r14), unless every input slot is paired with an output.
- Once an era's identifier has been shown, a note's later entries in that era no longer [look random](../../goals.md#r16). They repeat that identifier, so other layers must not use entries as unpredictable values.

### The simulation trapdoor

Section 1 asks for zero knowledge and simulation extraction. The trapdoor introduced there gets them from weaker properties, by giving the simulator a second witness that nobody else can find.

Let $R$ be the relation of a part, and let $y$ be a public uniform 256-bit string. The relation $R'$ accepts either a witness for $R$ or a $t$ with $`H_{td}(t;0)=y`$. Let $\mathrm{Adv}^{pre}$ bound the probability of finding such a $t$, which for a random oracle is $q/2^{256}$. Take a proof system for $R'$ with these errors.

- $`\varepsilon_{wi}`$ is the advantage in detecting a change of the witnesses of all honest proofs, for a distinguisher that knows both witnesses and may choose $y$.
- $`\varepsilon'_{ext}`$ is the extraction error, as in section 1.
- $`\varepsilon_{nm}`$ is the extraction error in the presence of honest proofs that use witnesses for $R$, with $y$ uniform. The extractor sees only the adversary's view and oracle queries. It must output a witness for $R'$ for every accepted statement that no honest party proved, and a witness for every certificate.

That $`\varepsilon_{nm}`$ is small is an assumption of non-malleability, both for one proof and through an aggregate.

The error $`\varepsilon_{wi}`$ covers all honest proofs at once, so it grows with their number. For the proofs of section 9 with true randomness, the bound in section G of [the page on our prover](../short-proofs/blake3-leaf-proof.md) [gives](../../code/sets/routed-nullifiers/costs.out) at most $2^{-118.7}$ for one attempt at proving. For $2^{44}$ attempts, which is ten years at the higher load, it gives $2^{-96.7}$. Seeded randomness, which the timings use, adds the term of Proposition 4 there.

**Lemma 12 (simulation trapdoor).** As a system for $R$, with a simulator that may set $y$, this proof system has

```math
\varepsilon_{ext}\le\varepsilon'_{ext}+\mathrm{Adv}^{pre},\quad\varepsilon_{zk}\le\mathrm{Adv}^{prf}+\varepsilon_{wi},\quad\varepsilon_{se}\le\varepsilon_{wi}+\mathrm{Adv}^{prf}+\varepsilon_{nm}+\mathrm{Adv}^{pre}.
```

The last bound is for games, like those of sections 6 and 7, in which the challenger holds a witness for $R$ for every statement that is simulated before extraction.

*Proof.* An extracted witness for $R'$ is a witness for $R$ or a preimage of $y$, which gives the first bound.

The simulator draws $t$, sets $`y=H_{td}(t;0)`$ and proves with $t$. To get there from the real game, first change $y$, at cost $\mathrm{Adv}^{prf}$ since $t$ is used nowhere else. Then change the witnesses, at cost $`\varepsilon_{wi}`$.

For the third bound, consider the event that some fresh accepted statement gets no witness for $R$. It can be tested by running the extractor, which needs nothing from the honest provers but their proofs. The challenger holds the real witnesses, so we can undo the two changes. The event then means that extraction fails, or yields a preimage of a uniform $y$. ∎

This simulator proves false statements as well as true ones, which is all that games $G_2$ to $G_5$ in the proof of Theorem 4 need of it.

The lemma takes $y$ as a common random string, drawn before the game. A constant target, such as the hash of a fixed string, is outside it. The circuit of section 9 has one: it accepts a 96-byte preimage of zero. Its simulator is given such a preimage as advice, as in section G of the page on our prover. The proof above then skips the change of $y$, so the terms $\mathrm{Adv}^{prf}$ drop out. In return we assume that a preimage exists, and every assumption used while proofs are simulated must hold against adversaries with that advice.

### Related work

Nullifiers and trees of note commitments come from Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and from Zcash's Sapling and Orchard protocols. We owe to [Bowe and Miers](https://eprint.iacr.org/2025/2031) the idea on which this page rests, that an evolving value can be disclosed once it can no longer be published. Era identifiers with bridges extend their pair of nullifiers by two parameters, the lengths of the era and of the bridge.

There are other ways to keep a set of spent values small. [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) discuss proposals that prove exclusion under every root frozen since a note's creation, and build a scheme in which validators store no nullifiers at all. The hash-based mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) have an active window and archived chunks, much as we have a window and tiles. [Cachin and Wicht](https://eprint.iacr.org/2025/1124) prune bins of outputs once they are used up, and [Dachman-Soled et al.](https://eprint.iacr.org/2024/1139) shrink lists of spent tokens.

Anonymous blocklists cache the exclusion proved so far, as our checkpoints do. [Rosenberg, Maller and Miers](https://eprint.iacr.org/2021/1577) reuse proofs for chunks of a list, and [Kim et al.](https://eprint.iacr.org/2025/767) update a single proof. For accumulators, [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832) ask for a post-quantum way to delegate the updating of proofs privately. Their question concerns fixed elements, so our design avoids it without settling it.

The schedule is the $k$-binomial transform of [Bentley and Saxe](https://doi.org/10.1016/0196-6774%2880%2990015-2) (1980). [Mahmoody, Qi and Rahimi](https://eprint.iacr.org/2022/1285) and [Qi](https://eprint.iacr.org/2025/1378) prove binomial lower bounds in other models, on updates in registration-based encryption and accumulators, and [Christ and Bonneau](https://eprint.iacr.org/2022/1478) bound the updates that a stateless blockchain needs.

Several of our pieces have relatives elsewhere. The transparency logs of [Tomescu et al.](https://eprint.iacr.org/2018/721) and [Hu et al.](https://eprint.iacr.org/2021/453) keep dictionaries for intervals of their history, and Penumbra has a note tree tiered by epoch and block. Hierarchical ORAM has a label for each level that is read once, and the searchable encryption of [Wang and Chow](https://eprint.iacr.org/2019/497) has a PRF label for each node of a tree. [Kogan and Corrigan-Gibbs](https://eprint.iacr.org/2021/345) discuss lookups by hash prefix and what they leak. For revoking credentials, [Lueks, Alpár, Hoepman and Vullers](https://eprint.iacr.org/2015/237) use a token for each epoch, and [Simplicio et al.](https://eprint.iacr.org/2018/185) use ratchets. The product test in our certificates is the standard fingerprint of a multiset, which [Arun and Setty](https://eprint.iacr.org/2024/1605) use to check memory in incremental proofs.

### Lean and code

The [Lean files](../../lean/sets/routed-nullifiers/) prove Lemmas 3 and 7 and the three steps of Theorem 1, as `ExclusionSafety.no_double_spend` and its instance on our schedule, `scheduled_no_double_spend`. They take C1 in its general form and any monotone frontier, and treat proofs, inclusion in the note tree and tiles as ideal. Chains at the default parameters show a spend with seven lookups, and a double spend if entries alone drop their bridges, or if C1 drops its era term while the frontier stays at 0. In the same model they prove that an unblocked spend is accepted over a given run of tiles, and the timing argument of Lemma 10(a) on one chain. They also cover Lemma 1(a) to (d) and (f), Lemma 4 for a full tree, Lemma 5 without hashing, the polynomial step of Lemma 6 and the counting steps of Theorem 6. Lemma 11 and the first bound of Theorem 7 are in [another folder](../../lean/systems/consensus-checks-swaps/SetPairs.lean). The rest is proved on paper, including the frontier rule, ports, input digests, and Theorems 3 and 4.

The [reference code](../../code/sets/routed-nullifiers/) executes a reduced version of the ledger, using real BLAKE3 and ideal proofs. Left out, among other things listed in its README, are C5, multi-part transactions, the block salt and authorization. The circuit of section 9, which also leaves out authorization and exported ports, is [tested](../../code/sets/routed-nullifiers/circuit/test.out) against rules 1 to 6 on 86,400 witnesses, and it rejects 48,579 forged ones. For 36 of its 37 checks, a forged witness passes once the check is left out; two others imply the last.

The model checker of section 5 finds no double spend in 651 small configurations of the basic form of C1, or in 198 of the general form. It does find one under each of 14 deliberately altered rules in the first case, and 5 in the second. It chains checkpoints inside a transaction, but has no ports. [A simulation of C5](../../code/sets/routed-nullifiers/frontier.py), with certificates that come late or never, checks Lemma 2 and the horizons of Theorem 2 on small schedules. [A third search](../../code/sets/routed-nullifiers/label_privacy.py) shows that a deep reorganization can make a wallet publish a label that it has queried, and that W2 prevents this.
