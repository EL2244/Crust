# Flat evolving tags: pruning nullifiers without recursion

A shielded coin, or *note*, is spent by publishing its *nullifier*, a value that validators refuse to accept twice. In Zerocash a note has one nullifier for life, and validators keep every nullifier forever. This has two well-known costs. The set only grows. And a transaction that is broadcast but then dropped has exposed its nullifier, so whoever saw it will recognize the retry.

[Bowe and Miers](https://eprint.iacr.org/2025/2031) propose the *evolving* nullifiers that [Tachyon](../../01-tachyon.md) uses. A note's nullifier changes every *epoch*, a fixed run of blocks. Validators keep two epochs and [prune the rest](../../05-sets.md), and a spend proves that its note was not spent in any pruned epoch. A *sync service*, which holds none of the wallet's keys, builds that proof by recursion, one epoch at a time.

How much of this can we keep with hashes, no recursion and no service? Here the wallet makes the proof itself, from one Merkle path per epoch. Pruning survives. So does *healing*: one to two epochs after a dropped transaction, a retry shows nullifiers that cannot be linked to the exposed ones. The price is paid by old notes, whose proofs grow with their age and roughly reveal it.

## The idea

Each note has a secret key, separate from the signing key, that yields one pseudorandom *tag* $\tau_y$ for each epoch $y$. The tag serves as the note's nullifier in that epoch. When a spend is mined, validators *file* its tag for the current epoch in a set. Some time after the epoch ends, they sort the set into a Merkle tree, and later they keep only the root. Anyone who has this epoch tree can prove that a tag is absent from it, by opening two neighbors that lie on either side of the tag. We call the tree a *tile*, since a proof lays tiles end to end to cover a note's life. One proof of absence is a *read*.

Suppose that a note was created in epoch 10, and that the newest tile is that of epoch 12. The owner signs a transaction that expires at the end of epoch 14. It could be mined in epoch 13 or 14, so it shows both of those tags. Its zero-knowledge proof accounts for the earlier ones.

| Epoch | 10 | 11 | 12 | 13 | 14 |
|-|-|-|-|-|-|
| The note's tag is | hidden | hidden | hidden | shown | shown |
| and is checked by | a read | a read | a read | validators | validators, if epoch 14 has begun |

Say the transaction is mined in epoch 14, so that $`\tau_{14}`$ is filed. Any later spend of the note must account for epoch 14 in one of the same two ways. If it shows $`\tau_{14}`$, validators find the tag in their set. If it hides $`\tau_{14}`$, it needs a read of tile 14, and none exists.

Say instead that the transaction is dropped. The wallet waits until tile 14 has been built, and signs a new transaction that shows $`\tau_{15}`$ and $`\tau_{16}`$. The two exposed tags now appear only inside the proof.

A circuit has a fixed size, and ours has room for three reads per input. An input that needs no more is *fresh*. The retry needs five, so it is *stale*, and the transaction must carry a *catch-up proof* with the extra reads. No proof verifies another, which is what makes the design flat. The proofs sit side by side, tied together by a hash that each of them opens.

Two refinements reduce the reading. A wallet can save its progress on chain, in a *checkpoint* from which a later spend resumes. And the network can also build *pair tiles*, which cover two epochs each and so roughly halve the reads of a long catch-up.

## What we prove

- **No double spends** (Theorem 1). If the hash is collision resistant even when the attacker chooses its key, and proofs are extractable, nobody can spend a note twice or spend one that was never created, on any fork. If no reorganization reaches more than 128 blocks below the highest tip seen, validators need only the tags of the last 8,320 blocks, just over two epochs. Pair tiles about double that storage (Lemma 6).
- **No blocking** (Theorems 2 and 3). Whoever got a note's tag filed without spending the note could freeze it for good. Under the assumptions of Section 1 nobody can get it filed, even given every secret but the signing key. So an unspent note stays spendable as long as someone keeps a copy of the tiles and of the *note tree*, the Merkle tree of all notes.
- **Privacy, up to explicit leakage** (Theorem 4). For wallets that follow the rules of Section 2.5, the view of miners and of the servers that hold tiles can be simulated from a stated list of leakage. The theorem treats the retrieval of note paths, memos and spent status as ideal, and wallets stay honest to the end.
- **Healing** (Lemma 7 and Corollary 1). Under the same rules, and if all copies of the wallet share their record of the note, a newly signed retry shares no tag with any earlier attempt, however many were dropped. It can follow the last attempt after one to two epochs, plus the delay of fetching its reads. To time it, the wallet need only remember that attempt's expiry.

The proof system and the signature set the level of these bounds. With the ones that we price, the bounds against quantum queries reach 1 near $2^{62}$, short of the $2^{64}$ at which profile P1 aims (Section 1).

## What it costs

The natural comparison is with [routed nullifiers](routed-nullifiers.md), a more elaborate design of ours in which third parties merge tiles over long stretches of time and certify the results. The table takes 100 transactions per second and epochs of 3.6 days. It counts the hash calls inside a proof, leaving out the signature check and the few calls that tie the signature to the inputs. Sections 7 and 8 derive the first column. The second comes from that design's page, with its 221 calls recounted on our terms (Section 8.1).

| | Flat evolving tags | Routed nullifiers |
|-|-|-|
| Bytes of nullifiers per input | 64 | 48–80 |
| Hash calls for a fresh input | 97 | 232 |
| Further calls for a year-old note | 2,487, or 1,615 with pair tiles | none, if tiles are on time |
| A note's age is hidden on chain up to | 3 epochs | 252 epochs, if tiles are on time |
| Exposed nullifiers heal after | 1 to 2 epochs | up to 129 epochs |
| Nullifiers held by a validator | 4.0 GB, or 7.9 GB with pair tiles | 5.9–17.9 GB |

A single lifelong nullifier, [whose absence others prove in the clear](static-nullifier-exclusion.md) after broadcast, costs the wallet less than either, about 36 calls at any age. But it never heals, and making a block needs all of history at hand.

Whether the cheap fresh input pays for the expensive old one depends on how long notes are held. Assume that ages are log-uniform between 4 hours and 2.5 years, that one input in four is a dummy, and that nobody makes checkpoints. Then half of all real inputs are stale. Without pair tiles, catch-up adds 1,120 calls to the average two-input transaction, where the smaller inputs saved 270. What the design buys is simplicity and fast healing.

## Where it stops

**Age shows.** Everyone can see that a transaction carries catch-up proofs, and how large they are. Miners could censor such transactions as a class, and a small old note may be worth less than the fee for its proofs.

**Tags heal, but lookups do not.** The wallet gets each read from a *tile server*, by sending a short prefix of its tag. For a year-old note it downloads 0.40 MB in this way. The retry in our example has to look up $`\tau_{13}`$ and $`\tau_{14}`$, and a server that saw the dropped transaction can match their prefixes. Nor can the work be handed to a service without keys, as it can in Tachyon. A prover that works for the wallet needs the key from which the note's tags are derived, and so can link them all.

**Someone must keep the tiles.** They grow by 0.20 TB per year at this load, old notes cannot be spent without them, and nothing in the design pays for their storage. The leaves of the note tree add as much again.

**Privacy needs a stateful wallet,** one that relies on its files. Funds need no such state, but the expiry of a dropped transaction cannot be recovered from the seed and the chain. A wallet that is cloned or rolled back may let others link its attempts and lookups, and one that knows it has lost its state must wait 4.5 to 8 days before spending. So the design misses our goal that [wallet files be only a cache](../../goals.md#r39). All wallets also pause for 2.7 hours in each epoch, so that timing does not single out young notes.

Section 7 goes through the leaks. Section 10 covers related work, a Lean model of the double-spend argument, and the code.

## 1. Notation, parameters and assumptions

**Hashes.** $H_d(k;m)$ is a function with a domain $d$, a 256-bit key $k$, a message $m$ whose length is fixed by $d$, and a 256-bit output. A domain is a name with bounded integer indices, and it fixes one injective encoding of its arguments. Two further functions, $`\hat{H}_{tag}`$ and $`\hat{H}_{dum}`$, have 512-bit outputs, which we read as a lower and an upper half. A *hash call* is one compression inside a proof.

A 256-bit string is also read as an integer, and $\top=2^{256}-1$ is the largest. All integers in proofs are range-checked, epochs below $2^{31}$ and the pointers of Section 2.1 below $2^{32}$, so comparisons are over the integers.

**The clock.** Heights $t\ge 0$ count from genesis. An epoch has $E$ blocks, and its tile is built $\Lambda$ blocks after it ends, which leaves time for the epoch to become final and for the sorting. So there are two clocks: the epoch $e(t)$, and the *frontier* $U(t)$, which is the first epoch that has no tile after block $t$.

```math
e(t)=K+\lfloor t/E\rfloor,\qquad U(t)=K+\lfloor\max(0,t-\Lambda)/E\rfloor.
```

Here $K$ is the number of reads that fit in an input. Epochs below $K$ hold no block, and their empty tiles ensure that there are always $K$ tiles behind the frontier. Epoch $y\ge K$ starts at height $\mathrm{st}(y)=(y-K)E$.

The table collects the parameters for reference; Section 2 puts them to use. Where it gives two values, they are for 100 / 50,000 transactions per second.

| Symbol | Meaning | Default |
|-|-|-|
| $E$ | blocks per epoch (3.56 days at 75 s per block) | 4,096 |
| $\phi$ | finality margin, in blocks | 128 |
| $\Lambda\ge\phi$ | that margin plus the time to build a tile | 1,024 |
| $\gamma$ | spacing of the heights that a proof may refer to | 8 |
| $a\ge 1$ | least distance from a wallet's tip back to that height | 8 |
| $\delta\le\Lambda+a$ | bound on a backward step of a wallet's tip | 128 |
| $K$ | tiles read by an input | 3 |
| $n_b$ | cap on inputs, and on new leaves, per block | 15,000 / 7,500,000 |
| $n_w\ge n_b$ | cap on a block's weight | see Section 8 |
| $D$; $D+1$ | depth of one-epoch tiles; of pair tiles | 16 / 22; 17 / 23 |
| $D_X$ | depth of the archive tree, which holds tile roots | 13 |
| $D_F$ | depth of the note tree | 30 / 36 |

We require $\Lambda+\gamma+1\le E$, $\Lambda+\phi\le E$ and $`En_b<2\cdot 3^D`$, and that $\gamma$ divides $E$ and $\Lambda$. The network runs either the *plain* variant or the *pair* variant, which adds pair tiles and needs $K\ge 2$. The variant, $K$ and the depths are the same for everyone.

**The schedule identifier.** Rules can change during a note's life, so each epoch $y$ has a *schedule identifier* $\sigma(y)$, which is hashed into its tags and its tile. This is a 32-bit index into a table of rule sets. It must identify, injectively, the branch of the chain, $E$, $\Lambda$, $K$, the clock's offset, the variant, the depths and the relations. Tags for epoch $y$ are already shown in epoch $y-1$, so $\sigma(y)$ is fixed before epoch $y-1$ starts (at genesis for $y\le K+1$), and it never changes. Our cost counts take $\sigma(2i)=\sigma(2i+1)$.

**Assumptions.** The theorems are stated in terms of the following errors. The values for a random oracle with $q$ queries show the generic strength of each property. They are a heuristic, since circuits evaluate these functions.

- *Collision resistance.* $\mathrm{Adv}^{cr}$ bounds the probability of outputting $(d,k,m)\ne(d',k',m')$ with $`H_d(k;m)=H_{d'}(k';m')`$. This is stronger than collision resistance under a fixed key. We need it because a prover is free to choose keys: in a Merkle node the key is a child, and in a catch-up proof it is the note's key. For a random oracle, $\mathrm{Adv}^{cr}\le q^2/2^{257}$.
- *Tag collisions.* $\mathrm{Adv}^{tc}$ is a similar error for the two halves of $\hat{H}$, defined in Section 6.
- *Multi-user PRF.* $\mathrm{Adv}^{prf}$ bounds the advantage in distinguishing the maps $(d,m)\mapsto H_d(k_i;m)$ or $`\hat{H}_d(k_i;m)`$, for up to $n_s$ independent uniform keys, from independent random functions. For a random oracle it is at most $qn_s/2^{256}+n_s^2/2^{257}$.
- *Extraction.* Let an algorithm output a chain, possibly with the help of a signing oracle. Except with probability $`\varepsilon_{ext}`$, a straight-line extractor outputs a valid witness for every statement accepted on that chain, for the relation of that statement's kind. The oracle makes this a stronger demand: [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that in the standard model, if one-way functions exist, no SNARK allows extraction beside every signing oracle.
- *Zero knowledge.* Replacing all honest proofs of true statements by simulated ones changes any efficient game by at most $`\varepsilon_{zk}`$. We do not need simulation extractability.
- *Signatures.* The check $\mathsf{Vf}(ak,msg;sig)$ runs inside the proof, and $`\varepsilon_{sig}`$ is the scheme's multi-user unforgeability error under chosen messages.

Wallets need no recursion, but a ledger may still let aggregators replace their proofs with *merge proofs*, which verify other proofs. The theorems then hold with $`\varepsilon_{ext}`$ taken over every statement that a merge covers. Extraction through merges is [assumed, as is usual](../../07-recursion.md).

Our prototype circuits compute $H$ and $\hat{H}$ with keyed BLAKE3 compressions, reading all 64 bytes of output for $\hat{H}$. That such calls have the properties above is [our assumption](../systems/hash-modes.md). The circuits also have a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a hash preimage of a public constant is accepted in place of a witness (Lemma 12 of [routed nullifiers](routed-nullifiers.md)). Nobody generates a secret for this, but whoever found a preimage could forge proofs. For such circuits, $`\varepsilon_{ext}`$ includes the probability of extracting one.

That lemma lets the simulator set the target, which costs $\mathrm{Adv}^{prf}$ and makes the target a setup string. A public constant cannot be set. So we assume that it has a preimage, and give one to the simulator as advice. The reductions in games $G_3$ to $G_5$ of Theorem 4 run the simulator, so their errors are taken for algorithms that hold this advice.

**Values.** The proofs and the signature, not the hashes, set the level of our bounds. We quote the values below from the pages on these two.

- *Extraction.* Take [the prover of Section 8.2](../short-proofs/blake3-leaf-proof.md) in its random-oracle model, without merges. Apart from the preimage, $`\varepsilon_{ext}`$ is at most $`Q2^{-128}+Q^2/2^{257}`$ for classical queries. Here $Q$ also counts the honest provers' queries and the verifier's calls on the whole chain. At that round error the quantum bound reaches 1 at $2^{62.3}$ queries, short of the $2^{64}$ at which [profile P1](../../conventions.md#profiles-p1-and-p2) aims. At its main shape the prover [makes](../../code/short-proofs/blake3-leaf-proof/bounds.out) about $3.0\cdot 10^6$ queries, in its trees and grinding. So $2^{40}$ proofs, one for each transaction of eight months at 50,000 per second, take $2^{61.5}$ queries, which alone put the classical bound at $2^{-66.5}$. Twice as many make the quantum bound vacuous.
- *Zero knowledge.* With true randomness, $`\varepsilon_{zk}`$ grows as the square root of the number of attempts at proving, and is $2^{-98.7}$ for $2^{40}$ attempts at that page's main shape. Our timings use seeded randomness, which adds the terms of its Proposition 4.
- *Signatures.* Take $2^{30}$ keys of the 640-call [ladder hypertree signature](../signing/ladder-hypertree-signatures.md), with up to $2^{64}$ messages each. For random functions, the three terms of its Theorem 7 that are specific to the scheme come to $2.22\cdot 2^{-128}$ per classical query, plus $2^{-79.2}$. With quantum queries they stay below 1 up to $2^{62.4}$.

**Size of the reductions.** Each error is taken for an algorithm that runs at most the adversary, the honest parties, the extractor and a validator of the whole chain, and $q$ counts all their evaluations. A quantum extractor keeps a database of up to $Q$ queries. Without quantum random-access memory, that takes time of order $Q^2$.

**Quantum attackers.** Theorems 1, 3(a) and 4 and Corollary 1 also hold for quantum adversaries that call the game classically, by the [one-run lift](../../12-quantum-proofs.md), with the extractor counted as part of the adversary. The lift applies because each proof runs the adversary once and extracts once, at the end. The other steps swap proofs, swap functions under keys that only the challenger holds, or compare games that agree until a flag that the challenger tests.

For this, each error above must be taken against quantum adversaries, with access to any oracle of the proof system. The extractor must also return its witnesses together with the calls and output of that one run, and leave their distribution unchanged. If the proof system has an oracle, the simulator must neither read nor program its queries. Theorem 2 is deterministic.

Theorem 3(b) and the random-oracle values in the list of assumptions count classical queries. Now let $q$ count quantum queries, among them one classical evaluation of each input that is output. Then [our toolkit](../quantum-proofs/quantum-oracle-kit.md) gives $`\mathrm{Adv}^{cr}\le(\frac{8}{3}q^3+4)/2^{256}`$ (K4c and K4e) and $`\mathrm{Adv}^{prf}\le 4q^2/\lfloor 2^{256}/n_s\rfloor+n_s^2/2^{257}`$ (K5). At $q=2^{64}$ [we compute](../../code/sets/flat-evolving-tags/bounds.out) $2^{-62.6}$ and, for $n_s=2^{40}$, $2^{-86}$. Section 6 gives the quantum value of $\mathrm{Adv}^{tc}$.

## 2. Construction

### 2.1 Notes, tags, checkpoints and ports

**Notes.** An address $`pk=H_{pk}(nk;ak)`$ binds a nullifier key $nk$ and a signature verification key $ak$. A note commitment is $`cm=H_{cm}(rcm;pk,val)`$, with randomness $rcm$. For each output string $o$ in block $t$, consensus computes the leaf

```math
\lambda=H_{leaf}(o;\mu,amt,s_0,pos).
```

Here $`\mu\in\{\text{proved},\text{public}\}`$ separates the outputs of proofs from coinbase mints, $amt$ is a public amount, $s_0=e(t)$ is the epoch of creation, and $pos$ is the output's height and index. A *note* is a leaf whose string is a note commitment. If $\mu$ is proved, its *value* is $val-amt$, and we require $amt\le val$. If $\mu$ is public, its value is $amt$, and we require $val=0$.

**Tags.** A note's tags come from its key $`mk=H_{mk}(nk;rcm,\lambda)`$. The network enters through the domains, and $mk$ never changes with the parameters. One 512-bit output supplies two epochs: $\tau_y^{\sigma'}(mk)$ is the lower half of $`\hat{H}_{tag}(mk;\sigma',\lfloor y/2\rfloor)`$ for even $y$, and the upper half for odd $y$. The tag for epoch $y$ is $\tau_y=\tau_y^{\sigma(y)}$.

**Entries.** Each input slot of a transaction publishes an *entry*. With expiry epoch $x$, this is a pair $`(g_{x-1},g_x)`$ of 256-bit strings, and it *shows* $g_y$ for epoch $y$. A spend publishes the real entry $`(\tau_{x-1}(mk),\tau_x(mk))`$. A slot $l$ that spends nothing publishes a dummy entry, the two halves of $`\hat{H}_{dum}(\rho;\sigma(x),l,x)`$ for a key $\rho$ of the prover's choice.

**Pointers, checkpoints and ports.** A *pointer* records how far a note has been shown unspent. It counts half epochs, for a reason that comes with pair tiles, so the pointer $2y$ stands at the start of epoch $y$. Two kinds of hash carry pointers from one proof to another:

```math
ck(C)=H_{ck}(mk;C,\nu),\qquad \psi(S,C)=H_{\psi}(mk;S,C,\nu),
```

where $\nu$ is a 256-bit nonce of the prover's choice. The *checkpoint string* $ck(C)$ says that the note is unspent from its creation up to $C$. It is published as an output, for a later transaction to use. The *port* $\psi(S,C)$ says that the note was not spent between $S$ and $C$. It is listed in a transaction and shared by two of that transaction's proofs.

### 2.2 Trees and tiles

**Trees.** One compression takes three digests, so our Merkle trees are ternary. A tree with domain label $d$ and depth $D'\ge 1$ has $3^{D'}$ values at level 0, and inner values $`H_{d,l}(y_0;y_1,y_2)`$ at levels $l=1,\ldots,D'$. Every level-0 value is an output of $H$ on an input known to consensus, and unused indices hold $`H_{empty}(0;0)`$. A *path* is a value together with a digit and two siblings per level.

**Two kinds of tile.** *Unit tile* $y$ holds the values filed in epoch $y$. To halve the reads it would not do to merge two unit tiles, since a note would still have two tags to check. Instead we group entries by expiry. Every entry that expires in epoch $2i$ or $2i+1$ shows a value for epoch $2i$, and *pair tile* $i$ holds those values. A single tag, $`\tau_{2i}`$, then rules out two epochs' worth of spends.

The two kinds of tile do not line up, because one goes by the epoch of mining and the other by expiry. An entry mined in block $t$ expires in epoch $e(t)$ or $e(t)+1$ (Lemma 1), which splits each epoch's entries into two halves. We number the halves by giving the entry the *position* $p=e(t)+x$. Here is the neighborhood of pair tile 6, whose entries all show a value for epoch 12.

| Position | 22 | 23 | 24 | 25 | 26 | 27 |
|-|-|-|-|-|-|-|
| Mined in epoch | 11 | 11 | 12 | 12 | 13 | 13 |
| Expires in epoch | 11 | 12 | 12 | 13 | 13 | 14 |
| Unit tile | 11 | 11 | 12 | 12 | 13 | 13 |
| Pair tile | 5 | 6 | 6 | 6 | 6 | 7 |

Each tile covers a run of consecutive positions. A pointer is a position, so one proof can walk across both kinds.

**Building a tile.** A tile has a *name*, $(\mathsf{u},y)$ or $(\mathsf{p},i)$, and a *tag epoch*, $y$ or $2i$. Its depth is $D'=D$ or $D+1$, and it has a multiset of $`n<2\cdot 3^{D'}`$ *members*. Sort them as $k_1\le\ldots\le k_n$, with $k_0=0$ and $k_j=\top$ for $j>n$. *Triple* $j$ is $`(k_{2j},k_{2j+1},k_{2j+2})`$. Successive triples overlap, so any two neighbors lie in a common triple.

As trees, all tiles hash their inner nodes under one fixed label, $d=tn$. A tile's own name enters only at level 0, where value $j$ is the hash of triple $j$ in the domain $(tl,\text{name},\sigma(\text{tag epoch}))$, with $tl$ another fixed label.

**Reads.** A *read* under the key $mk$ against a value $R$ consists of a tile name, an identifier $\sigma'$, a triple and a path with label $tn$. Let $g$ be the tag of $mk$ for that name's tag epoch, under $\sigma'$. The triple must have adjacent elements $`k<g<k'`$, and the path must lead to $R$ from the triple's hash in the domain $(tl,\text{name},\sigma')$.

A read moves a pointer $Z$ to the end of its tile, provided that it leaves no gap:

- A unit read $(\mathsf{u},y)$ *covers* positions $2y$ and $2y+1$. It requires $2y\le Z$ and sets $Z:=2y+2$.
- A pair read $(\mathsf{p},i)$ *covers* positions $4i-1,\ldots,4i+2$. It requires $4i-1\le Z$ and sets $Z:=4i+3$.

**Two more trees.** The *note tree* holds all leaves $\lambda$, those of checkpoints included. The *archive tree* holds tile roots, so that a catch-up proof can refer to all of history by one digest. Index $y$ holds unit tile $y$ in the plain variant, and index $i$ holds pair tile $i$ in the pair variant. We write $X_u$ for its root when it holds exactly the unit tiles with $`y<u`$, or the pair tiles with $`2i+1<u`$.

### 2.3 Consensus rules

A transaction has an expiry epoch $x$ and a list of *parts*. A part is a set of input slots and outputs under one proof, made against the state after some block $h$, its *anchor*. Each slot may also have a *catch-up chain*, a list of catch-up proofs joined by ports. The transaction is accepted or rejected as a whole.

We state the rules for a validator that remembers the whole chain, and Section 4 shows what it can forget. In block $t$:

- **C1 (time).** $e(t)\le x$. Each part has an anchor $h\le t-2$ that is a multiple of $\gamma$ and has $U(h)=x-1$. We write $f=x-1$ for this frontier.
- **C2 (statements).** The statement of part $i$ holds $i$, $x$ and the signed digest $sd$. From the chain it takes the root of the note tree after block $h$, the roots of unit tiles $f-K,\ldots,f-1$, and the values of $\sigma$ that it needs. From the transaction it takes a 32-byte *input digest* (rule 7 below), the entries, the output strings with their $amt$, and for each slot a port flag and a port. Consensus computes $sd$ with $H$, in such a way that two lists with one digest give a collision. The list consists of $x$, $\sigma(x-1)$, $\sigma(x)$, the input digests in order, and the other signed data, which include all output strings with their $amt$ and the base fee.
- **C3 (catch-up chains).** A catch-up chain of length $m\ge 1$ lists ports $P_1,\ldots,P_m$, frontiers $u_j\le U(t-1)$ and circuit sizes. Proof $j$ has the statement $`(X_{u_j},P_{j-1},P_j)`$. A public no-import flag stands in place of $P_0$, and nowhere else. The slot's port flag is set exactly if $m\ge 1$, and its port is then $P_m$. Consensus builds these statements from the list. Every part and every listed catch-up statement must be proved, also when proofs are merged.
- **C4 (window).** $`\mathrm{Set}_y`$ is the set of values filed at epoch $y$ so far. Entries are processed in order. An entry is rejected if $`g_y\in\mathrm{Set}_y`$ for some $y\in[f,e(t)]$. Otherwise $`g_{e(t)}`$ is filed at $e(t)$. In the pair variant, $`g_{2i}`$ with $i=\lfloor x/2\rfloor$ is also appended to a list $`\mathrm{Log}_i`$, which validators never search.
- **C5 (tiles).** After the first block with $U>y$, validators build unit tile $y$ from $`\mathrm{Set}_y`$, outside any circuit. After the first block with $U>2i+1$, they build pair tile $i$ from $`\mathrm{Log}_i`$. Tiles with $`y<K`$ or $`2i+1<K`$ are empty and exist at genesis.
- **C6 (caps and price).** A block has at most $n_b$ slots, $n_b$ leaves and weight $n_w$, where a slot weighs 1 and a catch-up proof 2. A catch-up proof counts as four slots toward the minimum fee and the fee that is burned. A transaction has at most $2^{10}$ parts and catch-up proofs. The signed base fee is a canonical function of their number, and is shown to the signer. We do not analyze fees further.

### 2.4 Relations

Both kinds of proof walk a pointer forward. A catch-up proof walks some stretch of the archive and reports it in a port. A spend must get from its note's creation, $2s_0$, to the frontier, $2f$, where C4 takes over.

**Catch-up proof.** The witness has a key $mk$, pointers $`S,C_{in},C`$ and nonces. The key is unconstrained, since the ports will tie it to a note. With the no-import flag, $Z$ starts at $S$. Otherwise $`P_{j-1}=\psi(S,C_{in})`$ and $Z$ starts at $`C_{in}`$. Then come reads under $mk$, each against a value that has a path to $X_u$. Finally $C\le Z$ and $P_j=\psi(S,C)$, with the same $mk$ and $S$.

Consecutive tiles share most of their path in the archive tree, so the circuit is made of a public number $G$ of *groups*. A group opens a subtree of 27 indices with one shared path, and each of its 27 reads is either used or skipped. The circuit need not check which indices it opens, because every triple is hashed under its tile's name.

**Part.** Each input slot $l$ has a secret mode: spend, checkpoint or dummy. The first two are *real*, and only a real slot may have its port flag set. A real slot satisfies rules 1 to 4, and rules 5 to 7 apply to the whole part.

1. *The note.* The values $pk,cm,\lambda,mk$ and the note's value are computed as in Section 2.1, with its two conditions on $val$. We call $\lambda$ the slot's *note leaf*.
2. *The source.* With a *note source*, $\lambda$ has a path to the root of the note tree, and $Z_0=2s_0$. With a *checkpoint source*, $`H_{leaf}(ck(C);\text{proved},0,s',pos')`$ has such a path, and $Z_0=C$.
3. *The port.* If the flag is set, the port is $\psi(S,C')$ under $mk$ with $S\le Z_0$, and $Z$ starts at $C'$ or at $Z_0$. Otherwise $Z$ starts at $Z_0$.
4. *The last $K$ tiles.* For $y=f-K,\ldots,f-1$ in order, the slot either skips the tile or makes the unit read $(\mathsf{u},y)$ against the root of tile $y$ in the statement. From here on $Z$ is the final pointer.
5. *The mode.* In a *spend*, $Z\ge 2f$, the entry is real, $\mathsf{Vf}(ak,(sd,i);sig)$ holds, and the note's value counts. A *checkpoint* slot emits $ck(C'')$ with $C''\le Z$, and has a dummy entry and value 0. A *dummy* slot has a dummy entry and value 0.
6. *Outputs.* An output string is either a note commitment, with its opening, or a string emitted by a checkpoint slot of this part, with value 0 and $amt=0$. Proved leaves arise only from output strings.
7. *The input digest.* Let $\omega_l=\lambda$ if slot $l$ is a spend, and $`H_{empty}(0;0)`$ otherwise. Put $w_0=0$ and $`w_l=H_{ch,l}(w_{l-1};\omega_l)`$. The input digest of a part with $L$ slots is $`H_{pin,L}(\zeta;w_L)`$, for a key $\zeta$ of the prover's choice.

Rule 7 lets a signature fix which notes a part spends without revealing them. Ports, checkpoints and catch-up proofs carry no value. The check that inputs and outputs balance belongs to another layer of the ledger.

### 2.5 Serving and wallet rules

**Lookups.** Wallets download all tile roots, and fetch the rest from tile servers that they need not trust. A *lookup* is a tile name and a prefix of the wallet's tag, of a length $\ell$ fixed by the tile. The members with that prefix form a *bucket*. The answer is a run of consecutive triples that spans the bucket, with a path at each end.

The wallet *accepts* the answer if its elements are sorted, neighboring triples share their boundary element, the first element is 0 or has a smaller prefix, the last is $\top$ or has a larger prefix, and the recomputed root is the tile's root on the wallet's chain. Acceptance thus depends only on the chain, the prefix and the answer, and not on the rest of the tag.

A *hit* is an accepted answer that contains the wallet's tag. Without a hit the tag lies strictly between the first and last elements, hence strictly between adjacent elements of one triple, and the wallet can assemble a read from the values that it recomputed.

**Wallet rules.** These are mostly for privacy. They are timed so that a tag which has been looked up is never shown afterward, and a tag which has been shown is looked up only after its transaction has expired. Lemma 7 gives the conditions under which that holds.

A wallet may be split between a signing *device* and one or more *hosts*, which look up and prove. It acts on a valid chain with tip $v$, and takes $\mathrm{an}(v)=\gamma\lfloor\max(0,v-a)/\gamma\rfloor$ as its anchor. A *version* is a transaction that spends a given note and that the wallet has handed out. We write $`x^{*}`$ for the largest expiry among a note's versions.

- **W1 (one shape).** A hand-out at tip $v$ uses $h=\mathrm{an}(v)$, $x=U(h)+1$, $u_j=U(h)$ and one canonical split of groups into proofs. No wallet hands out while $`U(\mathrm{an}(v-\delta))<U(\mathrm{an}(v))`$. This is a pause of about $\delta$ blocks per epoch, during which W2 bars lookups in the newest tile.
- **W2 (settled tiles only).** Look up a note's tag only in a tile built by height $\mathrm{an}(v-\delta)$, that is, with $`y<U(\mathrm{an}(v-\delta))`$ or $`2i+1<U(\mathrm{an}(v-\delta))`$. Otherwise wait. This applies at all times, including a hand-out.
- **W3 (wait out a version).** While $`U(\mathrm{an}(v))\le x^{*}`$, make no lookup, checkpoint or newly signed version for the note. Make none for a note that is spent on the chain, or whose status is unknown.
- **W4 (randomness).** Draw $nk$, $\rho$, $\zeta$, hidden $rcm$ and nonces uniformly. A new proof under the same signature keeps $\rho$, $\zeta$, the outputs and the ports. A newly signed version redraws all of those. Sign $(sd,i)$ only after recomputing input digest $i$.
- **W5 (decoys).** Each hand-out sends $K$ lookups per slot over anonymous connections, with uniform *decoy* prefixes where no read is needed. After a drop, fetch the buckets of exposed tags separately at independent times, wait a random time $w$, and send only decoys at the hand-out.
- **W6 (restoring).** After a known loss of state at tip $v$, set $`x^{*}:=e(v)+1`$ for every note.

A wallet that can be restored does not draw $nk$ and its signing keys, but derives them from a seed. Let seeds be uniform 256-bit keys of $H$, counted in $n_s$, kept secret and used for nothing else, and let each derived value have its own input. Then a first step replaces these values by uniform ones. It adds $\mathrm{Adv}^{prf}$ to the bounds of Theorems 3(a) and 4, and twice that to Corollary 1.

## 3. Basic lemmas

A read is useful only if two things hold: the tile contains everything that it should (Lemma 2), and the read really shows absence from that tile (Lemma 4). The first rests on the clock, and the second on Merkle paths.

**Lemma 1 (clock).** The functions $e$ and $U$ are monotone with steps 0 or 1, and $e(t)-1\le U(t)\le e(t)$. For $y\ge K$, $U(t)>y$ if and only if $t\ge\mathrm{st}(y+1)+\Lambda$. An entry accepted in block $t$ has $`e(t)\in\{x-1,x\}`$, and $x\ge K+1$.

*Proof.* The first claims follow from $t-E\le\max(0,t-\Lambda)\le t$. Next, $U(t)\ge y+1$ means $\max(0,t-\Lambda)\ge(y+1-K)E>0$. Finally, C1 gives $K\le x-1=U(h)\le e(h)\le e(t)\le x$. ∎

So the position $p=e(t)+x$ of an accepted entry is $2e(t)$ or $2e(t)+1$, and it determines both $e(t)=\lfloor p/2\rfloor$ and $x=\lceil p/2\rceil$.

**Lemma 2 (tiles are complete).** Let a tile be built on a chain. Let an entry anywhere on that chain, before or after the tile is built, have a position covered by the tile's name. Then the entry shows a value for the tile's tag epoch, and that value is a member of the tile. Conversely, every member was shown for the tag epoch by an accepted entry. Under C6 the members fit the depth.

*Proof.* Let the entry be in block $t$, and let the tile be built after block $t_c$.

For unit tile $y$, the position gives $e(t)=y$, so $g_y$ is filed at $y$. This happens in time, since $e(t_c)\ge U(t_c)>y$ gives $`t<t_c`$.

For pair tile $i$, positions $4i-1$ and $4i$ give $x=2i$, and positions $4i+1$ and $4i+2$ give $x=2i+1$. In both cases $`2i\in\{x-1,x\}`$, and $`g_{2i}`$ goes to $`\mathrm{Log}_i`$. This too happens in time, since $`e(t)\le 2i+1<e(t_c)`$.

The tiles that exist at genesis cover no entry's position, as $e(t)\ge K$ and $x>K$. The converse is C4. As for size, a unit tile takes entries from $E$ blocks, and $`En_b<2\cdot 3^D`$. A pair tile takes them from epochs $2i-1$ to $2i+1$, and $`3En_b<2\cdot 3^{D+1}`$. ∎

**Lemma 3 (paths).** Let a path with label $d$ and depth at least 1 lead from $y$ to the root of a tree with label $d$. Then either there is a collision, or the depths agree and $y$ is a level-0 value. If $y$ is presented as the hash of an input, then that input is the one that consensus hashed, or there is a collision.

*Proof.* The root is an output in the domain $(d,D')$, so a path of another depth gives a collision across domains. Suppose that the path's value at level $l\ge 1$ is a node of the tree. The three values that the path hashed are that node's children, or collide with them. If they are the children, then the path's value at level $l-1$ is in the tree too. Descend to level 0, where every value has a known input. ∎

**Lemma 4 (reads).** Take a chain with no collision among the evaluations of consensus and of the witnesses. Then a read under $mk$ in an accepted statement names a tile built on this chain, it has $\sigma'=\sigma(\text{tag epoch})$, and its tag is not a member of that tile. Conversely, if a tag is not a member of a tile and is neither 0 nor $\top$, then a read exists.

*Proof.* First, $R$ is the root of a tile that has been built. In a slot it is the root of a tile $`y<U(h)`$. In a catch-up proof, Lemma 3 makes $R$ a level-0 value of the archive tree at some $u\le U(t-1)$. The read presents $R$ as a $tn$ output, so it is not the empty value.

By Lemma 3 again, the read hashed one of that tile's triples, in that tile's domain. The domain fixes the name and $\sigma'$. The triple gives $`k_j<g<k_{j+1}`$ in the sorted list, so $g$ is not a member.

Conversely, take the largest $j$ with $`k_j<g`$. Then $`j\le n<2\cdot 3^{D'}`$ and $`k_{j+1}>g`$, and both $k_j$ and $`k_{j+1}`$ lie in triple $\lfloor j/2\rfloor$. ∎

## 4. No double spend, and pruning

**The game.** The adversary outputs a valid chain, on any fork. It wins if extraction fails, or if the extracted witnesses show one of the following.

- (i) Two spend slots have the same note leaf.
- (ii) The note leaf of a real slot is not a leaf that consensus appended with the same $(cm,\mu,amt,s_0,pos)$.
- (iii) The note leaf of a real slot is a proved leaf whose output slot did not hold a note commitment with the same opening.

The argument is that of the opening example, with one complication: a pointer may have passed through many checkpoints and ports on its way to a spend. We must show that every position it passed was read by some proof. For a key $mk$, call a position *cleared* if a read under $mk$ in some accepted statement covers it. Order slots by block, transaction, part and index.

**Lemma 5 (binding and pointers).** Fix a chain with valid witnesses and no collision.

- (a) Real slots have the same note leaf if and only if they have the same $mk$, and then they have the same $s_0$ and $ak$.
- (b) A slot with a checkpoint source has an earlier checkpoint slot with the same note leaf, $C''=C$ and a smaller anchor.
- (c) Events (ii) and (iii) do not occur, and a real slot has $s_0\le e(h)$.
- (d) If $[A,Z)$ is cleared and a read turns $Z$ into $Z'$, then $[A,Z')$ is cleared.
- (e) If port $P_j$ of a catch-up chain opens to $(mk,S,C)$ in any witness, then $[S,C)$ is cleared.
- (f) For a real slot, $[2s_0,Z)$ is cleared.
- (g) No spend slot with key $mk$ has a position that is cleared for $mk$.

*Proof.* (a) Equal $\lambda$ gives equal $(cm,\mu,amt,s_0,pos)$, then equal $(rcm,pk,val)$, then equal $(nk,ak)$, and so equal $mk$. Equal $mk$ gives equal $\lambda$.

(b) By Lemma 3, consensus appended a proved leaf with the string $ck(C)$ in a block $t'\le h$. By rule 6 that string was either a note commitment, which would be a collision across domains, or was emitted by a checkpoint slot in block $t'$, whose anchor is below $t'$. Equal strings give equal $(mk,C)$, and (a) gives equal note leaves.

(c) With a note source, Lemma 3 finds the leaf at a height of at most $h$. A proved string that is a note commitment cannot also be a checkpoint string, and it has only one opening. With a checkpoint source, induct through (b). A port never excuses a slot from rule 2, so there is no third case.

(d) Let $p\in[A,Z')$. If $`p<Z`$, it is already cleared. Otherwise $`2y\le Z\le p<2y+2`$ for a unit read, or $`4i-1\le Z\le p<4i+3`$ for a pair read, so the read covers $p$.

(e) By C3, proof $j$ is accepted, and with no collision its own opening of $P_j$ is $(mk,S,C)$. Induct on $j$. For $j=1$ the proof starts from the empty interval $[S,S)$. For $j>1$ it opens $`P_{j-1}`$ to $`(mk,S,C_{in})`$, so $`[S,C_{in})`$ is cleared. Apply (d) along the reads, and use $C\le Z$.

(f) Induct on the order of slots. With a note source, $[2s_0,Z_0)$ is empty. With a checkpoint source it is cleared by (b), since the earlier slot had $C''\le Z$. If the pointer then jumps to a port's $C'$, a position in $[2s_0,C')$ is either below $Z_0$ or, since $S\le Z_0$, in $[S,C')$, which is cleared by (e). Apply (d) along the slot's reads.

(g) Suppose that a read under $mk$ covers the spend's position. By Lemma 2, the spend's real tag for the tag epoch is a member of the named tile. By Lemma 4 the read used this same tag, and it is not a member. ∎

**Theorem 1 (no double spend).** In both variants, the adversary wins with probability at most $`\varepsilon_{ext}+\mathrm{Adv}^{cr}`$.

*Proof.* Unless extraction fails or there is a collision, Lemma 5 applies, and (c) settles (ii) and (iii). For (i), let spends 1 and 2 have one note leaf and come in this order, in epochs $e_1\le e_2$.

Spend 1 comes after the note's creation: its position is $p_1\ge 2e_1\ge 2e(h_1)\ge 2s_0$. By (f) and (g), $p_1$ lies outside the interval $[2s_0,Z_2)$ that spend 2 has walked. So it lies beyond that interval: $2e_1+1\ge p_1\ge Z_2\ge 2f_2$, which gives $e_1\ge f_2$.

Thus $f_2\le e_1\le e_2\le x_2$. Entry 2 shows $`\tau_{e_1}(mk)`$, and C4 looks for it in $`\mathrm{Set}_{e_1}`$, where entry 1 filed the same value. So entry 2 is rejected. ∎

The proof uses no finality, honesty, liveness or wallet rule, and it holds even if tags collide. By (ii), (iii) and rule 1, a spend also counts exactly the value that was fixed when its leaf was made. For a mint that value must come from the public $amt$ alone, since nobody proves anything about a mint's string and its $val$ could be anything.

**Upgrades.** Provided that every tile satisfies Lemma 2, the proof needs of the clock only monotonicity and $K\le U\le e$, and it allows any schedule identifiers and an archive tree with both kinds of tile. An upgrade must therefore not build a pair tile whose log began late. A change of $K$ must keep the clock's offset. A change of depth, as the load grows, needs catch-up circuits for every past depth, or old notes become unspendable. We have not analyzed these changes further, nor a change in the width of tags.

**A pruning validator.** It remains to show that a validator can enforce C1 to C6 from a short *window* of recent sets. Let it keep a finalized height $\Phi$, the largest tip that it has held minus $\phi$, which never decreases. It moves only to chains that share its blocks up to $\Phi$; a deeper reorganization needs a rebuild from block bodies. On a move it undoes the filings, log items, tiles and appended leaves above the fork.

The validator drops $`\mathrm{Set}_y`$ once $e(\Phi)\ge y+2$, and $`\mathrm{Log}_i`$ once $U(\Phi)\ge 2i+2$. It keeps all tile roots, and every $X_u$, which they determine. Of the note tree it keeps the growing edge as it stood after each block from $\Phi$ on, so that it can return to a fork, and the roots at multiples of $\gamma$ from height $\mathrm{st}(e(\Phi)-1)$ on.

**Lemma 6 (pruning).** The validator never searches, writes, undoes or builds a tile from a dropped set or log, and never needs a dropped root. So it decides validity exactly on chains that share its blocks up to $\Phi$. Its sets hold the tags of at most $2E+\phi$ blocks. In the pair variant, once $U(\Phi)\ge K+3$, its sets and logs fit in $(4E+\phi)n_b$ values.

*Proof.* Every block that is later applied or undone has $t>\Phi$. If $`\mathrm{Set}_y`$ has been dropped, such a block touches only sets of epochs at least $x-1\ge e(t)-1\ge y+1$. Also, tile $y$ was built at or below $\Phi$, because $U(\Phi)\ge e(\Phi)-1>y$. If $`\mathrm{Log}_i`$ has been dropped, its tile was built at or below $\Phi$, and the block's entries have $x\ge e(t)\ge 2i+2$. An anchor that meets C1 in such a block has $e(h)\ge U(h)=x-1\ge e(\Phi)-1$, so its root is kept.

The sets still held come from heights in $[\mathrm{st}(e(\Phi)-1),\Phi+\phi]$. Since $`\Phi<\mathrm{st}(e(\Phi)+1)`$, that is at most $2E+\phi$ blocks.

For the pair variant, let $u=U(\Phi)$. The least log held is $i=\lfloor u/2\rfloor$, and $2i-2\ge K$. Sets of even epochs take no space of their own. An entry mined in epoch $2j$ has $`x\in\{2j,2j+1\}`$, so its filed and logged values agree and are stored once. And if $`\mathrm{Set}_{2j}`$ is held then so is $`\mathrm{Log}_j`$, as $2j+2\ge e(\Phi)+1>u$.

That leaves the logs and the odd sets. Entries in held logs have $U(h)\ge 2i-1$, so $t>\mathrm{st}(2i-1)+\Lambda$. The tip is below $\mathrm{st}(u+1)+\Lambda+\phi\le\mathrm{st}(u+2)$. If $u=2i+1$, the logs span at most $3E+\phi$ blocks, and the only odd set held is $2i+1$. If $u=2i$, they span at most $2E+\phi$ blocks, and the odd sets held are among $2i-1$ and $2i+1$. Either way the total is at most $4E+\phi$ blocks of $n_b$ values. ∎

## 5. Completeness and the cost of age

The rules refuse every second spend. They must also accept a first one, however long the note has waited, provided that nothing has gone wrong with its tags. Say that a note is *blocked at* epoch $y$ on a chain if $\tau_y(mk)$ is 0 or $\top$, or if an accepted entry shows it for $y$. The note is *unblocked* if there is no such $y$. A spent note is blocked, and Section 6 shows that it is hard to block a note in any other way.

The cost of a spend depends on the number $r$ of epochs between its source and the frontier. The slot reads the last $K$ of them, and catch-up proofs take the rest. The retry in our opening example has $r=5$: a catch-up proof reads tiles 10 and 11, and the slot reads tiles 12 to 14.

**Theorem 2 (completeness).** Let $t\ge 2$, $h=\gamma\lfloor(t-2)/\gamma\rfloor$, $f=U(h)$ and $x=f+1$. Then C1 holds for block $t$. For this or any other anchor that meets C1, let an unblocked note have a source with pointer $Z_0$ in the note tree after block $h$, and put $r=f-\lfloor Z_0/2\rfloor$. Given the keys and openings, a signature, the source's path in that tree and one copy of the tiles to be read, the note has a valid spend slot whose entry passes C4, at the following cost.

- (a) If $r\le K$, the slot has no port and makes $\max(0,r)$ reads. A spend slot with this source and no port exists only in this case.
- (b) If $r>K$, the plain variant takes $r-K$ catch-up reads, in at most $\lceil(r-K+26)/27\rceil$ groups.
- (c) If $r>K$, the pair variant takes $r'\le(r-K+3)/2$ pair reads, in at most $\lceil(r'+26)/27\rceil$ groups.

The groups may be split among catch-up proofs in any way.

*Proof.* Since $h-\Lambda\ge t-1-\gamma-\Lambda\ge t-E$, we have $U(h)\ge e(t)-1$, which gives C1. The openings and the path satisfy rules 1 and 2. The note is unblocked, so its entry passes C4, and by Lemmas 2 and 4 it has a read of every tile that has been built. Paths in the archive tree are computed from the tile roots, which every validator keeps.

(a) Read tiles $y=\lfloor Z_0/2\rfloor,\ldots,f-1$, all of which are among the last $K$. The pointer ends at $2f$, unless it was at least that to begin with. If instead $r>K$, then $`Z_0<2(f-K)`$. No read of rule 4 applies, and without a port $`Z=Z_0<2f`$.

(b) Take $S=Z_0$ and $u=f\le U(t-1)$, and read tiles $y=\lfloor Z_0/2\rfloor,\ldots,f-K-1$, with each proof exporting its final pointer. The pointer ends at $2(f-K)$, and the slot reads the rest. A run of $n'$ consecutive indices meets at most $\lceil(n'+26)/27\rceil$ aligned groups.

(c) Let $i_0=\lfloor(Z_0+1)/4\rfloor$, and let $i_1$ be least with $4i_1+3\ge 2(f-K)$. Then $`4i_0-1\le Z_0<2(f-K)\le 4i_1+3`$, so $i_0\le i_1$. The last pair tile in $X_f$ is $`i^{*}=\lfloor f/2\rfloor-1`$, and $K\ge 2$ gives $`4i^{*}+3\ge 2f-3\ge 2(f-K)`$, so $`i_1\le i^{*}`$. The reads of pair tiles $i_0,\ldots,i_1$ leave no gap, since $4i+3=4(i+1)-1$, and the slot continues as in (a). Finally, $4i_1\le 2(f-K)$ and $4i_0\ge Z_0-2\ge 2(f-r)-2$ give $r'=i_1-i_0+1\le(r-K+1)/2+1$. ∎

To be mined, the transaction also needs free indices in the note and archive trees, room under C6, its fee, dummy entries that pass C4, and a miner who is willing to include catch-up proofs.

## 6. No blocking

Everyone who sees a broadcast transaction learns two of a note's tags, and a delegated prover can compute them all. Whoever got one of them filed would make the note look spent in that epoch. A closed epoch's tile never changes, so the damage could be permanent.

The defense is that nobody gets to choose the values in an entry. A real entry needs its owner's signature, and even a dummy entry must be proved to be a hash output. To show someone else's tag, an attacker who cannot forge proofs must therefore forge a signature or find a collision.

**Tag collisions.** An input of $`\hat{H}_{tag}`$ with index $i$ *offers* the two halves of its output for epochs $2i$ and $2i+1$. An input of $`\hat{H}_{dum}`$ with expiry $x$ offers them for $x-1$ and $x$. $\mathrm{Adv}^{tc}$ bounds the probability of outputting two different inputs that offer the same value for one epoch, or an input that offers 0 or $\top$.

**The game.** The challenger generates the signature keys and gives out every $ak$. The adversary chooses everything else, including all $nk$, $rcm$ and $\rho$, and all blocks. So it stands for senders, delegated provers, observers and miners together. No honest signing key is ever revealed.

An oracle *Sign* plays the device. It takes $ak$, the signed data with their input digests, an index $i$, and an opening $(\zeta,\omega_1,\ldots,\omega_L)$ of input digest $i$, where each $\omega_l$ comes with a preimage under $`H_{leaf}`$ or $`H_{empty}`$. It computes $sd$, records $(ak,sd,i)$ with the note leaves among the $\omega_l$, and returns a signature on $(sd,i)$. A note with key $ak$ is *signed away* on a chain if an accepted transaction has an $sd$ for which some record $(ak,sd,i)$ lists the note's leaf.

The adversary outputs a valid chain, a note on it with an opening under an honest $ak$, and an epoch $y$. It wins in either of two cases.

1. The note is not signed away, and yet it is blocked at $y$.
2. An accepted transaction signs the note away, and yet does not contain its real entry.

**Theorem 3 (no blocking).** (a) The adversary wins with probability at most

```math
\beta=\varepsilon_{ext}+\varepsilon_{sig}+\mathrm{Adv}^{cr}+\mathrm{Adv}^{tc}.
```

(b) If $\hat{H}$ is a random oracle that is evaluated $q$ times in all, then $\mathrm{Adv}^{tc}\le(q^2+3q)/2^{256}$.

*Proof.* (a) Extract the witnesses, and suppose that there is no collision among the evaluations of consensus, the witnesses, Sign and the adversary's opening. Let an accepted transaction have a recorded $(sd,i)$. Its input digest $i$ is then the recorded one, so it has the same $L$, $\zeta$ and $w_L$, and unwinding rule 7 gives the same $\omega_l$ for all $l$. A note leaf is not the empty value, so the spend slots of part $i$ have exactly the recorded note leaves. By the argument of Lemma 5(a), a slot with the note's leaf has the note's key. This rules out case 2.

In case 1, a tag of 0 or $\top$ counts toward $\mathrm{Adv}^{tc}$. Otherwise an accepted slot shows $\tau_y(mk)$ for $y$, and its witness holds an input that offers this value for $y$. If that input is not $(mk;\sigma(y),\lfloor y/2\rfloor)$ in the domain $tag$, we have a tag collision. If it is, the slot is a spend with key $mk$. So it has the note's leaf and $ak$, and a valid signature on its $(sd,i)$. Either that message was never signed under $ak$, which is a forgery, or its record lists the note's leaf, and the note was signed away after all.

(b) The $j$-th new evaluation has two uniform halves. Each must avoid 0, $\top$ and at most one value per earlier input. The bound is the sum of $2(j+1)2^{-256}$ over $j\le q$. ∎

The bound in (b) reaches 1 at $q=2^{128}$. It relies on no secret, no salt from the block and no limit on mining power, unlike the bound in Section 6 of [routed nullifiers](routed-nullifiers.md), whose tiles keep only 184 bits of each member.

**Quantum queries.** For $q$ quantum queries to the random oracle, counted as in Section 1, we get $`\mathrm{Adv}^{tc}\le\frac{16}{3}(q+2)^3/2^{256}+2^{-510}`$. Indeed, call a database of the compressed oracle bad if it holds a tag collision. By the count in (b), a new entry turns a good database with fewer than $s$ entries bad for at most a fraction $2(s+1)2^{-256}$ of its values, and no entry turns a bad one good. Lemma K4c of [our toolkit](../quantum-proofs/quantum-oracle-kit.md) and $`\sum_{s\le q}\sqrt{s+1}\le\frac{2}{3}(q+2)^{3/2}`$ give the first term, and Lemma K4e gives the second. This bound [is](../../code/sets/flat-evolving-tags/bounds.out) $2^{-61.6}$ at $q=2^{64}$ and reaches 1 at $2^{84.5}$, while generic collision search ([Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002)) takes about $2^{85}$.

**Corrupted keys.** Let the adversary ask for honest signing keys as it goes, and win only under a key that it has not asked for. The proof of (a) still holds, with $`\varepsilon_{sig}`$ and $`\varepsilon_{ext}`$ taken for adversaries that make such calls. Deriving that $`\varepsilon_{sig}`$ from security for one key, by guessing the key, costs a factor of the number of keys. Theorem 7 on [ladder hypertree signatures](../signing/ladder-hypertree-signatures.md), the form without oracles that a circuit needs, is for a game with no corruption. That page carries it over to adaptive corruption at a factor of the number of devices.

**Outputs.** The theorem speaks only of inputs, but the signature protects outputs too. Barring a collision, $sd$ fixes the output strings and their $amt$ (C2), and a commitment has one opening. So a new proof under the same signature makes notes of the signed values. It matters that $amt$ is signed: otherwise a delegated prover could set $amt:=val$ and empty the change output.

**Dummies.** A dummy entry in our design needs no signature. So a party that knows $\rho$ can kill a pending version by getting its dummy entry filed first. This blocks no note, and we have not analyzed binding $\rho$ to the signed data.

## 7. Privacy and healing

Tags, ports and the other strings that a wallet derives from its secrets are PRF outputs. They look random, except that showing the same one twice is visible. Theorem 4 makes this exact, and lists what else an observer learns. Healing then comes down to arithmetic on epochs: Lemma 7 works out when a tag can appear twice.

### 7.1 What an observer sees

**The game.** The challenger runs honest wallets under W1 to W4. The adversary plays miners, tile servers, aggregators, senders and other users, and drives the wallets through five oracles.

- *Chain* sets the valid chain that a wallet sees.
- *Address* returns an address $pk$.
- *Adopt* gives a wallet a leaf of the chain, for a note or a checkpoint, with its path. The call refers to an honest output or, for a note, supplies an opening. A second adoption of the same leaf input is ignored.
- *Fetch* names a tile, and a note or a decoy. The wallet sends the lookup if W2 and W3 allow it, and the adversary answers.
- *Tx* names slots, modes, sources, catch-up chains, outputs and the other signed data. The wallets sign, prove and hand out the transaction, or return failure, as they do if a named note is not a leaf of their chain or fills two spend slots.

Wallets treat a note that is signed away as spent. A hit has no effect until a proof needs that read, and then the proof fails. So the game treats the retrieval of note paths, memos and spent status as ideal. It also hands a hidden $rcm$ to its payee in secret, so a ledger must add the errors of encrypting memos.

Wallets stay honest to the end. A wallet or host that is corrupted later would reveal keys that must explain the values already shown, and the PRF assumption does not let a simulator supply them.

**The leakage.** A *point* says where a pseudorandom value came from: which secret key, which input and, for $\hat{H}$, which half. Each decoy is a point of its own. The *shown fields* are addresses, hidden note commitments, tags, the halves of dummy entries, prefixes, checkpoint strings, ports and input digests. Each gets a *serial number*, equal for two fields exactly when they show the same point. For instance, an entry that shows $`\tau_{13}`$ and a later lookup of $`\tau_{13}`$ share a serial number. The leakage $\mathcal{L}$ lists:

- for each shown field, its length and serial number;
- for each message from a wallet, its time and connection;
- for each lookup, the tile and $\ell$;
- for each oracle call, whether it succeeds;
- for each transaction, $x$, the anchors and frontiers, the numbers of parts, slots and outputs, the port flags, the lengths and group counts of catch-up chains, the public amounts, the other signed data, and any outputs opened to the adversary.

The *ideal world* builds the wallets' messages from this list and the chains. Proofs are simulated, hits count as successful reads, and each field is a prefix of a uniform 256-bit value kept for its serial number.

**Theorem 4 (privacy).** An efficient adversary distinguishes the real view from the ideal one with advantage at most

```math
\Delta=2\varepsilon_{zk}+\beta+2\mathrm{Adv}^{cr}+2\mathrm{Adv}^{prf}.
```

*Proof.* The one obstacle to a routine hybrid argument is that a hit makes a wallet fail, in a way that depends on its tag. Let Bad be the event that a proof, for a note of the wallet's chain that is not signed away, needs a read whose answer was accepted against a root of that chain and was a hit. The challenger can test Bad without extraction.

In the real game, the adversary and the wallets together, using Sign, form an adversary for Section 6. On Bad, Lemma 3 either gives a collision or puts the tag in a triple that consensus hashed. The tag is then 0, $\top$ or a member of the tile, and by Lemma 2 the note is blocked. So $\Pr[\mathrm{Bad}]\le\beta+\mathrm{Adv}^{cr}$. We now pass through five games.

- $G_1$ simulates the proofs. All statements are true, so this costs $`\varepsilon_{zk}`$, and Bad now has probability at most $`\beta+\mathrm{Adv}^{cr}+\varepsilon_{zk}`$.
- $G_2$ ignores hits, and agrees with $G_1$ until Bad. From here on witnesses and signatures are unused, and the control flow depends only on the calls, the chains, the shown strings and which answers were accepted.
- $G_3$ replaces the functions keyed by $nk$ with random ones. Since $nk$ is used only as a key, this costs $\mathrm{Adv}^{prf}$.
- $G_4$ draws $mk$ independently for each note. It agrees with $G_3$ unless two notes share $\lambda$, which costs $\mathrm{Adv}^{cr}$.
- $G_5$ replaces the functions keyed by $mk$, $\rho$, $\zeta$ and hidden $rcm$. These are now independent, uniform and used only as keys, so this costs $\mathrm{Adv}^{prf}$.

In $G_5$ distinct points carry independent uniform values, and $sd$ is computed from shown strings. This is the ideal world. ∎

### 7.2 When a tag appears twice

A tag can appear in a lookup and then in a version, in a version and then in a lookup, or in two versions. Parts (a) to (c) of the next lemma take these in turn, and parts (d) and (e) give the waiting times. From here on, all chains share one clock and one schedule $\sigma$. We use three hypotheses on timing.

- **T1.** After any host acts for a note at tip $v$, every later action for that note has a tip of at least $v-\delta$.
- **T2.** After such an action, every later chain keeps the blocks up to $v-\phi$.
- **T3.** All hosts of a note share $`x^{*}`$ and the note's spent status.

**Lemma 7 (repeats and waits).** For each note, the following hold.

- (a) Under T1, a tag that has been looked up is never shown in a later version.
- (b) Under T2 and T3, if a tag shown by a version is later looked up, then no chain from then on accepts a transaction with that version's $sd$, barring a collision. So, with T1, the entry of a spend that stays mined shares no point with any lookup.
- (c) Versions with expiries $x$ and $x'$ share the point of a tag exactly if $|x-x'|\le 1$. Under T3, a newly signed version has $`x'\ge x^{*}+2`$.
- (d) Let a version have expiry $x$ and anchor $h\ge\Lambda$. The least anchor that W3 allows next is $h'=\mathrm{st}(x+1)+\Lambda$, and $`E<h'-h\le 2E`$. The version is valid below height $\mathrm{st}(x+1)$, and $`E-\Lambda<\mathrm{st}(x+1)-h\le 2E-\Lambda`$.
- (e) Under T1, every version handed out before a loss of state at tip $v$ has $x\le U(\mathrm{an}(v+\delta))+1\le e(v)+1$, so W6 restores the bound on $`x^{*}`$. The wait ends at tip $\mathrm{st}(e(v)+2)+\Lambda+a$.

*Proof.* (a) By W2, a lookup at tip $v$ is for an epoch below $U(\mathrm{an}(v-\delta))$. A version at tip $v'\ge v-\delta$ shows epochs of at least $U(\mathrm{an}(v'))$, and both $U$ and $\mathrm{an}$ are monotone.

(b) Let the version have expiry $x$. At the lookup, W3 gives $U(\mathrm{an}(v))>x$, so $\mathrm{st}(x+1)\le v-a-\Lambda\le v-\phi$. A transaction with this $sd$ also has expiry $x$. It therefore lies below $\mathrm{st}(x+1)$, in blocks that all later chains share with the present one. But on the present chain it would sign the note away, and W3 would have barred the lookup. The last claim follows with (a).

(c) The epochs shown are $`\{x-1,x\}`$ and $`\{x'-1,x'\}`$. For a newly signed version, W3 gives $`x'-1=U(\mathrm{an}(v))>x^{*}`$.

(d) Lemma 1 gives $h'$, which is a multiple of $\gamma$. Both ranges follow from $`\mathrm{st}(x-1)+\Lambda\le h<\mathrm{st}(x)+\Lambda`$, which holds since $U(h)=x-1$ and $h\ge\Lambda$.

(e) The earlier tip was at most $v+\delta$, and $v+\delta-a-\Lambda\le v$. The last claim is Lemma 1. ∎

At the default parameters, a version lives for 0.75 to 1.75 epochs, and a retry can follow after 1 to 2. Both are counted from the anchor, which is 8 to 15 blocks old. Fetching the retry's reads adds $\delta$ blocks and the random wait $w$.

The pause of W1 lasts 2.7 hours, or 3% of an epoch, and trims the longest life to 1.72 epochs. At the widest margin, $\delta=\Lambda+a$, it would last 21.5 hours. A wallet that has lost its state waits 1.25 to 2.25 epochs, or 4.5 to 8.0 days, plus the pause. Since $x$ is signed and fixes $U(h)$, the anchors $h\ge\Lambda$ under which one signature can be proved span at most one epoch.

We can now state healing as a game. Two notes are both ready to spend, and either may have been exposed by any number of dropped versions. If their spends have the same shape, the adversary cannot tell which one is spent.

**Corollary 1 (entries heal).** Assume T1, T3 and one schedule $\sigma$ and clock for all chains. After any calls, the adversary names two newly signed Tx calls that differ only in the note of one spend slot, $N_0$ or $N_1$, and its source. The notes have equal value, both calls see one chain and would succeed from cached answers, and their port flags, lengths of catch-up chains and group counts agree. Call $b$ is run over an anonymous connection, with decoy lookups only, and no later call names $N_0$ or $N_1$. Then the views for $b=0$ and $b=1$ are within $2\Delta+n_s^2/2^{256}$, where $n_s$ also counts nonces.

*Proof.* Pass to the two ideal worlds. By Lemma 7(a) and (c), the two tags of $N_b$ have new serial numbers, and they never occur again. Input digests, dummy entries and hidden outputs have new keys. Ports and checkpoint strings are new points unless a nonce repeats, which has probability at most $n_s^2/2^{257}$ in each world. All other leakage is equal. ∎

The corollary does not cover a lasting split of the chain. A note has the same $mk$ on both branches, so its tags agree wherever $\sigma$ does. That includes every epoch whose identifier was fixed before the split, and all epochs if neither branch changes it.

### 7.3 What does not heal

The corollary compares spends of the same shape, whose reads have already been fetched. Both conditions matter. Each drop moves the frontier at least two epochs further from the note's source, which soon makes the note stale. And a retry has to prove that the dropped version was not mined, so it must read one of the very tags that were exposed.

**Proposition 1 (what a drop leaves behind).** Fix chains with valid witnesses and no collision.

- (a) Let the first version of an unblocked note have anchor $h$ and $f_1=U(h)$, and let the note's best source have $r=f_1-\lfloor Z_0/2\rfloor$. Then $r\ge-1$. After $n$ drops, let the next version have $f=f_1+2n+j$, with $j\ge 0$. With no new checkpoint, it avoids a port exactly if $r+2n+j\le K$. After W6, only sources with $\lfloor Z_0/2\rfloor\ge e(v)+2-K$ can avoid one.
- (b) Let a version have expiry $x$, and let a later spend of the same leaf, with $f>x$, be accepted. Then an accepted statement contains a read, under the note's key, of a tag that the version showed.
- (c) If that read was fetched by prefix, a server that holds the version matches it with certainty. In the ideal world, a lookup on a point that was not shown matches with probability $2^{-\ell}$.

*Proof.* (a) The condition for avoiding a port is Theorem 2(a), and after W6 we have $f\ge e(v)+2$. For $r\ge-1$ there are two cases. If $Z_0\le 2s_0$, use $s_0\le e(h)\le f_1+1$. Otherwise Lemma 5(f), on the chain up to $h$, shows that position $Z_0-1$ is covered by a tile built by height $h$, so $Z_0\le 2f_1$.

(b) We have $`2s_0\le 2x<2f\le Z`$, so position $2x$ is cleared, by Lemma 5(f). Only $(\mathsf{u},x)$ and $(\mathsf{p},\lfloor x/2\rfloor)$ cover it, and their tag epochs lie in $`\{x-1,x\}`$. Part (c) is immediate. ∎

So at $K=3$, and without a new checkpoint, a note stays fresh through one drop only if $r+j\le 1$, through two only if $r=-1$ and $j=0$, and never through three. Here is what the proposition and $\mathcal{L}$ mean in practice.

**Stale inputs stand out.** A port marks its slot as real, group counts show the note's age, and a stale retry tends to repeat the shape of the attempt before it. Miners can refuse all such transactions without naming any note.

**A lookup can date a retry.** A tile server that learns a dropped version can watch for the prefixes of its tags. Other wallets give some cover in the recent tiles, since every slot sends a lookup to each of them. A bucket of 64 members thus draws about 64 lookups per epoch, or one every 80 minutes, at any steady load. In a given minute, one matching prefix therefore points to a retry with a likelihood ratio of about 81, and two with a ratio of about 6,500. Over 15 minutes the ratios are 6 and 34.

Rule W5 is meant to widen this cover to all the traffic during the wait $w$. It needs a list of the epochs shown, and we have not analyzed it. Buckets of old tiles have almost no cover. So our design does not meet the stronger form of Corollary 1, in which the wallet's readiness to spend may depend on $b$.

**Other lookups leak too.** A server that links a wallet's connections learns a note's age from their number. In the pair variant, a read of unit tile $2i$ and a later read of pair tile $i$ use the same tag, which links two sessions. Finding out from the tiles whether a note is spent would take one private lookup per tile, so wallets rely on their own records. We leave private retrieval open.

**Shapes are uniform only by convention.** For about $\delta$ blocks after each step of $U(\mathrm{an}(v))$, W2 holds back every note that needs the newest tile. A transaction made then would reveal a young note, which is why W1 pauses all wallets. Consensus enforces neither this pause nor the choice of frontiers and splits.

**Provers and payees can link.** A delegated prover holds $mk$, and can link all of a note's versions forever. A payee recognizes a retry by its own output.

**Lost state costs privacy.** Theorems 1 to 3 use no wallet state, and the device keeps none. But T3 and W5 use records that the seed and the chain cannot restore. Without them, versions can share tags, and a mined spend can show a tag that was looked up. A known loss costs the wait of W6, which pushes notes into catch-up. If $\rho$, $\zeta$ and the nonces come from a counter, an undetected rollback repeats them for all to see. Checkpoint nonces must be saved in memos; losing them costs catch-up proofs, but no funds.

## 8. Parameters and costs

Two values separated by a slash are for 100 / 50,000 transactions per second, with two slots each. An epoch then has $n=6.14\cdot 10^7$ / $3.07\cdot 10^{10}$ entries, and the least depth with $`n<2\cdot 3^D`$ is $D=16$ / 22. A year has 102.7 epochs. We use [profile P1](../../conventions.md), in which proofs have round error $2^{-128}$ and digests have 256 bits. The counts come from [rules_costs.py](../../code/sets/flat-evolving-tags/rules_costs.py), [pruning_schedule.py](../../code/sets/flat-evolving-tags/pruning_schedule.py), [bounds.py](../../code/sets/flat-evolving-tags/bounds.py) and the prototype circuits of Section 10.

### 8.1 Hash calls

**A fresh input.** Most of a slot is Merkle paths.

| Step | Hash calls |
|-|-|
| $pk$, $cm$, $\lambda$ and $mk$ (two calls for each of the last three) | 7 |
| Five tags, and the dummy entry | 4 |
| Checkpoint source, emitted checkpoint and port | 5 |
| Path in the note tree, $D_F$ | 30 / 36 |
| Three reads, $3(1+D)$ | 51 / 69 |
| Total | 97 / 121 |

Rule 7 adds one call per slot and one per part, and the 256-bit comparisons are not hash calls. The signature check is much larger than all of this, at 640 calls for a [ladder hypertree signature](../signing/ladder-hypertree-signatures.md). That scheme signs 256-bit messages, so it signs a hash of $(sd,i)$, under $H$ in a domain of its own. Both values are public, so consensus can compute this hash outside the circuit, and a collision in it counts toward $\mathrm{Adv}^{cr}$.

Counted in the same way, and with 256-bit members in its tiles (which it calls keys), an input with [routed nullifiers](routed-nullifiers.md) takes 232 / 273 calls, four more than [at one call per hash](../../code/sets/routed-nullifiers/costs.out). That design's own page counts one call per hash and uses 184-bit members, which gives 221 / 269. At one call per hash our slot takes 93 / 117. We could spend the difference on keeping notes fresh for longer, since a slot with $K=10$ / 9 still takes fewer than 232 / 273 calls.

**Catch-up.** A group pays for 27 reads, their tags, the 13 nodes of its subtree and the 10 of its shared path. Each proof adds 7 calls.

| Tiles | Calls per group | Per epoch | A year-old note |
|-|-|-|-|
| Unit | $27(1+D)+14+13+10=496$ / 658 | 18.4 / 24.4 | 5 groups: 2,487 / 3,297 |
| Pair | $27(2+D)+27+13+10=536$ / 698 | 9.9 / 12.9 | 3 groups: 1,615 / 2,101 |

A year-old note has 100 epochs to catch up, and a lucky alignment saves one group. The page on routed nullifiers gives a leaner count for the pair variant, 1,005 / 1,317 calls for the whole input. That is 51 reads at 19 / 25 calls each, in tiles of 184-bit members, and 36 / 42 calls for the note itself, with no padding to groups.

A triple fills both the key and the message of a compression, so these counts need the tile's name and $\sigma$ to fit in the domain. At the ranges of Section 1 the two take 64 bits. That is all of BLAKE3's counter, and more than the 58-bit tweak of [our prover](../short-proofs/blake3-leaf-proof.md), of which the prototype's labels take 8. But the archive tree is full by epoch $`2\cdot 3^{13}<2^{22}`$, so a name needs only 23 bits, which leaves 27 for $\sigma$. On that prover the counts hold if reads check these narrower ranges. The prototype puts only the tile's index in the tweak, and fixes $\sigma$ as a constant. A digest in place of the short $\sigma$ would add a call to every catch-up read.

We cap a catch-up proof at 4,031 calls, the size of the largest wallet proof in Section 6.1 of [our binary-field proof system](../zero-knowledge/hiding-binary-iop.md). A full one spans 216 / 162 epochs, or 378 / 270 with pair tiles. With unit tiles, a 50-year-old note takes 24 / 32 proofs. Checkpoints avoid catch-up only at a price of their own. Staying fresh takes 34 of them per note per year, each with an input slot and a signed output that a payment with two inputs and two outputs cannot spare.

**Wider digests.** Our theorems depend on widths only through constants. Profile P2 has round error $2^{-256}$ and 384-bit digests, so each tag takes a call of its own, a slot takes 100 / 124 calls, and a group of unit tiles 509 / 671. An entry takes 96 bytes, and windows and tiles grow by half. With BLAKE2b-384, each call also takes several times as long to prove as a BLAKE3 call, by the same Section 6.1.

### 8.2 Proofs

We [ran the circuits of Section 10](../../code/sets/flat-evolving-tags/circuits/prove.out) on [our prover for BLAKE3 circuits](../short-proofs/blake3-leaf-proof.md). It reads 32 bytes from a call, so here each tag, and each half of a dummy entry, takes a call of its own, which adds 3 calls to a slot and 13 to a group of unit tiles. In a two-input proof, 1,308 *filler* calls stand in for two signature checks. The second row is [the circuit of routed nullifiers](../../code/sets/routed-nullifiers/circuit/prove.out) with the same filler. It has 184-bit members, one call per hash, two outputs and an input digest.

The proofs are hiding and have round error $2^{-128}$. Times are means of 20 proofs on one core of a Xeon 8375C, and repeated runs differ by 10 to 20%.

| Proof | Hash calls | Proving time | Size | Hash calls to verify |
|-|-|-|-|-|
| Two inputs | 1,517 / 1,565 | 0.19 / 0.20 s | 84 kB | 1,375 / 1,380 |
| Two routed inputs | 1,762 / 1,858 | 0.20 / 0.21 s | 87 / 89 kB | 1,430 / 1,455 |
| Catch-up, one group | 516 / 678 | 0.10 / 0.11 s | 70 / 73 kB | 1,189 / 1,249 |
| A year's catch-up, 5 groups | 2,552 / 3,362 | 0.40 / 0.46 s | 91 / 99 kB | 1,516 / 1,657 |
| … with pair tiles, 3 groups | 1,615 / 2,101 | 0.20 / 0.33 s | 85 kB | 1,399 / 1,425 |
| Full catch-up with pair tiles, 7 / 5 groups | 3,759 / 3,497 | 0.41 / 0.44 s | 103 / 100 kB | 1,710 / 1,669 |

Each proof has a large fixed cost. So our smaller slots save only 7 to 9 ms, which is within that variation, and 3 to 5 kB over routed nullifiers, while a note that is just one epoch too old needs a second proof of about 70 kB.

Verifying a proof takes 2 to 4 ms outside a circuit. We take the work of merging one to follow the last column, where a catch-up proof costs 0.86 to 1.24 times as much as the two-input proof. So old notes still make work for third parties.

Besides its proofs, a slot takes 64 bytes, and a catch-up chain adds a flag and 36 bytes per proof: 32 for the port, and 4 for the frontier and size. By C6 each catch-up proof pays the fee of four slots, so a note worth less than that per proof cannot pay its own way.

### 8.3 Validators and tile servers

**Validators** make one insertion and one or two searches per entry. Once per epoch they sort a set and compute 0.75 hashes per member, with $\Lambda-\phi=896$ blocks to do it in. The builder for routed nullifiers makes tiles of our shape when it is given 256-bit members, and [builds one of $2^{26}$ members in memory](../../code/sets/routed-nullifiers/native/tile_build.out) at 7.0 million per core-second. At that rate, and leaving out disk time, an epoch takes 9 core-seconds / 1.2 core-hours.

With $n_b$ equal to the mean load, Lemma 6 gives a window of 4.0 GB / 2.0 TB, before indexes and space for sorting. Filing both values of every entry would take about 8 GB / 4 TB, so filing only one gains a factor of 2. Pair tiles give that gain back, at 7.9 GB / 4.0 TB, and also double the sorting.

**Tile servers** hold every filed tag, 0.20 / 101 TB per year before inner nodes. Funds depend on this data, and its storage is neither checked nor paid for. The leaves of the note tree add as much again, and funds depend on them too: an anchor must be recent, so a wallet that has been offline needs them for a new path. The unfiled tags take the same space once more, but are needed only to replay the chain from block bodies.

A lookup sends a prefix of $\ell=20$ / 29 bits. Its answer has about 58 members and two paths of $64D$ bytes, 3.9 / 4.6 kB in all. Hand-outs alone send servers 600 / 300,000 lookups per second. A year of one note's reads comes to 0.40 / 0.48 MB over 103 connections, or about half that with pair tiles.

These sizes are averages for honest traffic. The key of a dummy entry is free, so about $2^{\ell}$ hashes give a filed value with a chosen prefix. Whoever has seen a dropped version, or holds $mk$, knows buckets of open epochs that the note will need. With about $2^{33}$ / $2^{42}$ hashes, and the proofs and fees for 10,000 slots, it adds 0.32 MB to the answer from one such bucket. Apart from that cost, only the size of the tile, 2.0 / 983 GB, limits this. The read inside the proof does not grow.

### 8.4 A population of notes

The average cost depends on how long notes are held. Having no data on that, we assume an *age distribution*: ages at spending are log-uniform between 4 hours and 2.5 years, 75% of slots are real, and nobody makes checkpoints. Then 49% of real inputs are stale, and catch-up adds the following on average. The third row is interpolated from the proofs of Section 8.2.

| Added by catch-up | Unit tiles | Pair tiles |
|-|-|-|
| Proofs per transaction | 0.77 / 0.83 | 0.74 / 0.75 |
| Hash calls per transaction | 1,120 / 1,490 | 810 / 1,060 |
| Proof bytes, and hash calls to verify | 74–85% | 67–74% |
| Lookups per real input | 28 | 14 |

The smaller slots save 270 / 304 calls per transaction over routed nullifiers, so under this distribution catch-up costs three to five times what they save. With unit tiles it also sends servers 4,200 / 2.1 million more lookups per second, seven times as many as the hand-outs do. These are spread over 0.5 / 252 TB, which servers must therefore keep at hand.

This load also sets the weight cap of C6. With unit tiles the average transaction weighs 3.5 / 3.7, so at $n_w=n_b$ blocks would carry only 56 / 27,400 transactions per second. The full load needs $n_w$ of 26,600 / 13.7 million, and the worst block then holds 1.8 times as many proofs.

## 9. Comparison

**With Tachyon.** We keep the 64 bytes of nullifiers per spend, the two-epoch window, entries that heal any number of times, and a wallet's ability to sync for itself. We lose [blind, keyless sync](../../goals.md#r15) by a service, [hidden age](../../goals.md#r17), [spends that look like outputs](../../goals.md#r14), [evidence built while an epoch is open](../../goals.md#r24), and a third party's ability to move a proof to a newer anchor. A transaction signed in the first quarter of an epoch also expires with that epoch, and so does not [survive a boundary](../../goals.md#r25).

**With routed nullifiers.** In [that design](routed-nullifiers.md) a note keeps one identifier for an era of 126 epochs. Ours is the end of the same family at which an era is a single epoch. This removes the third parties who build and certify long tiles. Entries heal within 2 epochs rather than 129, and a transaction that follows the wallet rules lives for 0.75 to 1.72 epochs rather than 0.125. In exchange, age is hidden up to 3 epochs rather than 252.

**With a static nullifier.** A lifelong nullifier [whose absence others prove in the clear](static-nullifier-exclusion.md) takes 32 bytes, and the wallet fetches no proof of absence. Its input needs little besides the path in the note tree, at any age. At one call per hash that is 36 / 42 calls (Section 9 of [routed nullifiers](routed-nullifiers.md)), against 93 / 117 for our fresh input, though others must then prove 82–114 calls for it. Such a nullifier cannot heal, but after a drop the owner can spend the note to themselves. That needs no new machinery, and links the dropped transaction only to one with no content. A miner who has seen the nullifier can censor that spend too.

**With the lower bounds.** Any version that cannot be linked to the others might have been mined, so a later spend must rule out each one separately. Our [barriers on healing](healing-exposed-nullifiers.md) turn this into lower bounds, for schemes that heal in their model. Section 9 there evaluates them at our loads.

- *Reads.* To heal in two epochs, a year-old note that reads on its own needs 26 / 31 reads, for the 96-byte memory cells assumed there. A shared table or a batch of notes lowers this. A scheme that only files and looks up per-note labels needs 51. We use 103, and pair tiles nearly meet the 51.
- *Window.* A two-epoch window needs 2.0 / 983 GB if an honest entry may be wrongly rejected with probability $2^{-128}$. Ours is twice that.
- *Time.* A retry must wait for the dropped version's life plus the lag of its own evidence. Lemma 7(d) meets this up to $\delta$ and $w$, though the lag $\Lambda$ is our own choice.
- *Lookups.* For its lookups to hide the tag of every epoch statistically, a wallet must download at least 7.7 MB / 3.8 GB per epoch of age, against our 3.9 / 4.6 kB. Retrieval that hides a lookup only computationally, or splits it among servers that do not collude, is outside this bound. To avoid just the match of Proposition 1(c), a wallet that remembers which tags it has exposed can download their tiles whole, though that download itself suggests a retry.

These bounds count reads and bits. They do not show that the calls inside a proof must grow linearly with age.

**Could catch-up be hidden?** The following idea is not worked out here. A part could verify the wallet's own catch-up proof as a [hidden child](../zero-knowledge/hidden-selector-child-proof.md), whose presence does not show, so that fresh and stale inputs look alike. Theorem 1 would then need extraction through this recursion. It is also open how to bind the child to the right archive root, and how to arrange the levels of recursion.

## 10. Related work, Lean and code

**Related work.** Static nullifiers come from Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and are used in Sapling and Orchard. Nullifiers that evolve by epoch, shown in pairs and checked against a two-epoch window, are Tachyon's, following [Bowe and Miers](https://eprint.iacr.org/2025/2031).

Catch-up has two close relatives. In proposals from [Miden](https://polygon.technology/blog/polygon-miden-state-model) and [Aztec](https://forum.aztec.network/t/global-state-epochs/2704), validators prune nullifiers and the spender proves non-membership under every root since the note was made, which is catch-up with a static nullifier. [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) review these in their paper on Bonsai, along with an older remedy from e-cash: coins that expire, so that the records of spent ones can be dropped. And in SNARKBlock, [Rosenberg, Maller and Miers](https://eprint.iacr.org/2021/1577) prove non-membership in a blocklist one chunk at a time, with the proofs tied by a hidden common input, much as ours are by ports. [Kim et al.](https://eprint.iacr.org/2025/767) let a user keep such a proof and update it, with constant work per item on the list.

Serial numbers that change with the period appear in the anonymous authentication of [Camenisch et al.](https://eprint.iacr.org/2006/454), in the credential revocation of [Lueks, Alpár, Hoepman and Vullers](https://eprint.iacr.org/2015/237), and in the rate-limiting nullifiers that [Revuelta et al.](https://eprint.iacr.org/2024/1073) evaluate. [Petkus](https://eprint.iacr.org/2024/1259) compares trees for non-membership, sorted Merkle trees among them. In Section 4.2.3 of that paper a dummy nullifier is proved to be a PRF output under a key of the user's choice, as ours is. An attacker can still sample dummies that fill a chosen bucket of the tree and so front-run a transaction, which the paper counters with randomness from the epoch and a proof of work. Our tiles keep whole values, so Theorem 3 needs neither, and such dummies only lengthen the answer to a lookup (Section 8.3).

[Kogan and Corrigan-Gibbs](https://eprint.iacr.org/2021/345) describe what lookups by hash prefix leak, and replace them with private retrieval, while [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832) privately delegate the updating of accumulator proofs. Two other ways to shrink a validator's state are the mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208), which archive old chunks of a filter, and the small anonymity sets of [Cachin and Wicht](https://eprint.iacr.org/2025/1124), which are pruned once used up.

**Lean.** A [Lean model](../../lean/sets/flat-evolving-tags/) proves the core of Theorem 1 in both variants, for the validator that prunes: no note is spent twice (`nds`), whatever reads, checkpoints and catch-up chains its pointer has passed through. It needs only $\Lambda\le E$, and a chain with $\Lambda=4{,}224$ has a double spend. The model has one chain, and its hashes and proofs are ideal. It also proves the numbers of reads in Theorem 2 and the main arithmetic of Lemma 7. Reorganizations, Merkle paths, blocking, privacy and all probabilities are outside it.

**Code.** The [code folder](../../code/sets/flat-evolving-tags/) has prototype circuits for the slot and for both kinds of catch-up proof, which are tested against the same rules on integers and against forged witnesses, and run on a prover in Section 8.2. They simplify Section 2 in the ways that its README lists. In particular they leave out input digests, signatures and rule C3, and there is no slot for the pair variant.

The folder also has exhaustive searches of small models with ideal hashes. One explores a pruning validator with forks, in both variants, and finds no double spend and no unspendable note. Others confirm the storage bounds of Lemma 6, and find none of the repeated tags that Lemma 7 rules out. They also show why the details are there. A double spend appears if a read is not bound to its tile's name or schedule identifier, or if a pair tile's log begins late. And if lookups at a hand-out ignore W2, a tag can be looked up and later shown.
