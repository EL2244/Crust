# The cell design on BLAKE3's public interface

[The cell design](cell-design.md) builds each shielded transaction from identical *cells*. A cell has two actions, each of which spends one note and makes one, and its proof consists mostly of BLAKE3 compressions. The design has two ways to call the hash. To save compressions, the *keyed-data mode* fills BLAKE3's key input with data, uses its counter as a tweak, and hides a value by hashing a secret beside it. Each of these asks more of BLAKE3 than collision resistance, preimage resistance and a PRF under its key. What does it cost to give up these shortcuts?

This page works out the *standard mode*, the design's default, which calls BLAKE3 only through its public interface. Binding is the easy half: keys become public constants, and ternary trees become binary. For hiding we use a *coset commitment*. Given a long random salt and random public constants, it is statistically hiding whatever fixed hash lies beneath it (Lemma C).

A cell then takes 826 hash calls instead of 634, where a call is one compression in a circuit. Its proof stays at about 59 kB, and a merge proof, which verifies proofs to combine them into one, spends 1.36 times as many calls to verify it. Transaction bodies and addresses keep their sizes.

Given witnesses for the accepted proofs, supply integrity now asks of BLAKE3 only collision and preimage resistance under fixed public keys. Extracting those witnesses still treats it as a random oracle, one level of proof at a time. With correct circuits, distinct hash keys, our prototype's proof shapes, round errors of at most $2^{-132}$, ideal hashes, no loss in those steps and, for spend authority, accounts with no transparent key and the theorem's hypotheses on devices, the bounds on supply integrity and spend authority for $2^{40}$ cells reach 1 at $2^{122.3}$ classical queries, or $2^{62.8}$ quantum ones (Theorem E). Privacy and the signature make further assumptions, and Section 5 lists everything that goes beyond the designers' claims.

We take rules and theorem numbers from [the specification](cell-specification.md), which is written in the standard mode. The long proofs of extraction, unforgeability and privacy on other pages are for the keyed-data mode, defined in A.12 of [the design](cell-design.md). Section 4 states their forms in the standard mode, and the appendices prove them.

A pair of counts such as 826 / 844 is for two depths of the tree that holds a block's notes. In the standard mode they are 15 and 24, enough for 100 and for 50,000 transactions per second. In the keyed-data mode they are the ternary depths 9 and 15.

## 1. What BLAKE3 claims, and what we use

[O'Connor, Aumasson, Neves and Wilcox-O'Hearn](https://github.com/BLAKE3-team/BLAKE3-specs) designed BLAKE3 as a hash, PRF, MAC, key derivation function and extendable-output function (XOF), with a target of 128 bits for all its security goals, among them indifferentiability from a random oracle. Its documentation gives an $\ell$-bit output $\ell$ bits of preimage resistance and $\ell/2$ bits of collision resistance, for $\ell$ up to 256.

Write $`\mathrm{KH}_K`$ for `keyed_hash` under the key $K$, and $`\mathrm{XOF}_K`$ for its extended output. We use three properties.

- **CR** and **PRE**: under one fixed public key, $`\mathrm{KH}_K`$ resists collisions and preimages.
- **PRF**: under a secret key, $\mathrm{KH}$ and $\mathrm{XOF}$ are pseudorandom, for many users and against non-uniform attackers.

Each domain has its own public key $`K_{\mathrm{dom}}`$, which is `derive_key("pq shielded " || net || dom, "")`, and we write $`\mathrm{KH}_{\mathrm{dom}}`$ for its hash.

CR says nothing about collisions between different keys. If a leaf and an inner node of a trie had different keys, CR would not stop one digest from opening as both. So we follow a rule: *two kinds of value that may meet at one position share a key and differ in length, and elsewhere the position fixes the function.*

Length also separates the proof systems from the secrets. Proofs, the signature's included, hash whole 64-bit words, and calls under a key from the witness never do. The counter, length and flags of a call are constants of the circuit, except for the signature's grinding nonce, and the counter only numbers chunks and output blocks.

Two traces of the keyed-data mode remain. The signature's states are output blocks at different offsets, and in two places a secret in the message block serves as a PRF key (Section 5, items 1, 3 and 4).

## 2. The coset commitment

The usual commitment hashes the message with a random salt. No amount of salt makes that hiding for every function: the function might simply return its first 32 bytes, which are the message.

So we first shift the message by a public linear map of the salt, which we now call the *mask*. If that map is onto, the same function now returns the message under a one-time pad. Another function could undo the shift, but it would have to be tailored to the map, and we draw the map at random after the function is fixed. The inputs that commit to one message form a coset of a random subspace. A large random coset is a good sample of all inputs, so its hashes are distributed almost as those of all inputs are, whichever message it belongs to.

Let the message $m$ have 4 words of $\mathrm{GF}(2^{64})$ and the mask $s$ have 12, so 32 and 96 bytes. Fifteen constant words $`a=(a_0,\ldots,a_{14})`$ define the map $T$:

```math
(Ts)_q=\sum_{k=0}^{11}a_{q+k}\,s_k\quad(0\le q<4),\qquad \mathrm{Com}_K(m;s)=\mathrm{KH}_K\big((m\oplus Ts)\,\Vert\,s\big).
```

The constants are $a=H_2(\mathrm{tag},\mathrm{net})$, where $H_2$ is cSHAKE256, computed outside the circuit. A commitment takes two calls, since $T$ is linear and needs none. The hash's input determines $m$ and $s$, so CR binds both.

$\mathrm{Com}$ is a variant of [Halevi and Micali](https://doi.org/10.1007/3-540-68697-5_16)'s commitment (Definition 18 of [Unruh](https://eprint.iacr.org/2015/361)), with one public map in place of a fresh one for each commitment. Section 8 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) traces it and its analysis to earlier work. Hiding is Lemma 9 of [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md), summed over all messages so that the message may depend on $a$. It uses the divergence $\chi^2(P,D)=\sum_y(P(y)-D(y))^2/D(y)$.

**Lemma C (hiding).** Fix any function $f$ from 1,024 bits to 256, and draw $a$ uniformly. Let $D$ be the distribution of $f$ on a uniform input, and $P_m$ that of $f(m\oplus Ts,s)$ for a uniform mask $s$. Then

```math
\mathbb{E}_a\sum_m\chi^2(P_m,D)\le 2^{-256},
```

and the sum is at most $2^{-216}$ for all but a fraction $2^{-40}$ of the $a$.

*Proof.* For $s\ne0$ the linear map $a\mapsto Ts$ is onto: if $s_k$ is the last nonzero word, then $`(Ts)_q`$ is $`a_{q+k}s_k`$ plus terms in earlier words of $a$. So for uniform $m$ and $a$, the $2^{768}$ values $m\oplus Ts$ are uniform and pairwise independent. Hence $P_m(y)$, the fraction of masks that give $y$, has mean $D(y)$ and variance at most $2^{-768}D(y)$. Summing over $y$, the mean of $\chi^2$ is at most $2^{256-768}$. Sum over the $2^{256}$ messages, and apply Markov's inequality. ∎

Now let an unbounded attacker see $a$ and choose messages adaptively. Each commitment has a fresh uniform mask, and no message is used more than $r$ times. The Kullback–Leibler divergence from independent draws of $D$ is at most $r\sum_m\chi^2$. By Pinsker's and Jensen's inequalities the statistical distance, averaged over $a$, is at most $`\sqrt{r\,2^{-257}}`$.

Section 3 has five kinds of commitment. In four of them a message repeats only through a collision, so $r=1$ and the distance is $2^{-128.5}$ for each kind, however many commitments there are. In the fifth, the link, $r$ can be as large as the number $n$ of cells, which gives $2^{-108.5}$ at $n=2^{40}$. For one fixed $a$ these bounds grow by a factor of $2^{20}$, to $2^{-88.5}$ for links, and all five hold except for a fraction $2^{-37.7}$ of the $a$.

The sum over messages is why the mask is so long. With a 64-byte mask, the argument covers only messages that are uniform and independent of $a$, as the rows committed inside a proof are. A longer mask is cheap: 160 bytes would take the bound for links from $2^{-108.5}$ to $2^{-364.5}$, for 14 more calls per cell.

**Hiding does not make a value unguessable.** A constant function satisfies Lemma C. Since some of our commitments later serve as secret keys, we also need a bound on $\mu$, the largest probability of one value under any of the five distributions $D$. The value $\mu\approx2^{-256}$ follows from 256-bit preimage resistance at every target, since a random input hits the likeliest value with probability $\mu$. CR at its generic strength gives only about $2^{-128}$, because two draws collide with probability at least $\mu^2$.

**Secrets stay 32 bytes long.** A secret $x$ is expanded outside the circuit into a 32-byte key and a 96-byte mask, $X(x)=(x',s_x)$. Here $X$, the specification's Ex, is $H_2$ under a tag that names the kind of secret, the network, the hash mode and the mask length. Devices, wallets and verifiers of disclosures read $x$ and apply $X$ themselves, and the circuit takes both parts as witnesses.

## 3. Every use of the hash

**Notes.** A policy $pol$ names an account's signing keys and threshold. The owner $ow$ commits to the policy and a nullifier key $nk$, and an address key $pk$ commits to the owner under a blind $bl$. A note commitment $cm$ holds $pk$, a value $v$, the nullifier $\rho$ spent beside it, and randomness $rcm$. Consensus adds public data to make the leaf $\lambda$ of the note tree. A link $lk$ passes hidden state from one cell of a transaction to the next.

```math
\begin{aligned}
ow&=\mathrm{Com}_{\mathrm{ow}}\big(\mathrm{KH}_{\mathrm{ow}}(nk'\Vert pol);\,s_{nk}\big),\\
pk&=\mathrm{Com}_{\mathrm{pk}}\big(\mathrm{KH}_{\mathrm{pk}}(ow\Vert bl');\,s_{bl}\big),\\
cm&=\mathrm{Com}_{\mathrm{cm}}\big(\mathrm{KH}_{\mathrm{cm}}([0,v]\Vert\rho\Vert rcm'\Vert pk);\,s_{rcm}\big),\\
\lambda&=\mathrm{KH}_{\mathrm{leaf}}(cm\Vert\mathrm{meta}),\\
lk&=\mathrm{Com}_{\mathrm{lk}}\big(\mathrm{KH}_{\mathrm{lk}}(\mathrm{state});\,s_{\mathrm{salt}}\big).
\end{aligned}
```

**Nullifiers.** A nullifier should hide its leaf if any one of $nk$, $rcm$ and $bl$ is secret. It must also bind the leaf against someone who chooses all three, which a PRF alone does not promise. So it is a commitment to $\lambda$ with a pseudorandom mask. The suffixes here are single bytes:

```math
k=\mathrm{KH}_{nk'}(\lambda\Vert0)\oplus\mathrm{KH}_{rcm'}(\lambda\Vert1)\oplus\mathrm{KH}_{bl'}(\lambda\Vert2),\qquad nf=\mathrm{Com}_{\mathrm{nf}}\big(\lambda;\,\mathrm{XOF}_k(\lambda\Vert3)\big).
```

**Other ledger values** are single hashes. Kinds that share a key differ in length.

| Key | What it hashes | Bytes |
|-|-|-|
| pl | A signing key $ak$ with its upgrade word (reserved for a later signature scheme); a filler leaf of the key tree | 64; 32 |
| pn0 to pn3 | A node of the key tree | 64 |
| pol, msg | The policy; the signed message | 48 each |
| leaf | A leaf $\lambda$; the empty leaf | 64; 0 |
| nt | A node of the note tree, which has 15 / 24 levels within a block and 12 + 21 above | 64 |
| td | The simulation trapdoor (Section 5, item 2) | 64 |
| st | A node of the statement tree; a trie update; a cell cleared against the tries; a cell's statement | 64; 104; 168; 320 |
| agg | The statement of a merge proof | 1,352 to 1,472, fixed by the circuit id |
| qt | A trie leaf of three nullifiers; a trie node | 96; 64 |
| kd | A list of $n$ nullifiers | $32n$ |

The tries hold the spent nullifiers that validators have pruned, and each of their eight-way levels is a binary tree of seven nodes. They start at digit $c$ of a nullifier and skip no digit, where $c$ is a constant of every circuit.

**Proofs.** Wallet proofs are merged in a *tower*, a fixed stack of proofs in which each level verifies lower ones. A *fold* batches the claims about circuit matrices that those verifiers defer. A proof's *shape* is its parameter set: the size of circuit that it holds, its code rates and its numbers of queries.

- The tree key $K_m$ and the transcript key $K_t$ are 64 bytes of `derive_key` on the circuits' generation, the proof's shape and its level. The fold key $K_f$ comes from the generation and circuit id, under another tag.
- Each use XORs into its key a derived constant for its *class*: leaf, node at height $i$, root, or step $i$.
- A proof commits to a few tables. A table that is opened at $t$ points has $t$ trees of one depth $d\le24$. A Merkle leaf hashes a row and a word that names its table and index, at most 1,024 bytes in all. A hiding leaf hashes $s\Vert(\mathrm{row}\oplus Ts)\Vert\mathrm{word}$, with a 64-byte mask and a map $T$ that is drawn for each proof.
- Nodes are binary, at heights 1 to $d-1$. The *root* of a table hashes the $t$ top pairs at once.
- A transcript starts from the *circuit digest* $reg$, which fixes all the circuits. Each of its at most 1,023 steps hashes the last state with at most 124 words. The first step absorbs the statement, circuit id and level. A root is the first four words that its step absorbs, and the first root's step also holds $T$. No challenge is drawn before that step. A grinding nonce goes in the message. The challenges of a round are disjoint words from the first 32 output blocks of the latest step.
- A fold also starts from $reg$. For each child $i$ it lists eight words: the last state $`\mathrm{st}_i`$ of the child's transcript, the word $`\mathrm{id}_i+2^8l_i`$ and the first hint. The second hints follow, and the list is cut into steps of 124 words. Each round of its sumcheck is one more step.

**The signature.** The signing device [proves knowledge of a preimage](../signing/preimage-proof-signature.md). Its public key is $`ak=\mathrm{KH}_{ask}(M_0)`$, for a fixed 60-byte block $M_0$. The parameter sets with 23 and 24 queries share that block, and the algorithm's identifier enters the secret key. Trees and transcripts have keys for each set, height and step, the calls that expand challenges have their own, and a leaf holds its index. The grinding nonce is the number of an output block. It is checked to be below $2^{32}$, and all later challenges depend on it. B.12 of [the sealed-cell design](sealed-cell-design.md) tabulates this layout.

The domain, proof, fold and signature keys of all generations are the *listed keys*. There are fewer than $2^{26}$, and [a test](../../code/shared/cell-prototype/cell/tests/keys.rs) finds them all distinct.

**Seeded randomness** is XOF output at public offsets, under a cascade of secret keys, and rests on PRF and CR. A prover's first key is $H_2$ of fresh bytes, bytes from the operating system, the circuit digest and the identity of its build. The cascade then absorbs the proof's shape, the statement and the witness as the circuit takes it, with expanded pairs in place of 32-byte secrets. The number of the attempt is an input too (A.3 of [the design](cell-design.md)). A signer follows the design's rule SR5. Its secret is a pair $(ask,cn)$, and its *mask key* $kc$ is $`\mathrm{KH}_{cn}`$ of 96 bytes: $ak$, the digest $bh$ of its build and a constant that names the parameter set. The masks of one signature are the first 32 bytes of the output blocks of $`\mathrm{XOF}_{kc}(m\Vert rnd)`$, for the message $m$ and 256 bits $rnd$ drawn by the device.

The mode is fixed from genesis on, as are $a$ with its field and word order, $\mathrm{Com}$, $X$, the derivation of the nullifier's mask, and $M_0$. The option of ML-DSA signatures has no key digest defined in this mode.

## 4. The theorems in this mode

A result here keeps the name of its counterpart in the keyed-data mode. Throughout, $p=2^{-256}$.

### Integrity, given witnesses

Here one value *fixes* another unless a collision is in hand. The secrets $nk$, $bl$ and $rcm$ stand for their pairs of key and mask, which are all that the circuit sees.

**Lemma N (names).** A nullifier fixes $\lambda$, $cm$, $(v,\rho,rcm,pk)$, $(ow,bl)$, $(nk,pol)$ and so on down to the root of the key tree. Conversely, $\lambda$ fixes the nullifier.

*Proof.* Going down the formulas of Section 3, two different openings at any step are a collision of one $`\mathrm{KH}_{\mathrm{dom}}`$. In particular $\lambda$ fixes $nk'$, $rcm'$ and $bl'$, and hence $k$, the mask and $nf$. No collision property of a call under a secret key is used. ∎

The specification's Lemma T (approvals cover every action) and Theorems 1, 2 and 4 (supply integrity, spend authority and no repeated nullifier) compare hashes along fixed positions, where CR applies. Length tells apart fillers, empty leaves, kinds of statement and kinds of trie node. PRE excludes a zero nullifier and the trapdoor. In Theorem 3 (delivery), the step in which $rcm$ binds the note key also needs collision resistance of $X$, so that $cm$ fixes $rcm$ itself. Lemmas U and Y (labels and retries) use the hash only through these results and CR of the note tree, apart from the last clause of Y(b), which we come to at the end of this section.

Two more lemmas prepare the descent through the tower. Write $`H_{\mathrm{sn}}`$, $H_U$, $`H_{\mathrm{cl}}`$ and $`H_{\mathrm{stmt}}`$ for the four uses of the key st, in the order of the table in Section 3. The digest of a cleared cell starts with the word $c$, and that of an update with $n+2^{32}c$.

**Lemma K′ (statements).** A value fixes which of $`H_{\mathrm{sn}}`$, $H_U$, $`H_{\mathrm{cl}}`$ and $`H_{\mathrm{stmt}}`$ gave it, and on which fields. A merge proof's statement fixes its circuit id, level, $reg$, root and accumulator, and a digest under kd fixes its list.

*Proof.* The four uses share one key and have different lengths, so two evaluations that differ in kind or in a field are a collision under that key. A merge's statement hashes $80+24(\nu+1)$ bytes, for an accumulator in $\nu$ variables. Two evaluations with one output have the same length and bytes, and the fields lie at fixed offsets. The same holds under kd. ∎

Under pruning, two kinds of *fact* replace a lookup: that a nullifier is absent from the trie under a given root, and that inserting a list of nullifiers turns one root into another. A shard's root is *true* if it is the root of the nullifiers pruned by then. A *false fact* is an update from a true root to a wrong one, or a nullifier that was already pruned at the anchor and yet passes rule N2 under a true root. To *open* a leaf of a stamp's tree is to give the paths behind its facts, starting at the validator's digit $c$, and for an update on the chain's own nullifiers.

**Lemma J (the first false fact).** If a nullifier is recorded twice, then there is a false fact. The first one either gives a collision under qt from public data, or names one active leaf whose opening gives such a collision.

*Proof.* With no false fact all roots are true. A repeated nullifier then fails N2 if it was pruned at the anchor, and is still in the window otherwise, as in the specification's Theorem 4. So before the first false fact no nullifier repeats, none is zero by rule C4, and the true tries are defined.

Take a path that starts at digit $c$ and climbs to a true root. Walk down the path and the true trie together. At each step both hash an input under qt to the same value, so the inputs are equal or collide. Equal inputs have equal lengths, so the path has a node where the trie has one and a leaf where it has one. Both spend three nodes on a digit, so they stay aligned, and the path ends in the true leaf for its nullifier. Hence an absence path for a pruned nullifier gives a collision. So does an update that leaves the true roots, since each of its insertions opens the running root by such a path and then computes the next root by the trie's own rule (Lemma 5 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md)).

If the first false fact is an update, it names its leaf under $H_U$. Otherwise a pruned nullifier passed N2 in one of three ways. Its trie's root equals that of the empty trie, which is a collision with the hash of 96 zero bytes; or a raw path was accepted; or a cleared leaf claimed its absence. In the last case the root was set by an update, so it is nonzero by N3, and the leaf's opening holds a path. ∎

No hash in a trie names its level. That is why an opening must start at $c$, and why the digests of cleared cells and updates bind it.

**One-wayness of the signing key** follows from PRF. Suppose that an inverter succeeds with probability $e$ on $ak$, and $e'$ on a uniform string. Then $e-e'\le\mathrm{PRF}$. On $ak$ it returns $ask$ itself with probability exactly $e'$: both equal the sum over $y$ of $2^{-256}$ times its success on $y$. A second PRF query tests for that event, so for one key $`e\le2\,\mathrm{PRF}+2^{-256}`$. A 128-bit PRF thus gives $127-\log_2U$ bits for $U$ keys, which is 97 bits for $2^{30}$ keys.

### From proofs to witnesses

[The transfer bounds](cell-transfer-bounds.md) carry integrity down the tower one level at a time. We keep their games, events and hypotheses.

| Term | Meaning |
|-|-|
| I1 to I6 | The specification's events: inflation, double spend, theft, loss, *burn* (an honest payment is blocked) and a nullifier shared by two credited notes |
| $G_l^+$ | The attacker shows the event with accepted proofs of level at most $l$, or with witnesses if $l=-1$, or shows a *break*: a collision, the trapdoor or FOLD |
| FOLD | A fold that turns a false claim into a true accumulator |
| The core | The part of the challenger that runs the signing devices, and does the honest miners' proof of work up to a cap |
| $(T,D,T_c)$ | The budget of an attacker of class X: work $T$, perhaps in superposition, in $D$ rounds, and classical work $T_c$ at any depth |
| FC, RBR | The circuits are correct, and each round of a proof has knowledge error at most $\varepsilon=2^{-132}$ |
| $`\mathrm{IH}_l`$ | The random-oracle heuristic at level $l$: an attack on $G_l^+$ has a counterpart of the same budget in $G_l^+[O]$, which loses at most $\delta_l$. Level $-1$ is the signature's |
| IM | The same step to a model in which the remaining hashes are oracles, used only to put numbers on the bottom game $`G_{-1}^+`$ |

Four things are read afresh.

- **KD.** The listed keys are distinct. The keys of a proof fix its shape, those of a fold fix its circuit, and every shape keeps to the layout and limits of Section 3.
- In $G_l^+[O]$, the oracle $O$ answers calls under the tree and transcript keys of level $l$, on inputs of whole words. An *answer* is the first 32 output blocks, and its first 32 bytes are its *digest*. Class X is adapted to such calls as in B.11 of [the sealed-cell design](sealed-cell-design.md). The core's calls under its own secret keys never go to the oracle of a listed key.
- The collisions CR1 and CR2 become one break, CR: a collision under one domain key.
- FC includes that the children of one merge have accumulators of one format, and that the matrices in a smaller format are those of a larger one with its extra variables set to zero.

The extractor reads a proof out of the table of queries to $O$, by following the digests that each input holds. In the keyed-data mode every such digest has its own tweak. Here an input can hold many digests of one class, and a node does not show its position. Two constants measure what that costs: $m$, the number of digests of one class that an input names, and $c_N$, which bounds what a round of parallel queries can gain by filling positions. Let $\kappa(T,D,T_c;e,m,c_N)$ be the bound of Lemma (two budgets, $m$ names) in B.11 of the sealed-cell design, which writes $c$ for $c_N$. Its leading term is $`6T\min(D,T)\,e`$, and for a classical attacker we read it as $(T+T_c)e+m(T+T_c)^2p/2$, by Lemma D there. Section 5, item 1 gives their values $m_l$ and $c_l$ for the proofs of level $l$. For the fold, $e_f=191/2^{192}$, $m_f=16$ and $c_f\approx2^{25.7}$.

**Theorem E (end to end).** Assume KD, FC and RBR. Take an event, in games that admit at most $n$ named leaves, a validator that relies on levels 0 to $L$, and an attacker with budget $(T,D,T_c)$, as in Theorem 0′ of the transfer bounds, with $`T_c^*`$ and $R$ as there. Then Theorem 0′ and parts (a) and (b) of Theorem E hold in the standard mode, with

```math
K=\sum_{l=0}^L\kappa(T,D+L,T_c^*;\,\varepsilon,m_l,c_l),\qquad\mathrm{FOLD}\le\kappa(T,D+L+1,T_c^*+2^{17};\,e_f,m_f,c_f),
```

with $`\mathrm{COL}\le\mathrm{col}(T,D+L+1,R;\,p,p)`$ as there, and with Theorem S below, under its hypotheses, in place of the signature's Theorem A. So each of I1, I2 and the first clause of I6 has probability at most $K+\mathrm{FOLD}+\mathrm{COL}$ plus the losses of the heuristic steps, and each of I3, I4 and I5 adds $\Pr[\mathrm{Forge}]$.

Appendix A has the proof. It follows the transfer bounds, through Lemmas D′ and X′ (one level's table), F′ (the fold) and A′ (the reduction). RBR is Theorem I in Appendix G of [the standard-parts design](standard-parts-design.md), which is written for this mode's masked columns. The transfer bounds count it in FC, and [compute](../../code/systems/cell-design/certificates.out) errors below $2^{-132}$ for the prototype's shapes. Challenges drawn from whole output blocks, and roots that take all the top pairs at once, are covered by Lemma D′.

The event I5 sets aside the cap on a block's raw paths. For transactions of up to four cells and $c\ge2$ this changes nothing. A path of depth $d$ has at most $96d+96$ bytes of digests, and [eight of them fit](../../code/systems/cell-standard-blake3-mode/figures.out) even at full depth, where one takes 7.8 kB if $c=5$.

### The signature

Forge is the event that a signature verifies under an honest key on a message that no device approved or attested under that key. Lemma V of the transfer bounds reduces it to forgery under independent keys, and does not depend on the mode. Two theorems are close to what remains. Theorem A of [the signature's page](../signing/preimage-proof-signature.md) treats masks derived as in rule SR5, but gives every position in a signature its own tweak. Theorem A-STD, in B.12 of the sealed-cell design, treats our layout of keys, but derives the masks with cSHAKE. The two proofs fit together, since each first makes the masks uniform and afterward uses nothing else about them.

The game is SIG on the signature's page. It has $U$ keys with at most $q$ runs each, $q_m$ for one key and message, and $N_r$ in all. A key meets at most $B$ pairs of parameter set and build digest, and builds come in $B'$ kinds. Freshness fails with probability $\mathrm{fr}$. This is 0 if a build digest names one program, and $N_rq_m2^{-257}$ if we rely on the device's 256 random bits. The model is M1, M2 and M4 of B.12: the signature's keys are a programmable oracle, a query forbids at most $\omega=32$ digests, and the key function stays concrete, with one-wayness OW. One more oracle $O_u$ answers BLAKE3 on 64 and 96 bytes under keys that are not listed, with the first 32 bytes of an output block, as in M1. No circuit makes such a call.

**Theorem S (unforgeability).** Take signers with 23 or 24 queries, in the layout and with the grinding of B.12, under rules SR1 to SR8, with conforming builds, KD and no faults. Put $N=UB'q$, $e_c=(1+\sqrt{UB})^2p$, $\mu_s=3025N^2p/2$, $h_n=1536Np$ and $T_b=T+T_c$, and take $\varepsilon=(1+2^{-40})2^{-132}$, $e_z$, $P$, $\sigma_0$, $S$ and $`\mathrm{ks}^*`$ from B.12, and $d_Q$ from B.10 there. There is a straight-line inverter $\mathcal B$ of time $11T$ and depth $7D+1$, with $`2T_c+2^{17}(N_r+3062)+2^{10}UB+2^{22}`$ classical units, such that

```math
\sqrt{\mathrm{Adv}_{\mathrm{SIG}}}\le2\sqrt{DT}\,(\sqrt{e_c}+\sqrt{e_z})+2\sqrt{TN_rP}+\sqrt{\mathrm{OW}(\mathcal B)+e^{\mu_s}\mathrm{ks}^*+(2\sqrt{DT}+\sqrt{T_c})^2h_n+2T_cp+\mathrm{bad}},
```

```math
\mathrm{bad}=\mathrm{fr}+T_c(e_c+e_z)+(UB)^2p+2^{26}(U+UB)p+(T_c+N_r)N_r\sigma_0+1488\,SN^3p^2+SNp+B'd_Q+34N_re^{-2^{19}}+e^{-256}.
```

Against classical attackers,

```math
\mathrm{Adv}_{\mathrm{SIG}}\le\mathrm{OW}(\mathcal B)+e^{\mu_s}(T_b\varepsilon+\omega T_b^2p/2)+T_bh_n+T(e_c+e_z+N_r\sigma_0)+\mathrm{bad}.
```

Appendix B has the proof. The inverter's time and classical units are estimates, as in the two theorems that it joins. They are costs in class X, where a query to a private recording oracle is one unit and memory can be read in superposition, so OW is assumed against that class. Theorem 5 and Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) price such an oracle in gates.

### Privacy

[The proof of Theorem 5](../zero-knowledge/cell-privacy-theorem.md), on privacy, replaces hidden values by independent ones in nine steps, and compares the two sides in a tenth. We keep its games and notation. Its model M0 has BLAKE3 concrete and $H_2$ a random oracle, so $a$ is independent of BLAKE3, as Lemma C requires. Its hypotheses are that the trapdoor exists (TD′), that one valid cell is public (EC), that the seed enters only two hashes and reaches a signer's public key and signatures only through its secret key, and honest signatures verify (S0), and that the game describes the wallet's branches (SYM) and flow of data (DF). Like that theorem, ours leaves out the keyed ids of seen entries (Section 7 there). The attacker makes $T$ queries, $T_1$ of them before the wallets stop, and the challenger makes $l$. There are at most $n$ cells and $U$ accounts.

| Term | What it pays for |
|-|-|
| $K(\nu)$ | A query that meets one of $\nu$ hidden keys, about $(T+T_1)\nu p$. $K'$ has $\mu$ in place of $p$ |
| col | A hash collision among the challenger's values. It now includes two calls of $X$ that agree in their first 32 bytes |
| $`e_{\mathrm{DK}}`$ | The KEM |
| $`e_{\mathrm{coin}}`$, $d_W$ | The prover's seeded randomness; witness indistinguishability |
| $e_C$ | The sum of the five distances from Lemma C |
| $e_P$ | $`2\,\mathrm{PRF}+\mathrm{lf}`$, where lf is the term of Section 5, item 4 |
| circ | A hidden $pk$ or $ow$ that also serves as the key of an oracle call |
| $g$ | Accidental repeats and false acceptances. It involves spr and spn, the largest probability of one value of $cm$ over $rcm$, and of a dummy's nullifier over $bl$ |
| enr | A second enrollment with a shared account's 16-byte index |

**Theorem 5 (privacy).** For classical attackers, parts (a), (b) and (d) of Theorem 5 hold in the standard mode, with

```math
\delta=K(5n)+\mathrm{col}+e_{\mathrm{coin}}+d_W+e_{\mathrm{DK}}+K'(2n)+\mathrm{circ}+e_P+e_C+K(n)+g+\mathrm{enr}.
```

Here $\mathrm{circ}=e_C+U(T_1+l)\mu$. In $g$, $\mu$ replaces $p$, $2^9\mu$ replaces $2^{-247}$, and spr is at most $2\mu+2^{-127}\sqrt\mu+2^{-245}$ on average over $a$. So the advantage is at most $2(\mathrm{col}+\delta)$, and if wallets drop invalid data it gains col and the probability of theft by an attacker that makes $T_1$ queries and also runs the hosts and provers. Theorem E bounds that, with their work in $T_c$.

The heart of the proof is step 7. The secrets $rcm$, $bl$, $nk$ and the link's salt are now keys of the oracle $H_2$, so $X$ of a hidden one is uniform.

1. Lemma C replaces each $lk$, $cm$, $pk$ and $ow$ under a hidden mask by a draw from its $D$. Each mask is used on one message, since an $rcm$ meets one note, a $bl$ one owner and an $nk$ one policy. Short of a collision, only a link's message meets several masks.
2. The hidden keys $rcm'$, $bl'$ and $nk'$ are now read only as PRF keys. One use of PRF, for all of them together, makes $k$ uniform for each $\lambda$ that has a hidden key.
3. A second use of PRF makes the masks of these nullifiers uniform, and Lemma C replaces each $nf$.

So given uniform masks, the four commitments $cm$, $pk$, $ow$ and $lk$ hide their messages with no assumption on BLAKE3. Appendix C goes through the other steps.

With true randomness, wallet proofs are witness indistinguishable by the argument of Theorem 4 in [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md). That argument uses two facts about the protocol: each committed column is uniform, and for every fixed vector of good challenges the view does not depend on the witness. Lemma (8-round hiding) in C.2 of the sealed-cell design proves both for our shortened protocol, on shapes with at most 159 pads and 64 openings. Both wallet shapes have 41 openings. With no region, the count in G.5 of [the standard-parts design](standard-parts-design.md) becomes $`63+2\,\mathrm{nb}+2\,\mathrm{Ln}+2k_0+39`$ pads, which is 136 at their $\mathrm{nb}=10$, $\mathrm{Ln}=1$ and $k_0=6$. The prover ends an attempt whose challenges are not good. The pinned last level sends only functions of that view. Both wallet shapes have $n_0=41\cdot2^{12}$ hiding leaves with 512-bit masks. That theorem's constant is then $\kappa_0=n_0p=2^{-238.6}$, and the term $2d_W=2\sqrt{2n\kappa_0}$ is $2^{-97.8}$ at $n=2^{40}$. Merge proofs do not hide.

With ideal hashes, theft and the five collision terms of part (b) [reach 1/2](../../code/systems/cell-standard-blake3-mode/figures.out) at $2^{121.8}$ queries made while wallets run.

### Later versions, and what is not covered

Theorems V1 and V2 in [the extraction results](../recursion/cell-leaf-extraction.md) limit who can prove a released payment again. V1, on later anchors, holds in this mode for classical and quantum attackers, with $`2\sqrt{n\,2^{-257}}`$ in place of its term $2e_P$ for links (Appendix C).

Three results are proved for the keyed-data mode only.

- **V2**, and with it the last clause of Lemma Y(b). It extracts beside simulated wallet proofs, whose honest nodes an attacker could here move to other positions.
- **Theorem 5 for quantum attackers.** The keyed-data mode's bound has $e_P$ under a square root, in the term circ. A natural route is to bound that term by the square root of the divergence in Section 2 instead, which given $\mu$ would remove $e_P$ from it.
- **The sharper quantum figures** in Section 4 of the transfer bounds. They rest on Theorem 2 of [the one-layer quantum bound](../quantum-proofs/one-layer-fold-quantum.md), in which a walk names one digest that a given query could match.

## 5. What goes beyond BLAKE3's claims

### Item 1: the hash as a random oracle

Fiat–Shamir, grinding and extraction [treat keyed BLAKE3 and its XOF as random oracles](hash-modes.md), independent under distinct public keys. That includes the long output streams from which a proof reads its queries and the seeds of its pin, and for the signature the calls that derive $kc$ and the masks. Since circuits also compute the proofs' hashes, we assume the random-oracle heuristic at each level of the tower, and once more for the signature.

Even in that model we have lost something. The keyed-data mode gives each tree position its own tweak, so a query can serve only one position. Here all nodes of one height share a key. The index word in the leaves limits the damage: a node of height $i$ has only $2^i$ leaves below it, and each of them fits at most one position.

**Names.** Fix the keys of one generation, shape and level, and rank their classes: leaves, nodes by height, roots, steps in order. An input *names* digests in lower classes. Both halves of a node name the height below. The $2t$ pieces of a root name height $d-1$, for each table with $t$ trees of depth $d$. A step names the step before it and, where the shape puts one, a root. A leaf names nothing, and neither does an input of a length that its class does not use.

If no two entries of a class share a digest, we can *read* a step's input by following names through the table of queries. The chain of steps must lead back to $reg$ and a listed circuit id of this shape and level, and the input must end a message. Otherwise the reading is undefined. The steps give the messages, and their answers the earlier challenges. For each root and each position, we descend along the bits of the index. The leaf so reached is *kept* if it has its table's length and its last word is this position. A hiding leaf is decoded with the map $T$, and a position with no kept leaf reads as zero. This is the reading in H.3 of [the standard-parts design](standard-parts-design.md).

A round of parallel quantum queries can hash a whole layer of a tree at once. Lemma (two budgets, $m$ names) prices this by *slots*. While the queries act on one class, a slot is a digest that a reading seeks there, with a set of *eligible* inputs. If class $j$ has at most $a_j$ slots, and no input is eligible for more than $s_j$, then $c=\sum_j(13a_js_j+12)$.

**Round lemma.** Let a shape have $a_i$ tree positions at height $i$, counting leaves as height 0, with $r$ tables and $n_s$ steps, and put

```math
N=\sum_i a_i\min(2^i,a_i)+r^2+n_s.
```

Then the slots of its $`n_{\mathrm{cl}}`$ classes give $`c_N=13N+12n_{\mathrm{cl}}`$. So $N$ takes the place of the number of tweaks in Lemma 2 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md).

*Proof.* Fix a step's input $z$ and all entries outside one class, with no collision among them. At height $i$, let the slots be the positions that the names from $z$ reach, whatever lies below them. They are fixed by higher classes, and number at most $a_i$. An input of height $i$ determines its descendants, which lie in lower classes. Call it eligible for position $b$ if, placed at $b$, it leads to a leaf that is kept. An entry that is not eligible gives zeros at every position below $b$, as a missing one does. So the reading depends on this class only through the eligible entries that have the slots' digests.

Each of the $2^i$ descents from an input ends in at most one leaf, whose last word fixes one position. So the input is eligible for at most $\min(2^i,a_i)$ slots. The reading seeks at most $r$ roots, for all of which an input may be eligible, and one digest in the class of each step. ∎

On the prototype's shapes, with $n_s=1023$, $\log_2N$ is [at most](../../code/systems/cell-standard-blake3-mode/figures.out) 21.2 for a wallet proof and 23.0 for a merge or update proof. This gives $c_0\approx2^{24.9}$ and $c_l\approx2^{26.7}$ for $l\ge1$.

*Price.* A node names two digests of one class, and long inputs name more. A root names $2t$, which is 82 in a wallet proof and 418 in the widest merge proof. A fold step names up to 16, and the signature's first two steps name 32 and 16. We can count such an input as one query, *at price 1*, with $m_0=82$, $m_l=418$, $m_f=16$ and $\omega=32$. Or we can price these inputs *by blocks*, charging a query for each 64 bytes. Then $m_l=2$, $m_f=1$ and, for classical attackers, $\omega=2$. The theorems hold under either price. But real inputs can share the work on a common prefix, so pricing by blocks asks more of the heuristic, which must then cover that.

We [compute](../../code/systems/cell-standard-blake3-mode/README.md) the $\log_2$ of the work at which the bounds of Theorem E reach 1, rounded down. The figures are for ideal oracles, with no loss from the heuristics and one-wayness at its generic strength. The counts and budgets are those of Section 4 of [the transfer bounds](cell-transfer-bounds.md), among them $2^{40}$ cells, $2^{30}$ keys and $2^{66}$ signing runs. At $L=12$ a validator relies on all twelve levels above the wallet proofs. At $L=0$ it checks every wallet proof and trie fact itself. The last two columns limit a quantum attacker's sequential depth.

| Bound | $L$ | Long inputs | Classical | Quantum | Depth $2^{40}$ | Depth $2^{62}$ |
|-|-:|-|-:|-:|-:|-:|
| Supply integrity | 12 | price 1 | 122.3 | 62.8 | 82.3 | 63.6 |
| | 12 | by blocks | 125.9 | 62.8 | 84.8 | 63.6 |
| | 0 | price 1 | 125.3 | 64.7 | 89.1 | 67.4 |
| | 0 | by blocks | 127.6 | 64.7 | 89.3 | 67.4 |
| Nullifier recorded twice | 12 | price 1 | 122.3 | 62.8 | 85.6 | 63.7 |
| | 12 | by blocks | 125.9 | 62.8 | 85.6 | 63.7 |
| Spend authority | 12 | price 1 | 122.3 | 62.8 | 85.5 | 63.6 |
| | 12 | by blocks | 125.8 | 62.8 | 85.6 | 63.6 |
| | 0 | price 1 | 125.0 | 64.4 | 88.9 | 66.9 |
| | 0 | by blocks | 127.2 | 64.4 | 88.9 | 66.9 |
| Burn | 12 | price 1 | 122.3 | 62.7 | 82.3 | 63.5 |
| | 12 | by blocks | 125.8 | 62.8 | 84.8 | 63.6 |
| The fold alone | 12 | price 1 | 126.4 | 82.9 | 92.0 | 83.8 |
| The signature alone | | price 1 | 125.9 | 65.4 | 90.9 | 68.9 |

In the keyed-data mode supply integrity at $L=12$ [has](../../code/systems/cell-transfer-bounds/bits.out) 126.3, 62.8, 84.9 and 63.6 bits. So the standard mode gives up 4 classical bits, or 0.4 by blocks, and 2.6 bits at depth $2^{40}$, or 0.1 by blocks. In the other two quantum columns it gives up nothing, since the round error sets the limit there. The classical figure at price 1 comes from the roots of wide proofs, through the term $12\cdot418\cdot T^2p/2$. Theorem C(b) of the standard-parts design counts these collisions more finely, and with it 122.3 becomes 122.8.

Even at $T=0$ the quantum bounds at $L=12$ are $2^{-46.5}$ for supply integrity and burn, which extract every cell, and $2^{-56.1}$ for the other events. At $2^{48}$ cells and depth $2^{40}$, the bound on burn gives 66.7 bits at price 1 and 74.1 by blocks, against the keyed-data mode's 75.0. The table's honest work leaves out scanning. If $2^{30}$ wallets scan every cell, the three quantum figures at $L=12$ fall to 62.3, 68.9 and 62.5 for all four events at price 1, and to 62.7, 76.2 and 63.3 by blocks. The signature's row is the signature's own bound, taken at a larger budget: $2^{64}$ runs for each of the $2^{30}$ keys. By blocks, its classical figure is 127.9 and the fold's is 128.4.

### Items 2 to 12

2. **The simulation trapdoor exists** (TD′). Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), the circuit also accepts a preimage of zero under $`\mathrm{KH}_{\mathrm{td}}`$, and the privacy proof assumes that there is one. Nobody generates a secret, since the target is a public constant. Whoever found a preimage could forge proofs.
3. **A statement's 16-byte salt is a PRF key in the message block.** Only the sketched part (c) of Theorem 5, for observers who see just the chain, uses this. We could avoid it for two more calls and no bytes, by committing to the statement's hash under a mask that $H_2$ derives from the salt, the cell's index and that hash. The salt would be no harder to guess, and Section 7 of [the privacy theorem](../zero-knowledge/cell-privacy-theorem.md) prices that search.
4. **Six more calls have a PRF key in the block**, on the path from the key tree's secret leaf 15 to $pol$. Their term lf arises only if $nk$ is revealed without the key tree's leaves, as with the compact viewing key. Neither this use nor that of item 3 follows from CR, PRE and PRF. Both lean on the designers' goal of indifferentiability, read under a public key as in item 12.
5. **A mask used on two messages is outside Lemma C.** A cheating payer can do that to its own notes. The hidden secrets of step 7 are never so used.
6. **The signature's key is one-way above 128 bits**, and the leaves of its tree hide.
7. **PRF holds for many users**, and against non-uniform and quantum attackers.
8. **The largest probabilities $\mu$ and spn are about $2^{-256}$.** At $2^{-128}$, the term $K'(2n)$ would lead the bound of Theorem 5, [leaving](../../code/systems/cell-standard-blake3-mode/figures.out) 86 classical bits in place of 211 and adding a constant of about $2^{-4}$. The term circ alone would leave 97 bits and add about $2^{-21}$. These figures use the counts in Section 7 of [the privacy theorem](../zero-knowledge/cell-privacy-theorem.md), and include its factor of two. They charge $\mu$ for every guess, though few values can be that likely if two draws from $D$ collide with probability about $2^{-256}$. By Cauchy–Schwarz, $Q$ guesses then hit one of $n$ hidden keys $pk$ with probability at most about $`n\sqrt{Q\,2^{-256}}`$, which leaves 176 bits against that search. The term spn lies outside Lemma C, since a nullifier's mask comes from BLAKE3, and we assume that it too is near $2^{-256}$. Two draws of $bl$ that give one nullifier are a collision, by Lemma N. So CR at its generic strength gives about $2^{-128}$ on average over the other secrets, which is enough as $g$ is linear in spn. The term $2q\,\mathrm{spn}$, doubled, is then $2^{-52}$ at $q=2^{74}$.
9. **$`H_2`$ is a random oracle**, both for $a$ and for $X$, which stretches 256 bits into a key and a mask.
10. **PRF holds above 128 bits.** Grant each key only BLAKE3's target, an advantage of $T/2^{128}$. The bound for nullifiers and seeded randomness pays this once for each key: for about $9n$ keys $rcm'$, $bl'$ and $nk'$ in the first use of PRF in step 7, $5n$ keys $k$ in the second, and $n$ in each of the eight layers of the prototype's cascade. Doubled, that is $44n\approx2^{45.5}$, which [leaves](../../code/systems/cell-standard-blake3-mode/figures.out) 82 classical bits and no quantum figure. The reductions also run the challenger, so its work counts in $T$. Its $l=2^{76}$ oracle calls alone add a constant of $2^{-6.5}$. If $2^{30}$ wallets scan every cell, at about $2^{14.5}$ units for each wallet and cell (Section 4 of [the transfer bounds](cell-transfer-bounds.md)), its work is $2^{84.5}$ and the bound exceeds 1. The dummies that scans try under a shown change key would bring up to $2q=2^{75}$ more keys $k$, and the $l$ calls alone would then put the bound above 1. So we keep them out of the second use. After the first use such a $k$ is uniform, and until its nullifier is sent, the nullifier is only compared with strings. A distinguisher of four calls, with $a$, $\lambda$ and a string built in, shows that each comparison hits with probability at most $2^{-126}+\mu'$, for $\mu'$ as in Appendix C. Doubled, the $2q$ comparisons add $2^{-50}$. The privacy theorem's 211 classical and 103 quantum bits come from a sketch with an ideal compression function.
11. **The signature's simulator programs the oracle.**
12. **CR and PRE hold under a public key.** We read the claims about BLAKE3's outputs as covering `keyed_hash`, and PRE as holding at a fixed target, the zero digest under td and nf. One-wayness on the images of random inputs does not give the latter, since a function changed to output zero at one known input stays one-way.

## 6. Where the extra calls go

| Hash calls | Keyed-data | Standard |
|-|-:|-:|
| Owner and address key | 2 | 6 |
| The spent and the new note commitment | 4 | 8 |
| Nullifier | 2 | 7 |
| Path in the note tree | 30 / 36 | 48 / 57 |
| Policy, leaf, key path and message | 8 | 8 |
| **One action** | 46 / 52 | 77 / 86 |
| Two links | 4 | 6 |
| Statement and trapdoor | 6 | 6 |
| **A cell without signatures** | 102 / 114 | 166 / 184 |
| Each of two signature checks | 266 | 330 |
| **A cell** | 634 / 646 | 826 / 844 |

Of the 64 / 70 calls added outside the signature checks, hiding takes 28, and the binary note tree takes the other 36 / 42. That tree's paths are shorter to store, at 1,536 / 1,824 bytes against 1,920 / 2,304, but validators hash one node per leaf, twice as many as before.

To open an action, a device or wallet computes 23 compressions and four cSHAKE hashes, against 10 compressions. Showing a nullifier absent from a trie of depth $d$ takes $3d+2$ calls, against $2d+1$.

## 7. Measurements

[Our prototype](../../code/shared/cell-prototype) runs both modes, and in the standard mode its hashes agree with a public implementation of BLAKE3. It prints the sizes and counts of [the standard mode](../../code/shared/cell-prototype/counts.out) and of [the keyed-data mode](../../code/shared/cell-prototype/counts-keyed.out). [A script](../../code/systems/cell-design/bench/README.md) times the two in turn on one core of a Xeon 8375C, and we give [its median times](../../code/systems/cell-design/bench/table.out).

| | Keyed-data | Standard | Ratio |
|-|-:|-:|-:|
| Wallet proof | 58.5 kB | 59.2 kB | 1.01 |
| Time to prove it | 77 ms | 78 ms | 1.0 |
| Calls to verify it | 1,023 | 1,393 | 1.36 |
| Calls in a merge of 64 wallet proofs | 65,700 | 89,400 | 1.36 |
| That merge's proof | 339 kB | 371 kB | 1.09 |
| Merging 512 cells, per cell | 7.1 ms | 8.8 ms | 1.24 |
| Merging a lone pair | 0.16 s | 0.29 s | 1.75 |
| Block proof | 53.0 kB | 59.6 kB | 1.12 |
| Time to prove it | 0.51 s | 0.69 s | 1.34 |
| Validating a block of 511 cells | 13.8 ms | 14.5 ms | 1.05 |
| [Trie calls per nullifier](../../code/sets/static-nullifier-exclusion/keyed-data/run.out) | 82–114 | 126–174 | 1.53 |
| Proving a trie update, per nullifier, at depth 9; 17; full | 0.30; 0.52; 2.5 ms | 0.41; 0.67; 3.1 ms | 1.37; 1.28; 1.26 |
| Signature | 16.7 kB | 15.9 kB | 0.95 |
| [Signer's hash calls per run](../../code/signing/one-call-device-signatures/device/cycles.out) | 8,400 | 11,700 | 1.38 |
| Signing on an emulated Cortex-M4, in millions of cycles | 63 | 70 | 1.12 |

The two modes use different proof shapes. The keyed-data wallet proof commits to 327,680 columns and the standard one to 167,936, which offsets the larger circuit. The times for a lone pair and for the block proof include searches for grinding nonces, and vary with their luck: over cells that check [the line signature](../signing/aes-line-signatures.md) in place of ours, their ratios are 1.4 and 1.0.

Appendix G of [the design](cell-design.md) describes the prototype's tests and their limits.

## Appendix A. The tower

We prove Theorem E. The tool is Lemma D in B.11 of [the sealed-cell design](sealed-cell-design.md), with its quantum form, Lemma (two budgets, $m$ names). There the oracle's inputs fall into ranked classes, and an entry $\xi$ of the table names at most $m$ digests per class (per block of a long input, if we price by blocks). Each name lies in a lower class, and is determined by $\xi$ and by the entries that $\xi$ reaches above that class. Each input has a set of bad answers of density at most $e$, fixed by the entries that it reaches. The table is *bad* if it has a collision within a class or an entry with a bad answer, and this has probability at most $\kappa(T,D,T_c;e,m,c_N)$. The proofs use only the ranking, so a class may be any set of inputs, such as those under several keys.

### One level

**Lemma D′ (the table).** Assume KD and RBR. For an input that ends a message and has a defined reading, let the bad answers be those whose challenge is bad for that reading, and for other inputs let there be none. Then the table of queries to the oracle of level $l$ is bad with probability at most $\kappa(T,D,T_c;\varepsilon,m_l,c_l)$, where $m_l$ and $c_l$ are maxima over the shapes allowed at that level.

*Proof.* Take the classes and names of Section 5, item 1. By KD the classes are disjoint, and the key fixes the shape and so the place of every name. An input therefore determines its names, which lie in lower classes. It has at most $2t$ in a class if it is a root, which is two per block, and otherwise at most two.

A reading is a function of the entries reached. It shows $reg$ and the circuit id in the clear, and so fixes the matrices and the set of bad challenges that RBR gives for this prefix. RBR allows any tables, so the zeros at missing positions do no harm. The map $T$ is in the step that holds the first root and no challenge comes earlier, so every reading that has a challenge can decode the hiding leaves. The challenges of a round, with its grinding bits, are disjoint words of one answer. So they are uniform, and the bad answers have density at most $\varepsilon$. A nonce is part of the input, and each try is a query.

The round lemma gives the slots. Names stay within one generation and shape, so these are groups in the sense of the lemma, and $c_l$ is the largest value of $c_N$ over them. ∎

**Lemma X′ (all stamps of one level).** Assume KD and RBR. If the table is not bad, then every stamp of level $l$ whose verifier's calls lie in the table, and accept with the true hints, yields a valid assignment for its circuit.

*Proof.* With no collision, walking back from any of the verifier's steps retraces its own chain. So the readings extend one another, and share one table for each root. The verifier hashes the whole input of each root, and for each opened position a leaf with the right length and last word, and the nodes between them. Digests are unique within a class, so the descent to that position is the verifier's path, and its leaf is kept. The verifier combines the words of a hiding leaf with weights $(T^\top w,w)$, for the weights $w$ of the interactive verifier, and in characteristic 2 this is the combination of the decoded row. Hence the interactive verifier accepts with the tables read, no challenge is bad, and RBR's extractor applies. ∎

### The fold

The fold verifier FV is given a circuit id, the fold's messages, and for each child its id, level, root, accumulator, hints and the messages of its transcript. It tests that each child's id is listed for its slot and that its level is in the table. It then recomputes the children's statements, transcripts and claims, with no Merkle openings, and runs the fold. With $k\le64$ children there are at most $3k\le192$ claims, so by Lemma F0 of [the tower theorem](../recursion/tower-theorem.md) each challenge has at most 191 bad values in the field of $2^{192}$ elements.

**Lemma F′ (the fold).** Assume KD and FC. Let one random oracle answer the fold keys, the transcript keys of all levels and the key agg, and fix the registries. Then an attacker with budget $(T,D,T_c)$ shows FOLD with probability at most $\kappa(T,D,T_c+2^{17};e_f,m_f,c_f)$, where $e_f=191/2^{192}$, $m_f$ is 16 at price 1 and 1 by blocks, and

```math
c_f=1024\,(13\cdot64^2+12)+63\cdot25\approx2^{25.7}.
```

*Proof.* Let the classes be, from the bottom: inputs under agg; step $n$ of all transcripts, for $n=1,\ldots,1023$; and step $n$ of all folds. A step after the first names the step before it, and the first step of a transcript above level 0 names its statement, under agg. Roots name nothing here.

A fold's key fixes its generation and id, and so the number and geometry of the children, and the number $n^*$ of steps in their transcripts. Child $i$ has its state at words $8i$ to $8i+3$ of the list, and its id and level at word $8i+4$. Since 4 divides 124, no state is split between two steps. But a step can end between a state and that word, as it does for children 15 and 46, counting from 0. So we let the step that holds word $8i+4$ name $`\mathrm{st}_i`$, in the class of step $n^*$. For those two children it finds $`\mathrm{st}_i`$ in the entry of the step before, which it reaches and which lies above the named class, as Lemma D allows. A step then names at most 16 states, and [at most one for each block](../../code/systems/cell-standard-blake3-mode/figures.out) of its input.

Call the reading of a fold's step *complete* if it holds all the calls that FV has made so far, under the keys and on the words that FV would use. The key of a child's transcript is known from the word $`\mathrm{id}_i+2^8l_i`$. Everything is absorbed before the first challenge, so a complete reading fixes every claim. The hints are in the fold's steps. The weights of a child's two claims are functions of its id, of messages in its steps and of challenges in their answers, since by FC the quotients that the circuit takes as hints are unique. A child's accumulator is in the input under agg, in the format of its id, and padding turns it into a claim in the parent's format. If the reading is complete and some claim is false, let the bad answers be those of Lemma F0, and otherwise let there be none.

A reading seeks at most 64 digests in a class of transcript steps or under agg, one for each child, and we let every input be eligible for all of them. It seeks one digest in each of at most $6+57$ classes of fold steps. This gives $c_f$. The calls of FV have price below $2^{17}$, and we count them as classical queries. If the table is not bad, each reading is FV's own run and no challenge is bad, so Lemma F0 excludes a win. ∎

### The reduction

**Lemma A′ (one level).** Assume KD, FC and RBR, and let the core be classical, see no evidence and make no call to $O$. In games that admit at most $n$ named leaves, an explicit reduction turns an attacker in $G_l^+[O]$ with budget $(T,D,T_c)$ into one in $`G_{l-1}^+`$ with budget $(T,D+1,T_c+nt_X)$, where $t_X$ is the time to verify and extract one proof. It loses at most $\kappa(T,D,T_c+nt_X;\varepsilon,m_l,c_l)$.

*Proof.* The reduction routes the keys of $O$ to a table, or for a quantum attacker to a new recording oracle, and relays the core. It runs the verifier on the stamps of level $l$ by classical calls and then reads the table, as in Lemma (one layer, quantum) of B.11. It passes on the chain, breaks, lower stamps and opened evidence. None of these reads $O$: they use other listed keys, by KD, or calls of 33 or 60 bytes, or `derive_key`, or are checked with the concrete hash by definition.

Take a stamp of level $l$ with a path to a leaf digest $ld$. Unless the table is bad, Lemma X′ and FC give its witness. Below, "equal" means equal or a break CR, which we output.

Let $l\ge1$. By Lemma K′ the witness and the stamp have equal $reg$, root and accumulator. Walk down the path and the witness's tree together, with equal inputs to $`H_{\mathrm{sn}}`$ at each step. A node that only passes on its left value, as the prototype allows for idle slots, moves us down the witness alone. The path cannot end at a hashed node, since $ld$ is an output of $`H_{\mathrm{stmt}}`$, $`H_{\mathrm{cl}}`$ or $H_U$. So we reach a slot value $y_i$, and the rest of the path leads from $y_i$ to $ld$.

- *A child's root.* Evaluate the child's claims in the parent's format. If one is false, the witness holds a break FOLD, since the stamp's accumulator is true. Otherwise they are true in the child's format too, by FC. The circuit derived the child's keys from the generation, the child's geometry and its level $`l_i<l`$, and started its transcript at $reg$. So the child is an accepted stamp under the concrete hash, and with the rest of the path it is evidence one level down.
- *A cleared cell.* By Lemma K′ the path ends here, and $ld$ is the validator's $`H_{\mathrm{cl}}`$ value on equal fields. So the circuit's starting digit is the validator's $c$, the child's root is the cell's digest $d$, and the nullifiers and trie roots are the validator's. A root for which absence is claimed is nonzero, by rule N3 or because it is the constant root of the empty trie. So the witness holds the paths that open $ld$. As in the first case we get FOLD, or the child is evidence for $d$.
- *An update.* Likewise the fields $n+2^{32}c$, the two roots and the digest under kd are equal. Both $n$ and $c$ are below $2^{32}$, so each is equal. By Lemma K′ the keys inserted are the chain's own, and the witness opens $ld$. An update proof has no child.

Let $l=0$. The witness is the trapdoor, which we output, or the root is $`H_{\mathrm{stmt}}(x')`$ for a statement $x'$ that it satisfies. Then the path is empty, $ld=d$ and $x'$ is the cell's statement, by Lemma K′. ∎

### The bottom game

Let *model M* in this mode have independent random oracles for keyed BLAKE3 under each listed key, on inputs of whole words, and for the hashes outside the circuit. The step IM° to it leaves the signature's keys concrete. The step for spend authority, which merges $`\mathrm{IH}_{-1}`$ and IM, makes them an oracle and adds $O_u$. All other calls stay concrete, including `derive_key`, the key function and the nullifier's 33-byte calls. Let COL be the event that the game shows CR, a collision CR3 in the hashes outside the circuit, the trapdoor, or an opened nullifier equal to zero.

**Lemma (fold and collision terms).** Assume KD and FC, and let the core be classical, see no evidence and call none of the oracles of Lemma F′. In either model, and for every value of the signature's oracle and of $O_u$, an attacker with budget $(T,D,T_c)$ in $`G_{-1}^+`$ shows FOLD with the probability of Lemma F′. It causes COL with probability at most $\mathrm{col}(T,D,R;p,p)$, the bound of Lemma 3C in [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), where $R$ bounds $T_c$ plus the calls of the core and of the final check, apart from those for mining if they reach no hash that COL compares (Section 4 of [the transfer bounds](cell-transfer-bounds.md)).

*Proof.* For FOLD, sample first all oracles but those of Lemma F′. The keys come from `derive_key`, and the constants in the circuits, such as the roots of empty trees, come from other keys. So the matrices and $reg$ are now fixed. The core calls none of the remaining oracles.

For COL, keep the domain keys and the hashes outside the circuit, and sample the rest first. Each input has one answer. Relate two inputs if their answers share the first 32 bytes, and let the targets be the answers that start with 32 zero bytes. CR and CR3 give a related pair, and the trapdoor or a zero nullifier gives a target. By Lemma N no step compares the outputs of calls under witnessed keys. The core or the final check evaluates both sides of every comparison, so Lemma 3C applies. ∎

*Proof of Theorem E.* Lemma R′ of the transfer bounds, which passes from a real run to $G_L^+$, reads no hash, apart from its use of Lemma J. For $l=L$ down to 0, apply $`\mathrm{IH}_l`$ and Lemma A′. The devices call only domain keys other than agg, the signature's keys and keys that are secret, so the cores meet its condition. This is Theorem 0′, with the stated $K$.

Proposition B there turns a win in $`G_{-1}`$ into COL or Forge. Its proof uses Lemma J and the specification's Theorems 1 to 4, which are stated for this mode. A device or wallet opens a note from 32-byte secrets and a witness holds pairs, and Lemma N compares the pairs that both hash. Part (a) follows with the last lemma. For part (b), Lemma V closes only calls to $H_2$ and to the derivation of transparent keys, and leaves the pairs $(ask,cn)$ uniform and independent. Theorem S bounds what is left. Its inverter also runs the core and routes queries under corrupted seeds. We allow $2T$ more time and $2^{84}$ more classical units for that, the margins that Theorem E(b) there allows. So OW is taken at time $13T$ and depth $7(D+L+1)+1$. ∎

## Appendix B. The signature

We prove Theorem S. The *base theorem* is Theorem A of [the signature's page](../signing/preimage-proof-signature.md). Rules SR1 to SR4 and SR6 are its A1 to A4 and A6, with keys in place of tweaks, and a build conforms if it meets the five conditions in Section 1 there, with $2^{32}$ nonces. As there, the reduction draws each run's randomness in advance, under a *name*: a key, a kind of build and an index up to $q$. Without faults the two runs of rule SR8 agree, so the game omits the second.

The proof uses the closed-points lemma K3 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). The challenger closes some inputs, answers its own calls there from a private table, and may later release them. It halts at the start if two public keys are equal, which wins for $\mathcal B$, and it halts when freshness fails, which costs fr.

*Pass c1: mask keys.* Halt if some $cn$ is a listed key. Close all inputs of 96 bytes under the key $cn_u$ that start with $ak_u$, and let a corruption release them. In this pass and the next, the rest of the oracles and the signers' calls to them count as part of the attacker, which gets every $ask$ and the outputs of the pass. No $cn$ occurs in a message or an open call. A query names one $ak$, so it meets a closed input with probability at most $p$. The sets have different constants, so different pairs of set and build digest give different inputs. So each new pair of a key takes a value $kc$ that was drawn at the start.

*Pass c2: masks.* Halt if two of the $UB$ mask keys are equal, or if one is a listed key. Close all inputs of 64 bytes under them, with their output blocks, and let a corruption release those of all the key's mask keys, used or not. These differ in length from the inputs of pass c1. A mask key is used only as a key, so a query meets a closed input with probability at most $UBp$. By freshness, a run's cells are unread until it is requested or its key is corrupted. So each new run takes the uniform masks of its name.

The two passes give $e_c$. Their halts cost $(UB)^2p$ and $2^{26}(U+UB)p$, and a classical query on a closed input costs $T_ce_c$. They are passes c1 and c2 of the base theorem, and take the place of passes 1 and c in Theorem A-STD.

*The remaining stages* are those of Theorem A-STD: pass z, which closes the signers' trees and transcripts, the removal of the witness, and extraction from the forgery. We list what they use of the signer.

- The masks of a run are uniform, and unread before it. Passes c1 and c2 give this.
- A name's answers, indexed by position and try, fix its challenges, its opened columns and the points of its tree. In Theorem A-STD a name holds the parameter set, which fixes the tests for skipping a nonce. Here it holds the kind, which fixes the set and the tests. The order of nonces may differ between builds of one kind, but a step closes its input under all nonces at once, and answers go by try. So neither Lemma (masses of pass z) nor the list of honest digests reads the order.
- The count $N_1$ of names that a query can meet. A set with $N'$ names contributes $N'^2$ or $N'^3$ to the terms for selections and misplaced points, and these sum to at most $N^2$ and $N^3$. So $N^2$ replaces $B'N_1^2$, $N^3$ replaces $B'N_1^3$, and $N$ replaces $N_1$ elsewhere.
- Corruption. The inverter draws every $cn$ itself. It opens $ask$, samples each run's masks among those that fit its output, and fills in the mask keys and, by the inverse of the build's bijection, the mask cells. Its router stores these as corrections, as in the base theorem, which adds $2^{10}UB$ classical units. The inputs to $O_u$ are shorter than those that set the time factor of 11.

The other terms are unchanged, and those for seeds are left to Lemma V. For a classical attacker, the hybrids are identical until a bad event, and we sum the probabilities that each query causes one. ∎

The theorem gives existential unforgeability, for the verifier that the circuit runs. Like Theorem A-STD, it treats each input as a whole, and the remarks there on one-wayness and on inner chaining values apply. With one-wayness at its generic strength and $2^{94}$ runs, the bound at $T=0$ is $2^{-99.0}$ for one verification, which is the term fr.

## Appendix C. Privacy

We prove Theorem 5 by following [its proof in the keyed-data mode](../zero-knowledge/cell-privacy-theorem.md), and give what changes.

*Names.* The secrets $nk$, $bl$, $rcm$ and $salt$ become oracle keys, read only by $X$, and the pairs that $X$ returns take their place as circuit keys. Showing a secret or its pair shows both. We read DF accordingly: witnesses, and the cascade that hashes them, hold the pairs. Table 1 gains $ow$, named by $nk$. A nullifier is named by $\lambda$ and the first hidden one of $rcm$, $bl$ and $nk$. Step 2 halts if a leaf gets two openings, so these names repeat exactly when the old ones do. Lemmas ML, Hr, U1, He, L+ and VK read the hashes only through col and the names.

*Step 1* also closes $X$ at each hidden secret of an account, address, output, dummy or link that the challenger makes, where an address that Dec accepts counts as made. Such a close is keyed in the sense of Lemma BT, since the secret is the output of a closed call and nothing else reads it. Each kind has its own tag, and an input meets at most $5n$ closed points, the worst tag being that of $bl$: addresses, own outputs and dummies. A payment's $rcm$, and the $bl$ of a disclosed own output, wait for step 6. The secrets that a trial derives for an object that is not listed are candidates, like the candidate keys of trials. The calls of $X$ on them stay open, and spr and spn, which are taken over the 32-byte secret, pay for them.

*Step 2* halts on col, so from here on no message of $cm$, $pk$ or $ow$ meets two hidden masks, and no two names share a $\lambda$. This halt is charged here, before the attacker holds the trapdoor. The later steps bound the event "$E$, and no such halt", for either output $E$, and its probability can only grow when a test is dropped. Upper bounds for both outputs give the bound on the advantage. The test on messages reads keys and no masks, so we keep it while Lemma C is applied to $cm$, $pk$ and $ow$, and drop it afterward. The lists of step 2 cost spr and spn as before. To bound spr, let $S(a)$ be the sum in Lemma C. Under a uniform mask no value of $cm$ has probability above $\mu'=\mu+\sqrt{\mu S(a)}$. The rows of $X$ are independent, so for a given value, address key, $\rho$ and target, the number of secrets $rcm$ that hit it is binomial, with mean at most $2^{256}\mu'$. The tail bound in Lemma Gam, at $t=2^{11}$ and over $2^{819}$ cases, leaves a fraction of at most $2\mu'+2^{-245}$, for all but a fraction $2^{-1229}$ of oracles. The bound is linear in spr, and the mean of $\sqrt{S(a)}$ is at most $2^{-128}$.

*Steps 3 to 5* are unchanged, with $`e_{\mathrm{coin}}`$ the advantage against the cascade of Section 3 and $d_W$ from Section 4.

*Step 6* also closes $X$ at the secrets left over from step 1, at most $2n$ for a tag. Some of its closed rows are keyed by a hidden $pk$ or $ow$, and we must bound the probability that a query meets one in the ideal world. There no proof reads a witness. We keep the tests of step 2, and the others that serve only to halt are dropped and paid for as before. By Rule X, if $pk$ is hidden then so are its $bl$ and the $rcm$ of every payment to it, and if $ow$ is hidden then so are $nk$ and every $bl$ under it. So each of these masks is uniform and read by one commitment. Apply Lemma C to the commitments $cm$, then $pk$, then $ow$. For $e_C$ they become draws from their distributions $D$, independent of all else, including the keys $rcm'$, $bl'$ and $nk'$ that nullifiers read. A query then meets one of $2n$ such values with probability at most $2n\mu$, which gives $K'(2n)$, and the closes that create them cost $U(T_1+l)\mu$, as in the old term with $\mu$ for spk. No PRF is needed, since a classical attacker's two worlds are identical until such a query.

*Step 7* is in Section 4. After its item 1 we keep only the test that two names share a $\lambda$, which reads no key. Each name has its own $\lambda$, including the dummies that a scan tries under a shown change key, so only links put several masks on one message. For a given $\lambda$, the key $k$ is the XOR of a uniform value and values that do not depend on it, and it keys one call. If $nk$ is hidden, $pol$ is read only under the masks of $ow$ and of closed links. If $nk$ is shown without the key tree's leaves, the six hybrids for lf make $pol$ uniform, as before. The PRF advantages are against attackers who hold the trapdoor, and Lemma C holds against any.

*Steps 8 to 10.* Step 8 is unchanged. In step 9, a serial that is a commitment equals another serial or an earlier string with probability at most $\mu$. In step 10, such a serial follows the distribution of its kind. Equal patterns put matching serials first at the same place, which fixes the kind, so the two sides are still identical.

For part (b), Lemma U2 runs the attacker with all hosts and provers in the game of theft, and uses only that the sighash fixes the cell. Part (d) uses Lemma Hr and that inputs are credited notes. ∎

*Theorem V1.* Its proof starts with steps 1 and 2 for the secret from which a host derives salts and seeds. We also close $X$ at the hidden salts. An input meets at most $n$ of them, so the term $`K^*`$ stands, in its classical and quantum forms. For a range of one cell nothing else changes. For a longer range, the proof switches to the trapdoor, replaces the inner links and switches back. Each hidden salt masks one state in either game, so Lemma C takes the links to draws from $D$ and back, at $`\sqrt{n\,2^{-257}}`$ each way, against any attacker. Theorem E bounds the theft to which the proof reduces. ∎
