# One format for the flat design, at three digest lengths

The [flat design](flat-design.md) is a shielded ledger without recursion. A wallet proves its payment with one hash-based proof. Each round of that proof leaves a digest on chain, from which validators derive the round's challenge for themselves, and a *block proof*, one proof that covers all the payments in a block, vouches for the rest of it. No circuit computes a Fiat–Shamir hash, so safety can be proved in the random-oracle model. The price is size. With [set W](../quantum-proofs/quantum-ledger-reductions-set.md), the parameters that we sized for quantum attackers, a wallet uploads 366 kB.

There are several ways to save bytes. Do they fit together, and do the theorems survive? Here we put them into one format and carry the proofs across. Three ideas matter most.

**Send less, and climb less.** The wallet proof of set W sends a random combination of its committed polynomials in full. [The random-modulus test](../short-proofs/random-modulus-rows.md) sends only a remainder modulo a random polynomial, 14 kB in place of 60. A spend must also show that its note was not spent in any past epoch, by a path in each *epoch tree*, the sorted Merkle tree of that epoch's nullifiers. If validators keep all the nodes at height 19, the *tops*, instead of the root at height 28, every path is nine hashes shorter. With some smaller changes, this gives *set A*.

**Tolerate a few collisions.** Seven digests of 59 bytes make up half of a payment's on-chain bytes. They are so long because the security proof rewinds the attacker, which roughly squares its running time, and no collision may turn up in that time. But a collision need not be fatal. A prover who knows three messages with one digest can choose among them after seeing the challenge, and that at most triples the probability of a lucky challenge. So it is enough that nobody finds four. For a random function with 40 bytes of output, a collision costs about $2^{160}$ calls. Four inputs with one output cost about $2^{241}$, which is more than the $2^{236}$ of a collision on 59 bytes. *Set U* has 40-byte digests, and *set C* tolerates larger multi-collisions to reach 29–31 bytes.

**Choose the hash after the data.** An epoch's nullifiers are all known before its tree is built. So the tree can be hashed under a key drawn from those nullifiers, with each node's position as a tweak. A collision prepared in advance is now useless, since planting it changes the key. A false path needs a second preimage of a given node, and for a random function and a classical attacker, 32 bytes resist that as well as 64 resist collisions. One hash call then takes four children in place of two, and a path has 10 levels in place of 19. Set C uses these *keyed trees*, and set U may use them with three children.

Take a payment with two inputs, a payee, change and no memo, signed with SLH-DSA-128f. Let the chain be 20 years old, with 910 payments per block under the block proof of set W. The sizes of set W are measured ([upload](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/out/key-proof.out), [on-chain bytes](../../code/quantum-proofs/quantum-ledger-reductions/readings/varying_fill.out)). We compute the others: the [uploads](../../code/systems/flat-parameter-set/uploads.py), the [upload with W's test](../../code/systems/flat-parameter-set/multiplier_baseline.py) and the [on-chain bytes](../../code/short-proofs/shorter-proofs-priced/flat-bytes/kept_bytes.py). To the last count we add two bytes, because our note commitments have 61 bytes, where set W has 60.

| | Set W | W with layout savings | Set A | Set U, unkeyed | Set C |
|-|-|-|-|-|-|
| Digest length, bytes | 59 | 59 | 59 | 40 | 29–31 |
| Upload, kB | 366 | 335 | 288 | 288 | 268 |
| On-chain bytes | 870 | 848 | 839 | 706 | 623 |
| Bound on supply integrity, bits | 120 | 122 | 122 | 121 | 120 |
| What that bound assumes of the hash | collisions | collisions | collisions | multi-collisions | multi-collisions, keyed trees |
| The bound from collisions alone | 120 | 122 | 122 | 88 | 66 |

The bits are for classical attackers and ideal oracles (Section 4). The second column gives W the longer commitments, which are worth two bits, and the *layout savings*, those that need no new test. It shows that set A's own gain is in upload. Its price is the table of tops, which everyone keeps and rehashes, and more work for validators. With both sets on the oracles of F9, below, [we measure](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) 0.60 s for a wallet on set A against 0.58 on W, and 6.1 ms against 5.6 for a relay to check a proof. With the block proof on one row per level, a validator [takes](../../code/shared/keccak-block-proof/times-chain.out) 0.53 ms per payment against 0.41. If spam has filled every epoch tree, the wallet takes 0.62 s and the relay 17.5 ms, and a validator's work on the tops [grows](../../code/short-proofs/shorter-proofs-priced/payment-build/records/time.out) from 3 to 29 ms per block.

The design also requires a *memo*, an encryption that delivers the note to the payee. With ML-KEM-768 it adds 1,168 on-chain bytes to every set, far more than short digests save. Set A then takes 2,007 bytes, or 3,460 at 75 payments per block.

Short digests ask more of TurboSHAKE256, the hash inside the circuits. Its designers, [Bertoni et al.](https://eprint.iacr.org/2023/342), claim that no attack does better against it than against a random oracle, up to a term of at most $N^2/2^{513}$ for $N$ calls. They exclude weaknesses that come from the function's having a compact description, and games with more than one stage. We call this claim, applied to collisions, the *collision assumption*, and it is all that set A's classical supply bound asks of the hash. The *extended claim* is our assumption that neither exclusion applies to the other games that we name, so that they too have their random-oracle values. Sets U and C need it for multi-collisions, and keyed trees need Assumption KT of Section 3.

For all three sets, Theorem 1 bounds safety against classical attackers. Theorems 2 and 3, which treat quantum attackers and privacy respectively, are given as sketches. Theorem 2 does not apply to set C, which is included to show the byte cost of the quantum bound and of the narrower assumptions.

## 1. The format

### The ledger that we start from

The ledger is specified in Section 3 of [the flat ledger's theorems](flat-ledger-theorems.md), the page that has Theorems A (safety), B (privacy), C (extraction) and Restore (recovery from a seed). We work under [its assumptions](flat-ledger-premises.md). Theorem E is the quantum bound for [set W](../quantum-proofs/quantum-ledger-reductions-set.md). Witnesses are extracted as on [the extractor's page](ledger-theorem-no-oracle.md). Theorem 5 is the last-challenge extractor of [its supplement](ledger-theorem-extractor.md), and the *bridges* 3(a) to 3(f) there adapt extraction to details of a format.

Circuits compute a hash $h$, which is TurboSHAKE256. Three random oracles stay outside them: $G$ for wallets and their proofs, $G'$ for block proofs, and $G''$ for the keys of keyed trees. The identifier $pid$ binds the network and its formats. A *branch* names the rules in force between two upgrades, and a *type* $\mathrm{ty}$ fixes a wallet proof's circuit and parameters, including the number $K$ of epochs that it can read. A *device* signs a payment, and a *host* proves it and *releases* it to strangers.

An epoch here is $2^{15}$ blocks, or 28.4 days, so $K=256$ covers about 20 years. A note has one nullifier for each epoch, shown on chain as a 32-byte *name*. $F_f$ is the set of names published in epoch $f$, and a consensus limit, the *room*, bounds its size. A payment's anchor, the earlier state against which it is proved, fixes a number $e$ of closed epochs. Clause 2 of the payment's relation asks for a *read* of each one since the note was made: a path to two neighbors in the epoch tree, with the note's name strictly between them.

A wallet proof of a statement $x$ has seven rounds. In round $i$ the prover hashes its message and a nonce to a digest $d_i$. Then $G(\mathrm{ty},i,x,d_1,\ldots,d_i,lk)$ returns the challenge $\rho_i$, a *link* $lk$ for the next query, and $b_i$ *ground bits*. The prover grinds, trying nonces until those bits are zero. The round's error is $\varepsilon_i$, and the seven digests form the *stub*. The block proof covers a list of stubs. It shows that each has a proof body that passes *Check*, the rest of verification, and *Tie*, which binds the statement to the proof's *ports*, its public values that stay off chain.

From set W we keep the memos, a digest $zid$ of the chain's history in each statement, and clause 6, the *encrypted witness* (Section 6 of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md)). This is a short form $sw$ of the witness, in the variant that allows long signature keys. Its key $ke$ stays with the host, and the quantum reduction recovers that key in order to decrypt.

### Nine changes

Note commitments have $\omega=61$ bytes, against 60 in set W. Besides that, the format makes nine changes.

**F1 (names).** $\mathrm{name}(y)$ is the first 32 bytes of $h^{\mathsf{nm}}(y)$, with bit 0 replaced by the complement of bit 1. That leaves 255 free bits, where set W has 254.

**F2 (signer).** The signer is either the *standard signer*, SLH-DSA-128f, or *our signer*, a set of [our SPHINCS+ variant](../signing/hash-signer-many-keys.md) on $h$ that never refuses to sign. $pid$ hashes its specification and numbers, and keys are generated from $G(\text{seed},\text{role},pid,\text{account})$. The searched sets of that page can refuse, so they also need the format and terms of Theorem K4 of [set W](../quantum-proofs/quantum-ledger-reductions-set.md), and the term $\mathsf{tuf}$ of its part (c).

**F3 (tops).** A tree's tops are fixed when its epoch closes. The statement holds a 32-byte digest $nr$ under $G$, chained epoch by epoch over each tree's kind, height $L_f$, key $K_f$, count and tops, and a read picks its top by hidden bits. The block proof's opening step, step 0, hashes the tops in one chain under $G'$, each call at a place of its own. Every list after the first of its type adds its live tops to the block's weight, which the room also caps.

The tops are coefficients of the constraints, so whoever proves or verifies must *fold* them, that is, combine them under the challenges. This needs care. The host derives $ke$, as well as the key and nonce of clause 5 and its *tape* of masks, from a seed $ck_1$ that sees the tops only through $nr$. A retry on false cached tops could therefore use the same masks under other challenges, and unmask the witness. So at each proof the host rehashes the whole chain from the bytes that it folds, derives each state $T_f$ (below) anew, and refuses unless the result matches the anchor's header. Its names, paths and headers come from its own chain, because false names from a server can reveal the epoch in which a note was created. Relays, block provers and validators also fold only tables that match. Caches hold bytes, never verdicts, states or folds.

**F4 (wallet proof).** We use the *random-modulus proof*, from Section 7 of [the random-modulus test](../short-proofs/random-modulus-rows.md), with the block proof's constraints to match. It commits to polynomials of degree below $k=\mu k_0$ on $\ell=2^{16}$ points, and opens one point in each of $t$ out of 64 strata. The last round grinds 20 bits and the others 18. A type takes one of two tuples, where $A$ is the agreement threshold, $t'$ counts mask entries, and $k_0$, $\rho$ (with no index) and $\mathsf{s}$ are that page's $H,r+1,s$.

| $\mu$ | $t'$ | $k_0$ | $t$ | $A$ | $\rho$ | $\mathsf{s}$ | $\varepsilon'$ |
|-|-|-|-|-|-|-|-|
| 4 | 20 | 1,624 | 40 | 9,493 | 2,393 | 640 | $2^{-122}$ |
| 8 | 16 | 1,620 | 59 | 17,685 | 3,218 | 860 | $2^{-117.4}$ |

Here $\varepsilon'$ is a free parameter of the test's analysis. With it, both tuples [give](../../code/systems/flat-parameter-set/exact_tuples.py) $\varepsilon_6\le 2^{-116}$ and $\varepsilon_7\le 2^{-111.5}$. Their first error is below $2^{-226}$, but we charge only $\varepsilon_1\le 2^{-119.5}$, the level of set W, which is the bound that Lean checks. The test's monomials have degree at most $\mathsf{d}=256$, in two variables for large types, as $\mathrm{ty}$ says. The third sumcheck domain has its exact size $m_3$. The circuit is laid out in strips of 32 positions, of which a read in set A fills 23. The unused positions are fixed to 0 and not committed. A column's 32-byte salt is hashed first. Every round hashes a 32-byte digest $nx$ of the statement, as in bridge 3(a).

**F5 (nonces).** The test is shown to hide the witness on all but a rare set of challenges, which the prover refuses. The others are *plain*. A challenge whose draw by rejection fails is invalid, as in bridge 3(e): the verifier rejects it, and the prover counts it as refused. The prover takes the least nonce that gives zero ground bits and a plain challenge. Nonces run below $2^{b_i+11}$ in set A, and below $2^{b_i+12}$ in sets U and C.

**F6 (block proof).** Any block proof will do that meets these conditions.

- It is compiled as in Section S2 of [the ledger's supplement](flat-ledger-theorems-details.md), with 32-byte nodes and at most three digest fields per call. It hashes each payment's whole record (type, statement, stub and challenges), with $nx$ and $e$, and its shape names the length of F3's chain.
- Its constraints hold exactly when Check and Tie pass, and it is complete unless nonces run out.
- It has the round-by-round soundness (RB) and the fixed places (Pl) of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md), with at least four ground bits per round. One round error $\epsilon$ bounds all its shapes.
- It keeps to the loads in Section S3 of [the supplement on the clock](../quantum-proofs/quantum-ledger-reductions-segments.md): $2^{22.5}$ oracle calls per payment, and the time for one run of its *reader*, the extractor that recovers proof bodies from the log of $G'$.

**F7 (header).** Inside a block, a payment has a canonical 9-byte header: 15 bits of anchor, 2 of class, 51 of fee, and flags. A transparent balance adds 7 bytes and an expiry 4, and an anchor lives at most $2^{15}$ blocks. All hashes, gossip and caches take the expanded fields.

**F8 (kinds and tags).** Clause 2 reads each epoch tree according to its kind. $pid$ names all kinds, $G''$, and the added tags of $h$, which are tag 31 with a subtag in bits 48 to 50 (0 for sg, 1 for key, 2 for ap). A type names its caps, its truncations, and the kind and height for which it lays out each read (Lemma 4).

**F9 (oracles).** $G$, $G''$ and the long calls of $G'$ are [the BLAKE2b chain](../quantum-proofs/chained-blake2b-oracles.md), and $pid$ names their labels and layouts. Each step is one whole block of BLAKE2b-512 with no key or salt: 8 bytes of header, 40 of label or chaining value, and 80 of data. The header names the oracle, and long answers go by block number. The one-block calls of $G'$ have their own personalization string, and each kind of call, step 0 included, is either long or one-block, never both. A long call's place is its oracle, its label and an index at a fixed field. $G''$ keeps its 64-byte links in the data. No chaining value leaves the party that computed it. BLAKE2b's cipher is not called by any constraint, by Check (given its challenges) or Tie, or by the signer, KEM or DEM.

### The three sets

$K_i$, with the index of a round, is the number of inputs with one digest $d_i$ that the proof tolerates.

| | Set A | Set U | Set C |
|-|-|-|-|
| Bytes of $d_1$; of $d_2$ to $d_6$; of $d_7$ | 59 each | 40 each (or 36) | 30; 29; 31 |
| $K_1$; $K_2$ to $K_6$; $K_7$ | 1 each | 3 each (or 4) | 20; 40; 10 |
| Bytes of a Merkle node in the wallet proof | 64 | 64 | 62 |
| Children of a node in an epoch tree | 2 of 64 bytes | as in A, or keyed: 3 of 341 bits | keyed: 4 of 32 bytes |
| Height $L$ of the tops | 19 | 19, or 12 | 10 |
| Circuit positions per read | 23 | 23, or 16 | 14 |
| Encrypted witness | yes | yes | no |
| $\epsilon$ | $2^{-133}$ | $2^{-133}$ | $2^{-128}$ |

In set A the quantum reduction may either search for $ke$ or read it from the proof, and in set U it searches. Keyed trees cut U's upload to 273 kB if they are used from genesis. They [save](../../code/systems/flat-parameter-set-joins/classes.py) 7 kB if adopted in year 10, and nothing yet if adopted in year 20.

Three other choices move set A's sizes, and [the page of prices](../short-proofs/shorter-proofs-priced.md) has more. With our signer, which is sized for an ideal hash, it uploads 195 kB and takes 825 bytes on chain. With ML-DSA, under Assumption (tables) in Section S6 of [the ledger's supplement](flat-ledger-theorems-details.md), [we compute](../../code/systems/flat-parameter-set/uploads.py) uploads of 168 to 181 kB for the one or two blocks that [its layout](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.out) fills, and at most 192 kB with one block to spare. [The block proof on one row per level](../short-proofs/flat-block-proof.md) brings the 839 bytes down to 769, at [the mean length](../../code/shared/keccak-block-proof/means.out) of the proofs made for set A. All these figures rest on the random-modulus test. With both proofs tested at half the code's distance, where the theorem of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) applies, a payment [would take](../../code/short-proofs/shorter-proofs-priced/flat-bytes/six_rounds.py) 757 kB and 1,012 bytes.

[A prototype of the wallet proof](../../code/short-proofs/shorter-proofs-priced/payment-build) measures these sizes. On set A it [uploads](../../code/short-proofs/shorter-proofs-priced/payment-build/size.out) 287 kB, or 194 kB with our signer. It has the strata, masks and salt of F4, the three kinds of epoch tree, and the chained $nr$ of F3, which the host and the validator [rehash from the tops](../../code/short-proofs/shorter-proofs-priced/payment-build/records/test.out). It runs on the oracles of F9 or on keyed BLAKE3. Its instances are single payments on one kind of tree, with tags of its own, 60-byte commitments, columns hashed with their unused positions in place and a given anchor, so the bounds below are for the format as written.

### Epoch trees

Sans-serif letters and $a,j,l,I,E_f,N_f,A_f$ are local to epoch trees. A *kind* of tree has arity $a$ and nodes of $\mathsf{n}$ bits. The pair is $(2,512)$ for an unkeyed tree, and $(3,341)$ or $(4,256)$ for a keyed one, so that the children always fit in 128 bytes.

The tree's entries are 0, the sorted names of $F_f$, and then $2^{256}-1$ repeated. Leaf $j$ holds entries $3j,\ldots,3j+3$, and so three gaps between neighbors. The $|F_f|+1$ gaps take $\mathsf{l}=\lceil(|F_f|+1)/3\rceil$ leaves. The tops $E_f[\mathsf{u}]$ are the nodes at height $L$ with one of these leaves below them, and their number is $N_f=\lceil\mathsf{l}/a^L\rceil\le\mathsf{X}=447$. At 910 payments per block an unkeyed tree has 38 tops. Its calls and padding leaves are those of the flat ledger.

A keyed tree is fixed by $\mathcal{U}=(pid,\text{mode},\text{sizes},f,\text{sorted }F_f)$. Once the epoch is complete, its key is computed by a chain of calls, with no nonce:

```math
\mathsf{c}_0=G''(pid,\text{mode},\text{sizes},f,|F_f|),\qquad\mathsf{c}_{i+1}=G''(f,i,\mathsf{c}_i,\text{chunk }i\text{ of the names}).
```

The last call, the *draw*, gives $`K_f=K(\mathcal{U})=G''(f,i,\mathsf{c}_i)`$ at the last $i$. The three sorts of call have their own tags, answers have 512 bits, and the answer held in a call is its *link*.

A *place* $\mathsf{p}$ names the mode, $f$, a height $l\le L$ and an index. It is *live* if a leaf $`j<\mathsf{l}`$ lies at or below it, and otherwise *dead*. $\Omega(\mathcal{U})$ holds the places of the tops and all children of its live places, ordered by height. A *message* is 128 bytes and a flag. The true message $`\mathsf{m}_{\mathsf{p}}`$ is the four entries at a live leaf, and the values of the $a$ children at a live node, zero-filled and with flag 0. At a dead place it is 0 with flag 1. The value at $\mathsf{p}$ is a tweakable hash of $\mathsf{n}$ bits, $`\mathsf{y}_{\mathsf{p}}=\mathrm{Th}(K_f,\mathsf{p},\mathsf{m}_{\mathsf{p}})`$.

We build Th from $h$ so that a node costs one call of the permutation. Let $A_f$ be the sponge's state after one padded block that holds $K_f$, $pid$, the mode and $f$, and let $T_f$ be its last 72 bytes. Th applies the permutation to the message's 128 bytes followed by $T_f\oplus\mathrm{pad}$, and truncates the output. In the first 8 of those 72 bytes, pad writes the tag (leaf or node, by $l$), $l$, the index and the flag, each at fixed bits of its own, together with the sponge's padding. This is $h$ on two blocks. The second is masked by the first 128 bytes of $A_f$, which are the long output of $h$ on the unpadded first.

[Jhanwar and Tiwari](https://eprint.iacr.org/2019/1186) also trade a longer public value for shorter Merkle paths, as do [Fregly, Harvey, Kaliski and Sheth](https://eprint.iacr.org/2022/1730). [Bellare and Rogaway](https://eprint.iacr.org/1997/009) develop hashing under a key drawn after the message, and [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/492) use tweakable hashing to shorten the trees of batch signatures.

### The constraints of a read

A read must not show which top it ends in, so it selects one by a vector of bits $`\mathsf{e}_j`$, $`j<\mathsf{X}`$. The constraints of read $f$ are those in Section S1 of [the ledger's supplement](flat-ledger-theorems-details.md), with $L$ nodes and the equations below. Sums are XOR. In is a call's input state, and $`\mathrm{On}_l`$ is the output of the call at height $l$, truncated to $\mathsf{n}$ bits. The bit $lv_f$ says that the note was made in epoch $f$ or earlier.

Idle reads, which hide the note's age, climb the empty tree of the kind. Stars mark that tree, taken under the zero key and one fixed epoch number if it is keyed. It also stands for every $f\ge e$.

- (T1) $`\mathsf{e}_j\sum_{i<j}\mathsf{e}_i=0`$ for each $j$, and $`\sum_j\mathsf{e}_j=lv_f`$.
- (T2) $`(\mathrm{On}_L,0)=(E^{*}[0],0)+\sum_j\mathsf{e}_j\mathsf{v}_j`$, where $`\mathsf{v}_j=(E_f[j]+E^{*}[0],0)`$ for $`j<N_f`$. For other $j$, a keyed tree has $`\mathsf{v}_j=(0,1)`$, which bars that choice, and an unkeyed tree has $`\mathsf{v}_j=(\text{padding node at height }L+E^{*}[0],0)`$.

In a keyed tree each call must also carry its true place. A word $I$ spells the path, at two bits per digit: first $\phi(j)$, the number $j$ of the top in base $a$, and then one digit for each step down. It has $2L+9$ bits at $a=4$ and $2L+12$ at $a=3$, and the index at height $l$ is written $I\gg 2l$.

- (T3) $`I\gg 2L=\sum_j\mathsf{e}_j\phi(j)`$.
- (T4) The last 72 bytes of In at height $l$ are $`T^{*}+lv_f(T_f+T^{*})+\mathrm{pad}(l,I\gg 2l,\text{flag }0)`$.
- (T5) For $l\ge 1$, selectors $\mathsf{s},\mathsf{s}'$ equal bits $2l-2$ and $2l-1$ of $I$, and $\mathsf{s}''=\mathsf{s}\mathsf{s}'$. Here $\mathsf{s}''$ is a third selector at $a=4$, and the constant 0 at $a=3$. The $\mathsf{n}$-bit children $`\mathsf{d}_i`$ in In satisfy $`\mathrm{On}_{l-1}=\mathsf{d}_0+\mathsf{s}(\mathsf{d}_0+\mathsf{d}_1)+\mathsf{s}'(\mathsf{d}_0+\mathsf{d}_2)+\mathsf{s}''(\mathsf{d}_0+\mathsf{d}_1+\mathsf{d}_2+\mathsf{d}_3)`$.

Each equation has a shape that the wallet proof already handles. It is an AND of 64-bit lanes or of selectors, a selector times words of In (degree 4), or linear with coefficients that the statement fixes.

## 2. The pieces fit together

The flat ledger's theorems were proved for other names, for a prover that refuses no challenge, and for another wallet proof. Three lemmas bridge these differences, and a fourth moves a running chain from one set to the next.

**Lemma 1 (names).** With F1, the flat ledger's classical safety theorems (C, A and Restore) hold with collisions on 255 bits in place of 254.

*Proof.* Bits 0 and 1 of a name differ, so no name is one of the end values 0 and $2^{256}-1$. A name is still affine in the hash's output. Of names, the proofs use only these two facts and the event (Sc), that two calls made in the clear under nm or tx, on distinct inputs, agree on the free bits. ∎

The sketches of Theorems 2 and 3 below take the same argument as a step.

*Stop* is the event, in the proof of Theorem A, that an honest prover gets stuck, for instance because all its nonces fail. Theorems B1 and B2 and Proposition V are [the quantum privacy results](../quantum-proofs/quantum-ledger-privacy.md).

**Lemma 2 (refused challenges).** With F5, the bounds on Stop and in B, B1, V and B2 keep their terms, with two changes under the longer cap on nonces. Stop then pays for three inputs with one digest in place of two. And $b_1+12$ replaces $b_1+11$ in the term $\delta_1$ of Proposition V and in its running time.

*Proof for Stop.* By Section 5 of the random-modulus test, a challenge is refused with probability at most $\ell/2^{128}$ in round 1 and $2^{16}/(2^{128}-2^{16})$ in round 6. A draw by rejection has four tries, as in Section 5 of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md), and fails with probability at most $2^{-256}$. Given the earlier challenges, plain ones therefore have density above $1-2^{-111.9}$ in each round. So $2^{b_i+11}$ distinct points of $G$ all fail with probability at most $e^{-2047}$, where Theorem A has $e^{-2048}$. Lemma (stop), below, treats the longer cap. ∎

*Proof for B.* Only hop (3) changes, which simulates the wallet proofs by Lemma 7 of [the extractor's page](ledger-theorem-no-oracle.md). What the prover releases is a function of $G$, so we may let it try its nonces in order. For each round $i$ in turn, draw in advance a list of uniform answers, one for each nonce. Let $`\rho_i^{*}`$ be the challenge of the first answer that has zero ground bits and is plain, given $`\rho_1^{*},\ldots,\rho_{i-1}^{*}`$, or any plain challenge if there is none. The $j$-th new point of $G$ that the prover asks in round $i$ gets the $j$-th answer. New points get uniform and independent answers, so the real game keeps its distribution until a try is stale, where the games of Theorem B halt. Until then, a try in a later round is new or repeats one of the prover's own failed tries. So a proof that is completed has the challenges $`\rho_i^{*}`$, which are plain and are known before the salts are drawn. The unopened leaves are then made uniform as before, and Lemma 4 of the random-modulus test, with the masks of the inner protocol, gives (Z1) on plain challenges. The cap on nonces enters only through $T$, and a release that runs out fails alike in both games. ∎

*Proof sketch for B1, V and B2.* For B1, follow the proof for B. In hop (3) of V, swap the challenge's cell at the first read of every point whose ground bits are zero; the projector $X$ there covers all these cells. In B2, every such point holds a released statement. ∎

*Column knowledge*, (CK), says that a witness can be decoded from any set of committed columns on which the prover succeeds often enough. Theorem 5 gives a better bound from a stronger property, (CK+). There the decoder gets columns from accepted transcripts, of which some may differ from the committed table. Suppose that no challenge is bad, and that the committed table is accepted on more than an $\varepsilon_7$ share of the last challenges. Then the decoder must succeed whenever the true columns outnumber the others by $\Delta$. The extractor collects $`a^{*}`$ columns for it.

**Lemma 3 (decoding with false columns).** The random-modulus proof has (CK+) with $\Delta=k+97$ and $`a^{*}=A`$.

*Proof.* The terms are those of Theorems 1 and 2 of [the random-modulus test](../short-proofs/random-modulus-rows.md), at $j_0=34$. The prover's remainder names a vector of fractions $`\varphi^{*}=P^{*}/D^{*}`$. A column *agrees* if it passes the test, and is *fitted* if it equals the value of $`\varphi^{*}`$. The map pp takes the polynomial part of each component of a fraction, and truncates it to degree below $k_0$.

All opened points fall among $A-1$ given columns with probability at most $\varepsilon_7$, so under the hypothesis of (CK+) at least $A$ committed columns agree. As no challenge is bad, $`\deg D^{*}\le 15`$, $`\deg P^{*}\le k+15`$, and $`\mathrm{pp}\,\varphi^{*}`$ is a witness. At most 33 of the agreeing committed columns are unfitted, since an agreeing set of size $A$ through 34 of them would make the challenge $\pi$ bad.

Now take $a$ columns $V$ from accepted transcripts, so that all agree, with true ones leading by $\Delta$. At most $\eta=\lfloor(a-\Delta)/2\rfloor+33$ are false or unfitted. As in Berlekamp–Welch decoding, solve $DV=P$ on these columns, row by row, with $D\ne 0$, $\deg D\le 15+\eta$ and $\deg P\le k+15+\eta$. One solution is $`(D^{*},P^{*})`$ times the polynomial that vanishes at the false and unfitted columns. For any solution, $`DP^{*}-D^{*}P`$ has at least $a-\eta$ zeros. Its degree is at most $k+30+\eta$, which is less, since $2\eta\le a-k-31$. So it is zero, and we output $\mathrm{pp}(P/D)$. ∎

[The Lean proofs of the test](../../lean/short-proofs/random-modulus-rows/) work with uniform challenges, up to the bias of the last draw, before any hashing. They treat this decoder as a relation with no running time. `modulus_row_knowledge_b16` covers it for the flat ledger's own inner protocol, and a toy relation of one equation meets the hypotheses at F4's tuples (`instance_real`). `compiled_knowledge` and `compiled_knowledge_pair` cover any inner protocol that is sound for arrays, if neither it nor the multipliers read the test's sample, its answer or the claim. Lean also checks the test's soundness (`long_sample_names`). For the flat ledger's inner protocol, with tables and masks in the layout that it models, it checks hiding on plain challenges: the view has the distribution that a simulator gets from rows with no witness (`plain_coins_sim`, `sim_exists`). It checks the densities behind Lemma 2 (`plain_root`, `plain_coprime`, `plain_bits`), and errors of at most $2^{-119.5}$, $2^{-116}$ and $2^{-111.5}$ in rounds 1, 6 and 7 for F4's tuples (`rows_hold`). The other results on this page are argued on paper.

Lemma B in Section S3 of [the ledger's supplement](flat-ledger-theorems-details.md) treats upgrades. Part (a) lets a branch change types and block proofs, and part (b) lets it move the timing, depths and room under five conditions. The next lemma adds the kinds of tree. As there, branch $j$ starts at height $t_j$ and has lag $\gamma_j$, and $\mathrm{era}(t)$ is the epoch of block $t$.

**Lemma 4 (upgrades).** Let branches under one $pid$ take their types from sets A, U and C. Take the five conditions of Lemma B(b), with $\gamma_j\ge1$, $`\Lambda^{*}\le2^{15}`$ and these changes.

- Branch $j$ names a kind, a height $L$ and an epoch $g_j$, with $g_0=0$ and otherwise $`g_j\ge\mathrm{era}(t_j-1)`$. Tree $f$ has the kind and height of the last branch with $g_j\le f$. A type of branch $j$ lays out read $f$ by the same rule, taken over the branches up to $j$.
- Room keeps $|F_f|+1\le3\cdot447a^L$, for the $a$ and $L$ of tree $f$, so that all its gaps have leaves. This replaces what condition 3 asks of epoch trees.
- Validators keep the kind, height, key, count and tops of each closed tree, and its link in the chain behind $nr$, in place of its root.
- The header of block $t$ names the $nr$ that anchor $t+1$ has under the branch in force at $t+1$. Once a branch that changes the lag has started, no version cites an anchor below its start.
- A branch may drop clause 6 with its ports. A block always has room for one list of each type.

(a) The claim of Lemma B(b) on pruning holds. So do Theorem 1, Restore and the claim on joiners (Section S4 there), with $\epsilon$ and $\sigma$ at their largest, sums and maxima over all types ever admitted, and $W_F$ in use if any branch names a keyed kind.

(b) (A sketch.) Theorem 2 holds in the same way, with the search for $ke$, the shortest digest and validators that do not prune, until set C or any other type without clause 6 is admitted.

*Proof.* (a) The window of Lemma B(b) reads only boundaries, lags and lives. So a version of index $e$, mined in block $t$, has $e\le\mathrm{era}(t)\le e+p$, and every tree $`f<e`$ is complete at its anchor.

*Kinds.* The schedule is fixed first, so the kind and height of tree $f$ depend on $f$ alone. Its key, count and tops then depend on $F_f$ alone, and the $nr$ of index $e$ on the trees below $e$. A version of branch $j$ is mined below $`t_{j+1}`$, so $`e\le\mathrm{era}(t_{j+1}-1)\le g_{j'}`$ for every $j'>j$. Its type therefore lays out each read $`f<e`$ for the true kind of tree $f$, and its other reads are idle.

*Headers.* Let this version cite the anchor $l\ge1$, and let $j''\le j$ be the branch in force at $l$. The branches from $j''$ to $j$ have one lag, since those after $j''$ start above $l$, and their lists of boundaries agree with era at $l-\gamma_j$. So anchor $l$ has the index $e$ under $j''$ too, and the header of block $l-1$ names this version's $nr$. Its trees are closed by then, because $\gamma_j\ge1$.

*Pruning.* Verdicts and headers read the kept tops and links where those of Lemma B(b) read a root $R_f$. An undo below the end of epoch $f$ finds $F_f$, by condition 5, and the tree is built again when the epoch next closes. The rest is as there.

*Theorem 1.* Its proof takes all types at once, each with its own widths, caps and $K_i$, and the reader picks its tables by the block's height. In step (i), the note tree is descended at the depths of the version's branch, and each epoch tree by Lemmas (top) and (false read) for its own kind. Game KT and Lemma (planting) allow any $\mathcal{U}$ within room, and $\mathcal{U}$ names its mode and sizes, so one finder serves all keyed kinds. Step (iii) uses the window, and the other steps read neither timing nor trees. Clause 6 only restricts the prover. For Frz, the trees fit, so $N_f\le\mathsf{X}$ and the reads exist, and the game's prover passes the test of F3 by the paragraph on headers. Restore uses only Scan, Approve, Dev and Frz. A joiner's block proofs meet F6, and Lemma (budget) allows any number of them.

(b) The history $Z$ fixes each $F_f$, and so the kinds, keys and tops. Lemma 16 of the reductions descends one tree at a time. ∎

Unkeyed trees keep their 23 positions per read after such an upgrade. Once a single type with short digests is admitted, set A's bounds end for all notes. The signer (with its option SE, in Theorem 1), $\omega$, the oracles of F9 and the variant of $sw$ are fixed at genesis. Whether privacy survives such a branch is open, since the privacy theorems are for fixed depths and room.

## 3. Security of the format

### The classical setting

Theorem A bounds six events: value is created (Sup), a note is spent twice (Dbl), a mined payment departs from what was approved (Dev), an owner's scan misses a payment (Lost), a note is stolen (Thf), and an approved payment cannot be made (Frz). The *main line* is one run of all parties, with the validator and the block proof's reader. It takes time $T$ and makes $Q$ queries, which count every nonce tried, and the reader fails with probability $\kappa$.

[The extractor](ledger-theorem-no-oracle.md) replays the main line from *fork points*, the queries whose ground bits came out zero. $N_i$ is their expected number in round $i$. From the extractor we build explicit *finders* for problems about $h$. A problem has *work factor* $W$ for a finder if the finder succeeds with probability at most its expected time over $W$.

| Work factor | Problem |
|-|-|
| $W_i$ | $K_i+1$ inputs with one digest $d_i$, or a collision of $h$ |
| $W_n$ | a collision on the Merkle nodes of a wallet proof |
| $`W^{*}`$; $W'$ | a collision on $\omega$ bytes; on the 255 free bits of a name, or the same bits of $m$ |
| $W_F$ | the game KT for keyed trees, below |
| $W_E$ | the game wide $\mathsf{TCR}$ in Theorem 4 of [our signer](../signing/hash-signer-many-keys.md) |

Put $`1/W^{+}=1/W^{*}+1/W_F+1/W_E`$, dropping the terms of parts that are not in use. There are two extractors to choose from. The *basic* one, Theorem 2 of the extractor's page, replays from a proof's first challenge and asks only for (CK). It has $\chi_1=(\ell+1)/W^{+}$ and $\chi_0=0$. The *late* one, Theorem 5, replays from the last challenge and asks for (CK+). With the $\Delta$ of Lemma 3, it has

```math
\varpi=1+\frac{A}{\lfloor(A-\Delta)/2\rfloor+1},\qquad\chi_0=\frac{\varpi}{W_n},\qquad\chi_1=\frac{\varpi\ell}{W_n},\qquad\chi_7=\frac{\varpi A}{W_n}+\frac{A+1}{W^{+}}.
```

For both, $\chi_i=0$ in the other rounds. Sums and maxima over $i$ run over the rounds of all types.

### False reads

To spend a note again, an attacker might prove its name absent from an epoch that holds it. We follow such a read from the constraints down to a problem about the hash.

**Lemma (top).** Let $lv_f=1$ and $`f<e`$.

- In an unkeyed tree, the calls of read $f$ extend to bits that meet (T1) and (T2) exactly when the path ends in a top of the tree or, if $`N_f<\mathsf{X}`$, in the padding node.
- In a keyed tree, they extend to bits that meet (T1) to (T5) exactly when the following holds for some $`\mathsf{u}<N_f`$ and some digits below $a$. The calls are Th under $K_f$, with flag 0, at the places that these digits reach going down from top $\mathsf{u}$. Each value stands in the call above it, at its digit, and the last is $E_f[\mathsf{u}]$.

If instead $lv_f=0$ or $f\ge e$, the first path of the empty tree meets the equations, for every name.

*Proof.* A second-lowest 1 in $\mathsf{e}$ would have exactly one 1 below it, against (T1). So $\mathsf{e}$ has at most one 1, and by parity exactly one, say at $\mathsf{u}$. Then (T2) reads $`(\mathrm{On}_L,0)=(E^{*}[0],0)+\mathsf{v}_{\mathsf{u}}`$, and in a keyed tree its last bit gives $`\mathsf{u}<N_f`$. (T3) reads $I\gg 2L=\phi(\mathsf{u})$, and (T4) makes each call Th under $K_f$ at $(l,I\gg 2l)$. The right side of (T5) is $`\mathsf{d}_0,\mathsf{d}_1,\mathsf{d}_2,\mathsf{d}_3`$ at $(\mathsf{s},\mathsf{s}')=00,10,01,11$, and 11 is excluded at $a=3$. For the converse, fill in the bits.

For an idle read, put $I=0$, $`\mathsf{e}_0=lv_f`$ and all other bits 0. Then the state is $`T^{*}`$, the target is $`E^{*}[0]`$, and the first gap of the empty tree holds every name, since by F1 no name is an end value. ∎

So Lemma R of [the ledger's supplement](flat-ledger-theorems-details.md), that the equations express the relation, carries over with clause 2 read on such paths. That a type's tables are these equations is the hypothesis of correct circuits.

**Game KT.** A *hit* on $(\mathcal{U},K)$ is a place $\mathsf{p}\in\Omega(\mathcal{U})$ and a message $`\mathsf{m}\ne\mathsf{m}_{\mathsf{p}}`$ with $`\mathrm{Th}(K,\mathsf{p},\mathsf{m})=\mathsf{y}_{\mathsf{p}}`$, where true messages and values are taken under the key $K$. A program points to any $\mathcal{U}$ within room and gets a fresh uniform 512-bit key for it, as often as it likes. It wins with a hit on one of these pairs.

With one request, KT is a case of SM-TCR, the game of target collisions for tweakable hashes in [Bernstein et al.](https://eprint.iacr.org/2019/1086), with the tree's true messages as its targets. Aguilar-Melchor et al. also key each tree afresh, and reduce to that game at the price of a factor for the number of trees. KT takes all the keys in one game, and its repeated requests model a miner who varies an epoch's last block to draw many of them.

Repetitions of the game draw new keys and are independent for a fixed Th, so Lemma 4 of [the extractor's page](ledger-theorem-no-oracle.md) gives work factors. We write $\sigma$ for a bound on the time to read any $\mathcal{U}$ within room, ask its chain and build its tree.

**Lemma (false read).** Take a path as in Lemma (top), on the true key and tops, whose leaf has a member of $F_f$ strictly between two neighbors. In a keyed tree, one of its calls is a hit on $(\mathcal{U},K_f)$. In an unkeyed tree, one of its calls and a call of the tree form a collision of $h$. Conversely, every name outside $F_f$ lies strictly between two neighbors in the leaf of some path as in Lemma (top).

*Proof.* In a keyed tree, descend with the invariant that the current call has a place $\mathsf{p}\in\Omega$ and the output $`\mathsf{y}_{\mathsf{p}}`$, as it does at the top. If its message is not $`\mathsf{m}_{\mathsf{p}}`$, it is a hit. At a dead place this is always so, because of the flag. Otherwise $\mathsf{p}$ is live. If it is above the leaves, the word at the path's digit is the value of a child of $\mathsf{p}$, which lies in $\Omega$ and is the place of the next call. So with no hit the path reaches a true leaf, and a true leaf has no member between neighbors.

In an unkeyed tree, the tops and the padding node are true nodes, and we descend as in step (i) of Theorem A. For the converse, a name is not an end value, by F1. So a name outside $F_f$ lies in one of the $|F_f|+1$ gaps, and the true path to that gap is live. ∎

The game hands out a key after the tree is named, while the ledger computes the key from $G''$. The two match because the chain, barring a clash of 512-bit values, makes the attacker spell out the whole tree to the oracle before the draw. A finder who watches the queries can then plant the game's key as the answer.

**Lemma (planting).** Let the main line include the validator, ask $G''$ at most $T$ times and never program it. Let $\mathsf{E}$ run the main line once and then replay it from points of that run on fresh randomness, in expected time $\theta$ in all. Then $\mathsf{E}$ outputs a hit on $(\mathcal{U},K_f)$, for a tree of the first run's accepted chain, with probability at most

```math
(T+1)^22^{-512}+\frac{\theta+T\sigma}{W_F},
```

where $W_F$ is a work factor of KT for the finder below. Outside the event that the first term counts, equal keys drawn in the first run have equal $\mathcal{U}$.

*Proof.* The finder runs $\mathsf{E}$ and keeps the table of $G''$, indexed by answers. At a new draw of the first run it walks back along the links. If the walk spells the chain of some $\mathcal{U}$ within room, it points to $\mathcal{U}$ and answers with the game's key. It answers all other new calls, and all new calls of replays, with its own randomness, and a replay rereads the stored answers from before its starting point. Each answer is uniform given the past, so $\mathsf{E}$ keeps its distribution.

Let Bad say that an answer of the first run equals an earlier answer, or the link of this or an earlier call. Answer $t$ must miss at most $2t-1$ strings, so Bad has probability at most $T^22^{-512}$. Outside Bad, answers are distinct, and each call in the validator's chain of $\mathcal{U}$ was first asked after the call that gives its link. So the walk from the draw found $\mathcal{U}$ and no other, and the hit wins the game. Fewer than $T$ calls are draws with a walk, and each walk, like the last test, takes time at most $\sigma$. ∎

How hard is the game? Every call names one key and one place, so it aims at a single target, however many trees the attacker has drawn.

**Lemma (ideal value of KT).** Let Th be a random function, or the map of Section 1 with a random oracle of long output for $h$, and let $\mathsf{n}$ be the least width of a node. A classical program with $t$ requests and calls in all wins KT with probability at most $(t+1)2^{-\mathsf{n}}+t^22^{-513}$.

*Proof.* A call names at most one key (for $h$, in its first block). A key drawn at step $j\le t$ must miss the at most $j-1$ keys drawn or named earlier, and these probabilities sum to less than $t^22^{-513}$. If all keys miss, we may sample the whole tree when its key is drawn. Any other input under this key, in a call or in the output, has a fresh answer and one place, and so one target. For $h$, distinct triples of key, place and message give distinct strings of two blocks. ∎

At $t=2^{246}$ the bound is below $2^{-9.9}$ for $\mathsf{n}=256$, and about $2^{-21}$ if all keyed trees have $\mathsf{n}=341$. But circuits compute $h$, so it cannot be an oracle in the ledger's proof. The lemma is our evidence for an assumption, which only the classical figures for keyed trees use.

**Assumption KT.** Take Th on $h$, and $\sigma=2^{31}$. Lemma 4(ii) of [the extractor's page](ledger-theorem-no-oracle.md) builds a program of $2^{246}$ steps from the finder of Lemma (planting). We assume that it wins KT with probability at most 1/2. That lemma then gives $W_F=2^{246}/\sqrt2=2^{245.5}$.

### Two counts

A query spent against a block proof cannot also be spent against a wallet proof. So with one budget for both oracles, the attacker gains the larger of the two errors per query, and not their sum.

**Lemma (budget).** Let block proofs meet F6, and let $G'$ not be programmed. Let every run of the main line make $Q_G$ sampled queries to $G$ and $`Q_{G'}`$ new calls to $G'$, with $`Q_G+Q_{G'}\le Q\le T`$, and let $\kappa$ be the reader's error for this main line. For all $\Lambda_i\ge 0$,

```math
\kappa+\sum_i\Lambda_iN_i\le Q\max(\epsilon,\max_i2^{-b_i}\Lambda_i)+2(T+1)^22^{-256}.
```

*Proof.* Follow the step *Log* of Theorem S2.2 in [the ledger's supplement](flat-ledger-theorems-details.md), where clashes of digests cost the last term. When a round of a block proof is first touched, draw all its answers and read its bad set from the log, taking it empty if the log gives none. The ground bits and the challenge are fresh. So by (RB), whatever the past, the bits vanish and the challenge is bad with probability at most $\epsilon$. A first touch is a new call, so this happens somewhere with probability at most $`\epsilon\,\mathbf{E}Q_{G'}`$. Outside both events the reader succeeds. By the proof of Lemma 2 of [the extractor's page](ledger-theorem-no-oracle.md), $\sum 2^{b_i}N_i\le\mathbf{E}Q_G$. Both expectations are over one main line, so they add up to at most $Q$. ∎

The lemma serves any classical bound in which $\kappa$ and the $N_i$ belong to one game, as in Theorems C, 5, A and B.

The second count explains the longer cap in F5. Theorem A rules out two of an honest prover's nonces sharing a digest, which at set C's 29 bytes would make the bound vacuous by $T=2^{116}$. So we allow two, rule out three, and double the number of nonces.

**Lemma (stop).** Let $G$ not be programmed, and let a type's nonces run below $2^{b_i+12}$. Let $W_i^{(3)}$ be a work factor of finding three inputs of $h$ with one digest $d_i$, for the finder that runs the main line once and compares the honest prover's tries. Then all nonces of some round of an honest proof fail with probability at most $\sum_iT/W_i^{(3)}+Q2^{-1353}$.

*Proof.* Distinct nonces give distinct inputs. Unless three tries of a round share a digest, which the finder sees, the nonces give at least $2^{b_i+11}$ distinct digests, and so as many points of $G$ under one prefix. As in Theorem A's bound on Stop, the digests are fixed by one sponge state of 1,600 bits, and all points under a prefix are fresh when that prefix is first asked. For one prefix and one state, all fail with probability at most $e^{-2047}$, by the proof of Lemma 2. Sum over $2^{1600}$ states and $Q$ prefixes. ∎

So in Stop, three nonces with one digest take the place of two, and the last term is paid as in Theorem A.

### Classical safety

Theorem 1 says that the savings can be taken together, on all three sets. Its first bound covers inflation, double spends and altered payments. Its second adds lost payments, theft and freezing, and so brings in the signer and the KEM. Let there be $U$ accounts with $J$ addresses each. Write $\mathsf{euf}$ for the success of the reduction's forger against one key, and put $`\mathsf{del}=T\,\mathsf{cor}`$, where $\mathsf{cor}$ is the KEM's failure rate on uniform randomness.

**Theorem 1 (classical safety).** Take [the ledger's assumptions](flat-ledger-premises.md), with item 19 for this format, and the other assumptions of Theorem A. In particular, circuits are correct, and in Frz the next block is granted its mining work and any rule on timestamps. Let upgrades change only the types, $K$ and the block proof, as in Lemma B(a). On set A, U or C, let there be $Q\le T$ queries to $G$ and $G'$ in all, and at most $T$ to $G''$. With either extractor, and even if the attacker holds every seed, Sup, Dbl or Dev has probability at most

```math
\begin{aligned}\varepsilon_0={}&Q\max\Big(\epsilon,\ \max_iK_i2^{-b_i}\big(\varepsilon_i+T/W_i+\chi_iT\big)\Big)+4.25(T+1)^22^{-256}+(T+1)^22^{-512}\\&+\sum_i\frac{T}{W_i}+\sum_{\mathrm{ty}}\chi_0T+\frac{2T}{W^+}+\frac{T\sigma}{W_F}+\frac{T}{W'},\end{aligned}
```

where $W^+$ omits $W_E$. Any of the six events has probability at most

```math
\varepsilon_0+U\,\mathsf{euf}+UJ\,\mathsf{del}+\sum_iT/W_i^{(3)}+2T^22^{-256}.
```

For types with set A's cap on nonces, $W_i^{(3)}$ is taken for two inputs in place of three. Restore holds as stated, and on set A so do Theorems C and A, with names of 255 bits.

With our signer, let Adv be [its advantage under many keys](../signing/hash-signer-many-keys.md), for $U$ keys. Then $\mathsf{Adv}+UT2^{-256}+U^22^{-257}$ may stand for $`U\,\mathsf{euf}`$, given Assumption R of that page, which says that the signer's circuit is correct. On set C one may also take option SE there, which encrypts short hints in place of the signature. Then $W^+$ includes $W_E$ in the second bound, and $f_E+2^{224}/W_E$ may stand for $`U\,\mathsf{euf}`$. Here $f_E$ is the term $f$ of Theorem 4 there, whose padding and hypotheses we take, and $W_E=L_E/\sqrt2$ for the number of steps $L_E$ that it assumes.

*Proof.* We follow the proof of Theorem A, and redo the steps that the format touches.

*The wallet proof.* The inner protocol is that of set W, at F4's $\mu$, $k_0$ and $m_3$. The proof of Theorem S14.1 on the page of set W holds for any such sizes, and shows it sound for arrays (Section 7 of [the random-modulus test](../short-proofs/random-modulus-rows.md)). Theorem 2 of the test asks for $A>k+96$ and $i_0\ge16$, and F4's tuples have $i_0=A-k-128\mu-\rho+1=93$ and 484. So it gives (CK), and our Lemma 3 gives (CK+). By Lemma 3 there, the opened points all fall in a fixed set of $A-1$ columns with probability at most $\varepsilon_7$, which includes the bias of the draw. F4's tuples have $A\ge\Delta$. Only the prover refuses challenges, so F5 changes no error. Since circuits are correct, a solution of a type's constraints is a witness of the relation, with clause 2 read on paths as in Lemma (top), for the kinds, keys and tops that the statement names.

*The main line.* Nothing is programmed, and every mined version is selected. The main line keeps $G''$ as one more table, which it samples. The digests ty, $nx$ and $nr$, and each link of the chain behind $nr$, are names in the sense of bridge 3(a). On a run with no clash, walk back from a proof's first query: each name has one logged preimage, asked before the call that holds the name. So the log before the first fork point fixes the whole statement, tops included. The validator makes the statement from its own chain (item 19), so these are the true kinds, keys and tops. Clashes and queries out of order cost at most $2.25(T+1)^22^{-256}$, as in Theorem C.

*Listed values.* Both extractors hold the attacker to the first $K_i$ openings of a digest that a fork point's replays show. By bridge 3(c), $K_i+1$ openings give $K_i+1$ inputs with one digest, or a collision of $h$. So a filter fails in round $i$ with probability at most $T(1+K_iN_i)/W_i$, and a challenge is bad for a listed value with probability at most $\sum_iK_i\varepsilon_iN_i$. A column that differs from its table gives two paths to one of the top nodes in the first message, and so a collision on the proof's Merkle nodes. The late extractor leaves these to its finder $`\mathsf{F}_0`$, at a cost of $\varpi T(1+K_7AN_7+K_1\ell N_1)/W_n$ for each type. The basic one outputs them itself, and they are collisions on $\omega$ bytes, because a node has at least 62. We count them under (α) below. Outside these events we have a witness for every mined version. Let $\mathsf{E}$ be the extractor followed by the search below. Its expected time is at most $\theta=T(2+\sum K_1(\ell+1)N_1)$ for the basic extractor, and $\theta=T(2+\sum K_7(A+1)N_7)$ for the late one.

*From witnesses to a break.* The event Short collects the failures that show without rewinding: a collision (Sc) of names or of identifiers $m$, a forgery, a failed decryption and Stop. Let one of the six events hold on a clean run outside Short, and take any witnesses. We claim that they give (α) a collision on $\omega$ bytes among the tagged calls other than those of Th, (β) a hit on a keyed tree of the accepted chain, or, under SE, (γ) a hit in the sense of the signer's Theorem 4. Suppose that there is none. In step (i) of Theorem A, the descent in the note tree is unchanged, and Lemmas (top) and (false read) give $`nf_f\notin F_f`$ for $`\beta\le f<e`$. Steps (ii) to (iv) and the arguments for Sup, Dbl, Dev and Lost read neither the epoch trees nor the stub, and they use of names only what Lemma 1 supplies. Clause 6 and $zid$ only restrict the prover, and W's memos keep the argument for Lost (Section S17 of [the supplement on memos](../quantum-proofs/quantum-ledger-reductions-memos.md)). The argument for Thf stands for any signer, and under SE the signer's Theorem 4 replaces it. For Frz, room keeps $N_f\le\mathsf{X}$, so the reads exist by the converse of Lemma (false read), and Lemma (top) completes them to bits. The game's prover works from the chain itself, so it passes the tests of F3, and it meets clause 6. By F5 and F6 both proofs are then complete outside Stop.

*Three finders.* The search finds (α), (β) or (γ) by comparing each witness's calls with the validator's. Each outcome has a finder of its own, which runs $\mathsf{E}$. The first samples all oracles, so (α) has probability at most $`\theta/W^{*}`$. The second plants the keys of game KT in $G''$, and Lemma (planting) bounds (β) by $(T+1)^22^{-512}+(\theta+T\sigma)/W_F$. The third plants the accounts' keys in $G$ and is padded as in the signer's Theorem 4, which bounds (γ) by $(\theta+2^{224})/W_E$. Planted values are uniform given the past, so in all three the main line and its replays have the distribution of the real game, with the same $N_i$.

*The sum.* The terms in $N_i$ add up to at most $\sum\Lambda_iN_i$, with $\Lambda_i=K_i(\varepsilon_i+T/W_i+\chi_iT)$. Lemma (budget) bounds this sum together with $\kappa$, which gives the first term of $\varepsilon_0$ and $2(T+1)^22^{-256}$. The event (Sc) costs $T/W'$, and it is the only part of Short that Sup, Dbl and Dev need. Forgeries and failed decryptions are bounded as in Theorem A, or by Lemma 3 and Theorem 4 of the signer's page. Lemma 2 and Lemma (stop) bound Stop.

Restore uses only Scan, Approve and the events Dev and Frz. On set A every $K_i$ is 1 and no tree is keyed. So $`W^{+}=W^{*}`$, and with the basic extractor, the same steps without Lemma (budget) are the proofs of Theorems C and A. ∎

The theorem holds whatever the work factors are. The collision assumption, the extended claim and Assumption KT enter only when we give them values, in Section 4.

The Transfer theorem for [the chained BLAKE2b oracles](../quantum-proofs/chained-blake2b-oracles.md) carries such bounds from ideal oracles to those of F9, in an ideal model of BLAKE2b's block cipher. It adds a small gap $\delta$, and it slows every finder, which must now run two simulators. The finder for names can do with one.

**Lemma 5 (names first).** Under the hypotheses of the Transfer theorem, an event of Theorem 1 has probability at most $\delta+T^22^{-320}$ plus its bound above, taken with $uT/W'$ for names, time $sT$ for the other finders and for $\mathsf{euf}$, and $T$ for counts of queries. Here $(s,u)=(4,3)$ if each key of a table entry costs a unit of time, and $(3,2)$ if each entry does.

*Proof.* Follow the proof of Lemma N on the chained oracles' page, with the proof of Theorem 1 in its last step, and (Sc) left out of Short. It replaces the one-block BLAKE2b calls by a random function, and the cipher by the first simulator (Theorem 1 of [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827)). It looks for colliding names at that point, and only then passes to ideal oracles by that page's Lemma B, which brings the second. ∎

### Quantum safety

Theorem E bounds the same events against an attacker with $q$ superposed queries to each oracle. Its clause (a) covers Sup, Dbl and Dev, and its clause (b) all six. It is built on [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md), whose notation we borrow. They rewind a single false transaction, and a program called Find turns its witness into a collision. Their main term is an *energy* $\Psi$, which measures how far the attacker relies on lucky challenges. The hash enters through Col, the probability of finding a collision, and Clp, the *collapsing gap*: the advantage in telling whether a superposition of preimages has been measured.

To recognize a false transaction, the reduction needs the key of its encrypted witness. It either searches for the key or reads it off the proof (Theorems K1 and K2 of [the page on set W](../quantum-proofs/quantum-ledger-reductions-set.md), which K3 applies to the ledger). Set C has no encrypted witness, and so is not covered.

**Theorem 2 (quantum safety, sketched).** On sets A and U, Theorem E holds with the random-modulus proof in place of W's wallet proof, with $\ell=2^{16}$, and with $`\mathrm{Col}_{255}`$ for names. Its $\gamma_i,\tau_i,b_i$, and the round $i^\circ$ at which the key is read, are taken type by type. The mean $\mathbf{E}\Psi$ may be bounded by the reductions' Lemma 7 or by the ladder below. Set U uses the search, K1. With keyed trees, the reduction's programs also query $G''$, their success is averaged over $G''$, and the term Hit below is added.

*Proof sketch.* Lemma numbers are those of the reductions, which ask two things of a wallet proof. One is the decoding property (CK′), and the other is set W's (SY°), a symbol from which the key can be read. Lemma S9.3(a) of [the logged design's stages](logged-ledger-theorems-stages.md) proves both for the random-modulus proof at F4's first tuple, and its proof reads the tuple only through the errors and the decoder's time. Names enter only through Lemma 16(b) and the term $`\mathrm{Col}_{255}`$, as in the proof of Theorem S9.6(a) there. The columns' Merkle paths start at the 64 top nodes of the first message.

The test that a transaction is *sound* now compares kinds, tops and keys with the measured history $Z$, and Lemma 16 descends from a true top. Reading the history takes $2^{10}$ more lookups in the oracle's database, and reading a block proof $2^{19}$ more, one for each place of a call. We draw $G''$ first and count it as part of the key of $h$, so the clauses for an unkeyed hash are not used. K1 to K3 are linear in $\Psi$ for each key, and Lemma 7 takes maxima over types. ∎

With keyed trees, the descent of Lemma 16(a) there may end in a hit rather than a collision, by Lemma (false read). *Hit* is the probability that Find, in its time in K1, outputs some $\mathcal{U}$ within room and a hit on $(\mathcal{U},K(\mathcal{U}))$. It is added, with weight 1, to the term Hash of K1. We have only ideal values for it.

Each place has one target, so we hope for the success rate of Grover's search, about $q^22^{-\mathsf{n}}$. The difficulty is that the attacker chooses the tree, in superposition, after querying Th. But the tree's key is a fresh answer of $G''$, and when it appears, Th is almost surely untouched under it. The proof makes this precise with [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracles, which keep a superposition of logs of the queries made.

**Lemma (quantum value, random functions).** Let $G''$ and Th be independent random functions, for one width $\mathsf{n}$. A program with $q$ superposed queries in all outputs $\mathcal{U}$ within room and a hit on $(\mathcal{U},K(\mathcal{U}))$ with probability at most $\max(8q'^22^{-\mathsf{n}},32q'^32^{-512})$, where $q'=q+\sigma+1$.

*Proof.* Letters are local, with $N=2^{512}$ and $M=2^{\mathsf{n}}$. We build a projector $\Pi$ that says "no hit is recorded yet", and bound how far one query moves the state out of it.

*One cell.* An oracle keeps a cell for each input, with basis $\bot$ and the values $\mathcal{V}$. Let $\mathbf{u}$ be uniform on the values and $w=\mathbf{u}-\bot$, so that the reflection $`C=1-ww^*`$ swaps $\mathbf{u}$ and $\bot$. Let $R$ add the value to the answer register and fix $\bot$; it commutes with diagonal projectors. A compressed query is $O=CRC$. If $Q$ projects on $m$ values and $\eta=\lVert(C-1)Q\rVert=\sqrt{2m/|\mathcal{V}|}$, then

```math
\text{(a) }\lVert QC(1-Q)\rVert\le\eta,\qquad\text{(b) }\lVert OQ-RQ\rVert\le2\eta,\qquad\text{(c) }\lVert QO(1-Q)\rVert\le2\eta.
```

For (b), write $OQ-RQ=CR(C-1)Q+(C-1)QR$. Its mirror image gives (c), since $QR(1-Q)=0$.

*The projector.* Purify both oracles, with every cell in state $\mathbf{u}$, and conjugate the cells of $G''$ by $C$. Its basis states are then logs $\beta$, empty at the start. A log *derives* the key $K$ for $\mathcal{U}$ if it holds the chain of $\mathcal{U}$ with last answer $K$. An injective log derives each $K$ for at most one $\mathcal{U}$. The cells of Th under $K$ form a register $`\mathsf{T}_K`$, and $\Phi$ projects it on its starting state.

Fix $\mathcal{U}$. A list $y$ of values on $\Omega$ fixes each message $`\mathsf{m}_{\mathsf{p}}(y)`$ from lower places. Call the cells of these messages *true*, and the others *free*. Let $E_y$ say that the true cells hold $y$. The $E_y$ are orthogonal, by the first place where two lists differ. We compress only the free cells. Let $C_y$ be $C$ on all of them, let $J_y$ say that a free cell at some $\mathsf{p}\in\Omega$ holds $`y_{\mathsf{p}}`$, and put

```math
V=1-\sum_yE_y+\sum_yE_yC_y,\qquad F=\sum_yE_yJ_y,\qquad B_{\mathcal{U}}=VFV.
```

Here $V$ is a Hermitian unitary that commutes with each $E_y$. It sends the free cells of the starting state to $\bot$, so $`B_{\mathcal{U}}\Phi=0`$. Let $`\Pi=\sum|\beta\rangle\langle\beta|\otimes\Pi_\beta`$ over injective $\beta$, where $`\Pi_\beta`$ is the product of $`1-B_{\mathcal{U}}`$ on $`\mathsf{T}_K`$ over all derived keys.

Split the state by the set $S$ of keys whose registers lie in $1-\Phi$; this splitting commutes with $\Pi$. After $t$ queries, $`|\mathrm{dom}\,\beta|+|S|\le t`$. The program's own maps commute with $\Pi$ and keep this bound. So $\lVert(1-\Pi)\psi\rVert$ starts at 0, and a query raises it by at most the largest $`\lVert(1-\Pi)O_\xi\Pi\rVert`$ on such states, over inputs $\xi$.

*A query to Th under $K$.* Fix $\beta$. If $K$ is not derived, the step is 0. Otherwise it is bounded by $F(VRV)(1-F)$, which is block diagonal in $y$ and vanishes off the $E_y$. On a true cell, $VRV=R$ commutes with $F$. On a free cell $VRV=O$, and with the other cells fixed, $F$ is 1, 0 or the projector on one value. By (c) the step is at most $2\sqrt{2/M}$.

*A query to $G''$ at $x$.* Fix $S$ and the rest $\beta'$ of the log, which is injective. Let $Q$ project cell $x$ on $S$, the values of $\beta'$ and the links in $x$ and $`\mathrm{dom}\,\beta'`$: in all $m\le2t+1\le2q'$ strings. Any other value $z$ keeps the log injective. It is no link, so it derives at most the key $z$ itself, whose register lies in $\Phi$. Hence $`\Pi=\Pi_{\beta'}`$ on $1-Q$. As $`\Pi_{\beta'}`$ commutes with $O$ and $Q$, the projector $1-\Pi$ kills $(1-Q)O(1-Q)\Pi$, and it kills $RQ\Pi$ too. By (b) and (c), the step on a unit vector $\chi$ is at most $2\eta(\lVert Q\chi\rVert+\lVert(1-Q)\chi\rVert)\le4\sqrt{2q'/N}$. Let $\mu$ be the larger of the two bounds on a step.

*The output.* Let the program ask the $l\le\sigma$ calls of its chain and output them with their answers $z_i$, and fix the output. Put $H=\sum E_yH_y$ on $`\mathsf{T}_K`$, where $H_y$ says that the named cell is free, lies at $\mathsf{p}\in\Omega$ and holds $`y_{\mathsf{p}}`$. Winning is the projector $`e'e'^*\otimes H`$, with $e'=\bigotimes C|z_i\rangle$. For $e=\bigotimes|z_i\rangle$ we have $\langle e|e'\rangle^2=(1-1/N)^{2l}$, so $`\lVert e'e'^*-ee^*\rVert\le\sqrt{2\sigma/N}\le\mu/4`$. On $e$, $\Pi$ has the factor $`1-B_{\mathcal{U}}`$, and $`\lVert H(1-B_{\mathcal{U}})\rVert=\lVert HV(1-F)\rVert\le\sqrt{2/M}\le\mu/2`$ by (a). So the square root of the probability is at most $(q+\sigma)\mu+3\mu/4$. ∎

The real Th is a sponge, whose permutation the attacker can also invert. For that case we have a sketch.

**Claim (quantum value, permutation).** Let Th be the map of Section 1 on a uniform permutation $\pi$ of $b=1600$ bits, with capacity $c=512$. Allow $q$ superposed calls to $G''$ and $\pi^{\pm1}$, a call in place counting as two. With $q'$ as above, $p'=2^{-512}$ and $|\Omega|$ at its largest, the probability of such an output is at most

```math
\big(1.74q'2^{-\mathsf{n}/2}+4.7(q'+3)^{1.5}\sqrt{p'}+8q'^2|\Omega|2^{-b/2}\big)^2.
```

*Proof sketch.* Run the proof above on the harmonic vectors on records of [the collapsing bound for sponges](../quantum-proofs/sponge-collapsing-bound.md), Section 2, with a cell for each input of $\pi$. The log is $G''$ together with the cells of first blocks. A value of such a cell names the *slice* of inputs with the same inner part, which stands for $`\mathsf{T}_K`$, and "injective" asks for distinct nonzero inner parts. Put $`B_{\mathcal{U}}=W^*JW`$, where $W$ applies the swap to the true cells in order, and $J$ says that they are filled and that another cell of some place holds its true truncated value.

Call $j$ costs $\sqrt{3.003\cdot2^{-\mathsf{n}}}$ forward in a slice (Lemma 4(i) there), and $4\sqrt{3(j+1)p'}$ on the log. An inverse call lands in slice 0 or a named slice on a set of density $\varrho\le(j+2)2^{-c}$. Making it block diagonal there costs $\sqrt{3.003\varrho}+O(\varrho)$. It then keeps the log and $J$, and commutes with each factor of $W$ up to $`2\sqrt2\,2^{-b/2}`$. These last errors and those of Lemma 3 there make the third term. ∎

[Kim](https://eprint.iacr.org/2026/2135) proves a bound of the same leading shape for preimages of a sponge (Theorem 4).

### A ladder of tests

The reductions bound the energy by collapsing games that run one long test, and the ideal value of a collapsing gap grows with the game's time. Could the test stop early? Run a short test first, then one about $\sqrt e$ times longer, and so on, and stop at the first failure. Climbing this ladder to a random height does the work of the long test, and we can bound its typical time. The worst case is no shorter, so no figure in Section 4 uses it.

The notation is that of Sections 2 to 4 of the reductions, and Lemmas 3 and 7, (E1) and (E2) are theirs. A *site* $\mathsf{s}$ is an oracle input with its history. On the image of $`\Pi_{\mathsf{s}}`$ it has an operator $`X=\iota^*Y\iota=S_{\mathsf{s}}S_{\mathsf{s}}^*`$ and a *filter* $`\Phi_{\mathsf{s}}=\tau_{\mathsf{s}}(X+\tau_{\mathsf{s}})^{-1}`$, which is near 1 on states that would fail if the site's challenge were redrawn. A *turn* is one use of a rotation Rot, with eigenvalues $e^{\pm2i\vartheta}$ where $X$ has $\sin^2\vartheta$. The letters $\kappa,\eta,k,c_j,G_m,\omega_m$ and $\pi_m$ are local. Fix an integer $\bar m\ge0$, put $`G_{-1}=1`$, and for $0\le m\le\bar m$ put

```math
\tau_m=\tau_{\mathsf{s}}e^{\bar m-m},\quad\Phi_m=\frac{\tau_m}{X+\tau_m},\quad G_m=\Phi_0\cdots\Phi_m,\quad\omega_m=\prod_{l<m}(1-e^{l-\bar m}),\quad\pi_m=e^{m-\bar m}\omega_m.
```

*Rung* $m$ prepares $`\sum_{j<k}\sqrt{c_j}|j\rangle`$, applies $\mathrm{Rot}^j$, and *passes* if the projection back on the prepared state succeeds. Here $\sinh(\kappa/2)=\sqrt{\tau_m}$, $\eta=e^{-\kappa}$ and $k=\lceil10/\kappa\rceil$, and the $c_j$ are proportional to $\eta^j$, with sum 1.

**Lemma (ladder).** (i) $\sum\pi_m=1$ and $`\sum\pi_mG_m=\Phi_{\mathsf{s}}`$. (ii) $`X\sum_{m\ge1}G_{m-1}/\tau_m\preceq e`$. (iii) From $\iota\chi$, rungs $0,\ldots,m$ all pass with an effect (an acceptance operator) between $G_m$ and $\bar cG_m$, where $\bar c=1.0002^{\bar m+1}$. Under $(c_j)$, $j$ has mean at most $1/(2\sqrt{\tau_m})$ and mean square at most $1/(2\tau_m)$.

*Proof.* (i) With $y=e^{m-\bar m}$ we have $`\Phi_{\mathsf{s}}=\Phi_m(y+(1-y)\Phi_{\mathsf{s}})`$, so $`\omega_mG_{m-1}\Phi_{\mathsf{s}}=\pi_mG_m+\omega_{m+1}G_m\Phi_{\mathsf{s}}`$. Sum this, with $\omega_0=1$ and $`\omega_{\bar m+1}=0`$, and put $X=0$ for the first claim. (ii) The sum telescopes, since $`XG_m/\tau_m=G_{m-1}-G_m`$ and $`1/\tau_m=e/\tau_{m-1}`$.

(iii) A passing rung applies $\sum c_j\mathrm{Rot}^j$. On the eigenvalue $\zeta=e^{\pm2i\vartheta}$ this is $\frac{1-\eta}{1-\eta\zeta}\cdot\frac{1-\eta^k\zeta^k}{1-\eta^k}$, of equal size for both signs. As $(1-\eta)^2=4\eta\tau_m$ and $|1-\eta\zeta|^2=(1-\eta)^2+4\eta\sin^2\vartheta$, the first factor has squared size $\Phi_m$. That of the second lies between 1 and $`\coth^25<1.0002`$. Truncating at $k$ lowers the moments, which are at most $\eta/(1-\eta)$ and $2\eta/(1-\eta)^2$. ∎

The program $\mathcal{L}$ draws a round $i$ in proportion to $\gamma_i$, and a height $m$ by $(\pi_m)$. It follows the proof of Lemma 7 up to staying with probability $`\gamma_{\mathsf{s}}/\gamma_i`$. Then it copies $\mu_1,\ldots,\mu_i$, which by Check are preimages of the digests $d_1,\ldots,d_i$ in the site's input. Its second stage erases the copies, applies $\iota$, halts at the first failed rung and accepts after rung $m$. Padded with fixed preimages, it plays [Unruh's](https://eprint.iacr.org/2016/508) collapsing game with seven sessions (Definition 8) on the truncated hash $h_d$, with a gap of size $`\mathrm{Clp}_7(h_d)`$.

Let $\Psi^\circ$ be $\Psi$ with the exact filter in place of the long test, so that $\Psi\le1.03\Psi^\circ$ by (E2). Lemma S4.2 of [the supplement on options](../quantum-proofs/quantum-ledger-reductions-options.md) holds with $\Psi^\circ$ for $\Psi$, since its proof reads only the minimum in (E1). Put $\hat\gamma=\max\gamma_i$, $`N_\gamma=N_0\sum\gamma_i`$, $\Psi_0=\Lambda^2\bar\varepsilon+\varepsilon_Z\hat\gamma$ and $`B^2=\bar c\,(\sqrt{e\Lambda^2\bar\varepsilon}+\sqrt{1.6\varepsilon_Z\hat\gamma})^2+N_\gamma e^{-\bar m}`$.

**Theorem (ladder entry).** For any $h$,

```math
\mathbf{E}\Psi^\circ\le N_\gamma\Pr[\mathcal{L}\text{ accepts when measured}]\le\bar c\,\Psi_0+N_\gamma\mathrm{Clp}_7(h_d).
```

In the unmeasured game, let $w_m(\mathsf{s})$ be the weight that rungs $0,\ldots,m$ leave of $`\chi=\Pi_{\mathsf{s}}M_Z\varphi`$, with $`w_{-1}=\lVert\chi\rVert^2`$. Then $`\sum_{\mathsf{s}}\gamma_{\mathsf{s}}\tau_{\mathsf{s}}\sum_{m=0}^{\bar m}w_{m-1}/\tau_m\le B^2`$ for each key.

*Proof.* Fix the key. Site $\mathsf{s}$ is kept with the state $`\chi\sqrt{\gamma_{\mathsf{s}}/N_\gamma}`$, and these weights sum to at most 1. Measuring splits $\chi$ into the $`\Pi_{\mathsf{s},\mu}\chi`$, so by (i) and (iii) $\mathcal{L}$ accepts with probability at least $`\Psi^\circ/N_\gamma`$. Unmeasured, it accepts with probability at most $`\bar c\sum\gamma_{\mathsf{s}}\langle\Phi_{\mathsf{s}}\rangle_Z/N_\gamma\le\bar c\,\Psi_0/N_\gamma`$, by Lemma 3 and $`\gamma_{\mathsf{s}}\tau_{\mathsf{s}}=2^b\bar\varepsilon`$. Average over keys.

In the bound on weights, the terms with $m=0$ give at most $`N_\gamma e^{-\bar m}`$. Let $`f=\sum_{m\ge1}G_{m-1}/\tau_m\preceq1.6/\tau_{\mathsf{s}}`$, and write $`\chi=S_{\mathsf{s}}\xi+\varrho`$ as in Lemma 3. By (ii), $`\lVert\sqrt f\chi\rVert\le\sqrt e\lVert\xi\rVert+\sqrt{1.6/\tau_{\mathsf{s}}}\lVert\varrho\rVert`$. Use (iii) and Minkowski's inequality over sites. ∎

[A script](../../code/systems/flat-parameter-set/ladder_scalars.py) checks the lemma and the bound on weights numerically. To estimate times, let a turn take $2T$, let $`\tau_{\mathsf{s}}e^{\bar m}\le2^{-24}`$ at every site, and let $`\tau_{\min}`$ be the least $`\tau_{\mathsf{s}}`$. Rungs $0,\ldots,l$ make under $12.8/\sqrt{\tau_l}$ turns in all, a geometric sum, and rung $l$ is entered with weight at most $`w_{l-1}`$. So the rungs take at most $`25.6T/\sqrt{\tau_{\min}}`$, and in the unmeasured game their root-mean-square time is at most $`B/\sqrt{N_\gamma}`$ times that. On an ideal permutation, can the gap be charged at this time rather than at the worst case? We leave that open.

### Privacy

Theorem B says that an attacker's view can be simulated from a stated list of leaks. Its terms include $\mathsf{prf}$, the advantage against $h$ as a PRF under a secret prefix, and $\mathsf{spr}$, the advantage in telling encrypted memos from simulated ones. [Its quantum extensions](../quantum-proofs/quantum-ledger-privacy.md) are B1, for someone who records the chain and turns quantum later, and V and B2(c), for an attacker who is quantum throughout. Theorem B3 of the supplement on memos restates them all for the memos that our format takes from W.

These proofs hop through games that halt at rare coincidences, and end by showing that the last game is the ideal one. [That last step](../zero-knowledge/privacy-theorem-last-step.md) is proved only in the format of [the original flat design](flat-design.md).

**Theorem 3 (privacy, sketched).** In the form that B3 gives them, and with the $\varepsilon_0$ of Theorem 1, B and B1 hold on sets A, U and C, and V and B2(c) hold on A and U. The leaks are unchanged, with $nr$ in place of the epoch trees' roots. The bounds change in three ways.

- The games also halt if one $nr$ stands for two different trees of an epoch. With keyed trees this adds $(T+1)^22^{-512}$, or $29Q^32^{-512}$ against quantum queries.
- B2(c) gains Hit. If an address's blinding value $bl$ is disclosed, it also gains the cost of rewinding one more transaction: the bound for one charge of Theorem S4.6, in the supplement on options.
- Set C takes the term $T^22^{3-\lambda}$ of Lemma (stale) below.

*Proof sketch.* Hop (3) of Theorem B simulates the wallet proofs. It goes through by our Lemma 2 and by Lemma 4 of the random-modulus page, which gives hiding on plain challenges. By F3 a tape meets only one table of tops, and the digest key and the salts stand first in their hash inputs, as $\mathsf{prf}$ requires. The simulator never programs $G''$, though B1's time $t_s$ for simulating the oracles now includes it. Theorem 5 allows main lines that program $G$. ∎

On the chained oracles of F9, the sketch gives Theorem B with $\delta$ more, and with time $sT$ for every finder, those of its three terms $T/W'$ included, and in $\mathsf{prf}$, $\mathsf{spr}$ and $\mathsf{euf}$. The simulator then answers all queries to the cipher.

With our signer, take Assumption R. Part (c) of the corollary on [its page](../signing/hash-signer-many-keys.md) then proves the flat ledger's Theorem B with Adv in place of $`U\,\mathsf{euf}`$. The two terms that Theorem 1 adds to Adv do not appear, because Theorem B pays for a forgery in its last game, where the signing keys are already uniform and independent. Theorem 4 there, under its hypotheses, proves Theorem B for option SE. In the terms of Theorem 1, $W^+$ then includes $W_E$, and $f_E+2^{224}/W_E$ stands for $`U\,\mathsf{euf}`$. These changes join the sketch of B above, the second on set C.

Set C needs one more idea. The simulator programs $G$ at its own digests, so Theorem B halts at any *stale* try, one whose first digest has been seen before. That costs $T^22^{2-|d_1|}$, which at C's 240 bits is vacuous from $T=2^{119}$. But nearly every try fails its ground bits and is thrown away, and a repeat among those harms nobody.

**Lemma (stale).** Let $\lambda$ be the least value of $|d_1|+b_1$ over types, and let $\lambda\le256+b_i$ for all rounds and types, as on set C. In the proof of Theorem B, hop (3) holds if all games halt as below, rather than at every stale try. In the last game this halt has probability at most $`2\,\mathsf{prf}+T^22^{3-\lambda}`$, in place of $`2\,\mathsf{prf}+T^22^{2-|d_1|}`$.

*Proof.* For a new release that is to be simulated, draw each try $t$ an answer of its own, independently of all digests. It has uniform ground bits $\tilde g_t$, a uniform link, and a challenge that is plain with the true probability. The $\rho_i$ that the simulator drew first serves as the challenge at the first try of round $i$ that writes zero bits and a plain challenge. A try on a new point of $G$ writes its answer, and a try on an old point reads the table. New points get uniform answers, so the real game keeps its distribution.

Halt if a first-round try $t$ meets an old point whose ground bits are zero, or meets any old point while $\tilde g_t=0$. Halt also if a link written with $\tilde g_t=0$ already stands in a query. Until a halt, a first-round try on an old point fails with either answer. Later tries hold a link that no other query holds, so they are new or repeat the prover's own failed tries. So the challenges are written at unasked points that hold the released $x$. Nothing more is used by hop (3), by Theorem II of the page on the last step, by hop (3) of B1, or by Theorem B's selection of the proofs to extract.

Until a halt, the first-round loop ends at an index $\tau$ fixed by the drawn answers. Beside the real digest key take a *shadow* key. Hash the inputs of tries $t\le\tau$ under it, and test it alike, against the table before the release and against its own tries. Given the past, the inputs and the drawn answers, the two keys have one distribution. So at the first release where either is caught, the shadow is caught at least half the time. Shadow keys are never shown and stand first in their inputs, so at a cost of $\mathsf{prf}$ their digests are uniform and independent.

There are at most $T$ tries and new queries by other parties, and each has zero bits with probability $2^{-b_i}$ whatever the past. Let $Z$ add up $2^{-|d_1|}$, by type, over those in a first round that have zero bits, so that $\mathbf{E}Z\le T2^{-\lambda}$. Shadow try $t$ meets an old point with zero bits with probability at most the current $Z$. If $\tilde g_t=0$, it meets any old point with probability at most $T2^{-|d_1|}$. Each case sums to at most one unit of $T^22^{-\lambda}$, and doubling for the real key makes four. A try writes, under zero bits, a link that stands in a query with probability at most $2^{-b_i}T2^{-256}$, which adds one unit. The total is $4+1\le8$. ∎

## 4. The bounds in figures

The figures come from [these scripts](../../code/systems/flat-parameter-set/README.md). They are for payments with two inputs, one value of $K$, and $2^{10}$ types, each charged the errors of the worst. On sets A, U and C, $-\log_2\varepsilon_i$ is at least 119.5, 125, 119.7, 120.7, 115.6, 116 and 111.5 in the seven rounds. We assume that the block proof meets the $\epsilon$ of Section 1 in all its shapes, as the one round error that F6 asks for. At $K=256$, the proof on one row per level meets $2^{-133}$ on the level lists of [its page](../short-proofs/flat-block-proof.md) and, for the standard signer, [at 16, 80 and 912 slots](../../code/short-proofs/shorter-proofs-priced/flat-bytes/one_row.out), where set C meets $2^{-128}$. Set W keeps its own errors. The figures for privacy and for quantum attackers rest on the sketches above.

### Classical attackers

Each pair gives $\log_2T$ where the bound on Sup, Dbl or Dev reaches 1/2, and then where it reaches $2^{-20}$, rounded down. We compute it for [ideal oracles](../../code/systems/flat-parameter-set/classical_cells.py), and for [the chained oracles of F9](../../code/systems/flat-parameter-set/chained_cells.py) with every finder at time $4T$.

| Set | Hash assumption | Ideal oracles | Chained oracles | Ideal oracles, collisions alone, at 1/2 |
|-|-|-|-|-|
| W | collision | 120.2; 106.4 | 119.2; 104.4 | 120 |
| W with F1, Lemma (budget) and $\omega=61$ | collision | 122.2; 106.9 | 121.1; 104.9 | 122 |
| A with $\omega=60$ | collision | 120.2; 106.9 | 119.2; 104.9 | 120 |
| **A** | collision | 122.1; 106.9 | 121.1; 104.9 | 122 |
| **U** | extended | 121.4; 106.8 | 120.3; 104.9 | 88 |
| U with keyed trees | extended, KT | 121.2; 106.8 | 120.2; 104.9 | 85 |
| U with 36-byte digests | extended | 121.1; 106.7 | 120.1; 104.9 | 80 |
| **C** | extended, KT | 120.4; 106.4 | 119.4; 104.8 | 66 |

Two terms explain most of the table. Near 1/2, on W, A and U, the largest comes from rewinding and is proportional to $`QT/W^*`$. So the 61st byte of a commitment is worth two bits, and that byte is why A is ahead of W. Near $2^{-20}$ the largest is $T/W'$, for collisions of names, which no digest length affects. Quadrupling the finders' time costs one bit in the first term and two in the second. Lemma 5 wins a little back at $2^{-20}$, giving 104.8 on W, 105.3 on A and U, and 105.1 on C.

The last column shows how much the short digests owe to the extended claim. They rest on the hardness of multi-collisions, studied by [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486) and by [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488), who both build succinct arguments on it in place of collision resistance. We take multi-collisions to cost [their generic](../../code/systems/flat-parameter-set/classical_cells.out) $2^{240.9}$ on U ($2^{231.6}$ at 36 bytes), and $2^{227.7}$ to $2^{231.6}$ on C. For comparison, collisions are taken at $2^{240}$ on W's commitments, $2^{244}$ on 61-byte ones and $2^{248}$ on C's proof nodes, and game KT at $2^{246}$. Each of these is a number of steps that succeeds with probability at most 1/2, and the work factor is smaller by $\sqrt2$.

Only C's row uses the late extractor. The others use the basic one, which would give C 119.8 bits. With the late one, A rises to 123.9 and U to 123.2, with collisions on their 64-byte proof nodes at the generic cost.

**Theft, loss and freezing.** For the standard signer, $\mathsf{euf}$ stays a term of the bound. Its seeds have 16 bytes, so $\mathsf{euf}$ cannot be put much below $T2^{-128}$ (Section 9 of [the flat ledger's theorems](flat-ledger-theorems.md)). With $2^{30}$ accounts, $`U\,\mathsf{euf}`$ alone then reaches 1/2 by about 97 bits and $2^{-20}$ by about 78. For our signer we take [its set S0](../signing/hash-signer-many-keys.md) at its ideal value, with $2^{30}$ keys and $2^{64}$ messages for each. Given Assumption R, and without $\mathsf{del}$, the bound on all six events then reaches $2^{-20}$ at 105.9 bits on A, 105.8 on U and 105.6 on C, or 103.9, 103.9 and 103.8 on chained oracles. For $\mathsf{del}$, FIPS 203 puts the failure rate of ML-KEM-768 at $2^{-164.8}$, a heuristic estimate (see [Barbosa et al.](https://eprint.iacr.org/2025/1562)). With $2^{40}$ addresses in all, say, $`UJ\,\mathsf{del}`$ alone reaches 1/2 at 123.8 bits and $2^{-20}$ at 104.8.

S0's own bound reaches 1 at [126.9 bits](../../code/signing/hash-signer-many-keys/counts/levels.out), or at [91](../../code/signing/hash-signer-many-keys/counts/decay.out) with $2^{68}$ messages per key. Reduced to standard games on one key, at their ideal values, it gives 94.9. A fault can make one of our one-time keys sign two digests, as in the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). [We estimate](../../code/signing/hash-signer-many-keys/counts/faults.py) that a forgery then takes a median of $2^{37}$ tries, or $2^{19}$ after three digests, and a better attack may need fewer.

**Privacy.** The bound of Theorem B reaches $2^{-20}$ at 104.7 bits on W, 105.1 on A and U, and 104.9 on C, or 102.8, 103.3 and 103.2 on chained oracles. These figures take a 128-bit tag on memos, and leave out $\mathsf{prf}$, $\mathsf{spr}$ and the other terms for the signer and the KEM. With many memos, our bound on $\mathsf{spr}$ comes first. For the cipher of the flat ledger's prototype and $2^{30}$ memo entries, the part that pays for a forged tag reaches 1/2 at 69.7 bits (Section 9 of [the flat ledger's theorems](flat-ledger-theorems.md)).

### Quantum attackers

Theorem 2 gives a number once we put in ideal values for Col and Clp. Section S20 of the page on set W has four *hash bounds* for this. R is a cautious square-root value for a random function. Y is our bound for a random function, which counts the two stages of the collapsing game separately. M is its counterpart for a sponge on an ideal permutation. M₂ is M with calls counted twice and each stage given the time of both. For Hit we always use the value on a permutation.

The table gives $\log_2q$ where the bound reaches 1/2, $2^{-10}$ and $2^{-20}$ ([script](../../code/systems/flat-parameter-set/quantum_cells.py)), at the load estimated for $2^{38}$ transactions in Section S3 of [the supplement on the clock](../quantum-proofs/quantum-ledger-reductions-segments.md). Clause (b) is shown without $\varepsilon_u$, the term that holds the signer and the KEM, so it is not a figure for theft. For S0 and for the standard signer that term is vacuous at Theorem E's running time.

| Set | Worst of | Clause (a) | Clause (b) | Least value of the bound |
|-|-|-|-|-|
| W | R, Y, M, M₂ | 63.4; 56.0; 44.4 | 63.3; 56.0; 44.3 | $2^{-31}$ |
| A | R, Y, M, M₂ | 63.6; 56.1; 44.4 | 63.6; 56.1; 44.3 | $2^{-32}$ |
| A | Y, M | 63.9; 59.4; 54.2 | 63.8; 59.2; 53.8 | $2^{-35}$ |
| U | Y, M | 63.9; 59.4; 54.0 | 63.8; 59.1; 53.7 | $2^{-35}$ |
| U with keyed trees | Y, M | 63.9; 59.3; 53.8 | 63.8; 59.1; 53.7 | $2^{-34}$ |

Set A gives up nothing to W. Set U, at 40 bytes, stays close to A only if the stages are counted separately. R is vacuous for it, and M₂ passes 1/2 before $2^{30}$ queries. With 36-byte digests, which cost little classically, clause (a) falls to 58.7, 49.8 and 39.1 even on Y and M. Under heavier loads and at smaller probabilities A still matches W, while U falls behind (Section 6 of [the supplement to this page](flat-parameter-set-joins.md)).

The load counts signing, proving and validation. Wallets' scans and mining also run in the reduction's time, and counting them [can lower these figures or make them vacuous](../quantum-proofs/flat-ledger-quantum-variants.md).

## 5. What the bounds rest on, and what is open

Safety on set A rests on the collision assumption, ideal oracles, correct circuits, an unforgeable signer and a correct KEM. Sets U and C add the extended claim, keyed trees add Assumption KT, and Theorem 2 needs small collapsing gaps as well. Privacy adds $\mathsf{prf}$, $\mathsf{spr}$ and the other assumptions of Theorems B and B3. The errors of rounds 1, 6 and 7 come from the random-modulus test. That of W's block proof comes from a bound of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), count (j) in Lemma S16.1 of the page on set W.

F9 narrows the gap between ideal oracles and real code without closing it. Its model of BLAKE2b's cipher is a heuristic, and Lemma 5 is classical. So Theorem 2, B1, V and B2 rest on a heuristic of our own: that each of F9's chains is a random oracle on its whole input, as is the one-block $G'$.

Like [the flat ledger](flat-ledger-theorems.md) (Section 8 there), the format gives up Tachyon's merging and sync service. It also asks everyone who proves or validates to keep the tops. On set A they take about 0.6 MB in year 20, or nine times that if the chain is flooded.

The main open problems are full proofs of Theorems 2 and 3, of the value of Hit on a permutation and of Lemma 4(b), on upgrades under quantum attack. So is a proof that the circuits are correct. [The supplement to this page](flat-parameter-set-joins.md) has three further savings, and its Section 7 treats variants such as light wallets and pins. It also lists the compositions that are open, among them a device that proves and extraction by tags.
