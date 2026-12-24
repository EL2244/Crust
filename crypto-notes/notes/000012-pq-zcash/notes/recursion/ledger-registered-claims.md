# Ledger-registered claims: using someone else's proof without recursion

In [Tachyon](../../01-tachyon.md), a note has a different *nullifier*, the value that marks it as spent, in each *epoch* of blocks. Validators forget old epochs, so a spender must prove that none of the note's earlier nullifiers was ever published. A wallet can leave that work to an untrusted *sync service*. It then has to *absorb* the service's proof into its own, and in such a way that the service cannot recognize its work when the spend appears on chain.

Tachyon does this by recursion. Hash-based proofs can recurse too, but then the wallet's circuit computes the hash that produced the service's challenges. That hash can no longer be modeled as a random oracle, and [extraction becomes an assumption](../../07-recursion.md). Can a wallet rely on someone else's proof without ever verifying it in a circuit?

It can, if the ledger verifies it instead. The service gathers many clients' claims into a Merkle tree and posts an *entry*: the root, with one proof that every claim beneath it is true. Validators check that proof directly, as they would a signature, and add the root to a tree of their own, the *ledger tree*. From then on, being in the ledger tree is as good as having a proof. A wallet absorbs its claim by proving one hidden Merkle path, just as a Zerocash spender shows that a coin exists. A claim can cite earlier claims in the same way, so reasoning of any depth can be built up, one block at a time.

**A small case.** Suppose that there are only eight epochs, and that a note's nullifiers are the leaves of a *GGM tree*, the construction of [Goldreich, Goldwasser and Micali](https://doi.org/10.1145/6490.6503). The note's master key sits at the top, and a pseudorandom function expands each key into its two children.

```
                   master key
                /              \
            [0]                  1
           /    \             /     \
         00      01        [10]      11
        /  \    /  \       /  \     /  \
epoch  0    1  2    3     4    5   6    7
```

Alice has held a note since epoch 0 and wants to spend it in epoch 6, her *cutoff*. She hands the service the two bracketed keys. They generate the nullifiers of epochs 0 to 5, and are no help in computing those of 6 and 7. The service registers the claim that none of the six nullifiers under these two keys was published in its epoch.

To spend, Alice's circuit walks from the master key down to leaf 6, which is 110 in binary. The two keys are the left siblings along that walk, so it meets them on the way. It hashes them into a leaf, proves a path from that leaf up the ledger tree, and outputs the nullifier for epoch 6. The keys and the path stay in the witness, and that nullifier is one that the service cannot compute. With $2^{13}$ epochs in place of eight, a claim about the whole past is at most 13 keys.

**What we prove.** No circuit evaluates the proof system's hash, so we can model it as a random oracle. We also assume a pseudorandom function, a second, collision-resistant hash for the trees of claims, and an underlying interactive proof with round-by-round knowledge and zero knowledge. The three main results hold against both classical and quantum attackers.

- *Extraction at any depth* (Theorem 1). On a fully validated chain, one extractor, which never rewinds, finds a witness for every entry and every spend, and traces each cited claim to the entry that proved it. Its error has no factor for the depth of the citations or for the number of proofs.
- *No double spend* (Theorem 3). With the same error, no two accepted spends have the same master key and creation epoch. It is for the surrounding payment protocol to tie these two values to the note, and to keep others from freezing it (Section G).
- *Unlinkability* (Theorem 4). The nullifiers, and the proof that absorbs the claim, do not tell services or miners which of two notes was spent. Each note must have a claim registered for that cutoff, or be too young to need one. Neither may otherwise expose a nullifier from the cutoff on, whether by handing out keys or by another attempt to spend. Hiding the note and its master key in the rest of the transaction is again the payment protocol's job.

For example, take 256-bit digests and a proof with error $2^{-128}$ per round. The oracle's share of the extraction error then reaches 1 at about $2^{127}$ classical or $2^{62.5}$ quantum queries. In the quantum case, the term for collisions in the second hash can be bounded only heuristically beyond $2^{42.5}$ queries, unless that hash is assumed to resist machines with quantum random-access memory. Honest provers' queries count toward all these figures, and about two million wallet proofs already reach $2^{42.5}$ (Section I).

**What it costs.** The wallet's part becomes very small. Absorbing a claim takes 28 hash calls in its circuit, against 1,845 for a circuit that [verifies a hash-based proof](../zero-knowledge/unlinkable-reproofs.md). With the nullifiers it takes 53, whatever the note's age, and 81 with the path that shows that the note exists.

The time saved is modest, though, because the alternatives are not slow. At 100 transactions per second, a wallet could prove a year's 103 epochs by itself in at most 2,092 calls. For a year-old note, we estimate that registration saves about 0.2 s against that, about 0.15 s against recursion, and under 10 ms against [routed nullifiers](../sets/routed-nullifiers.md), which rearrange history so that the same spend takes 221 calls and posts no claim.

The chain pays for this, since every entry must be kept, and checked by every validator. If a single entry goes unchecked, whoever placed it can spend their notes a second time, with ordinary-looking proofs (Proposition 6). A year-old claim takes the service 2,075 calls. At a proof size that we have measured on other circuits, that is 16.5 kB on chain per claim, and at 100 transactions per second there is room for such claims for only 3% of inputs. Entries of $2^{20}$ calls would serve them all, at an estimated 0.4 to 0.8 kB per claim, though at [50,000 transactions per second](../../goals.md#r32) even these would serve only 0.2%.

Theorem 3 also needs each wallet's own proof, of about 100 kB, to stay on chain unmerged. A merged Tachyon payment leaves [0.77 kB](../../code/shared/tachyon-sizes/) there, by our count. And validators must sort each closed epoch's values into a tree, against which services prove absence.

Privacy has its price too. Tachyon's service [holds no key](../../goals.md#r15), and we give that up to make claims short. A spend hides only among roughly the notes spent at the same cutoff, and the wallet has to remember which keys it has handed out (Section H).

## A. Two hashes and a proof format

Everything rests on keeping two hashes apart. Circuits evaluate a concrete hash $h$, of which we ask only collision resistance. The proof system uses a random oracle $G$, which no circuit evaluates.

### What circuits compute

**The concrete hash.** A *word* is 32 bytes. The function $h(\tau;y_0,y_1,y_2)$ maps a tag $\tau$ and three words to one word, so our trees are ternary. One evaluation inside a circuit is a *hash call*, or just a call. The tags are $(\mathsf{lf},1),\ldots,(\mathsf{lf},7)$ for hashing a claim into a leaf, $(\mathsf{nd},1),\ldots,(\mathsf{nd},30)$ for the nodes above it, and $\mathsf{gap}$ and $(\mathsf{set},1),\ldots,(\mathsf{set},24)$ for the trees of published nullifiers in Section G.

A *collision* is two distinct triples with the same output under one of these tags. All our paths and chains have fixed length, so no proof compares outputs under different tags, and a single tag would do. Since $h$ has no key, we follow [Rogaway](https://eprint.iacr.org/2006/281): a theorem names an explicit collision finder $\mathcal{B}$, and $`\varepsilon_{cr}`$ is the probability that it succeeds.

Our counts take $h$ from [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), where it is one BLAKE3 compression with $y_0$ in the key field and the tag in the counter. The attacker then chooses the chaining value. So we assume *free-start* collision resistance of the compression function, with counter, length and flags fixed, which is a stronger assumption than collision resistance of BLAKE3. Section I counts a variant that needs only the latter, at 66 calls in place of 53.

**The pseudorandom function.** $F(k,m)=(F_0(k,m),F_1(k,m))$ maps a 32-byte key and a message of at most 64 bytes to two words. We use the first 64 output bytes of keyed BLAKE3, so both words together cost one call. Let $`\varepsilon_{prf}`$ bound the advantage in telling $F(k,\cdot)$, for uniform $k$, from a random function with at most $2^{13}$ classical queries. The distinguisher runs in the time of the game, and may query random oracles independent of $F$. Theorems 1 and 3 use only that $F$ is a function.

### The oracle

The oracle is a uniformly random function $G:X\to Y$, where $X$ is the set of strings up to some length and $`Y=\{0,1\}^{\sigma+\kappa}`$. An answer $a$ has two parts: a digest $\mathrm{dig}(a)$, its first $\sigma$ bits, and a challenge $\mathrm{ch}(a)$, its last $\kappa$ bits.

The functions $h$ and $F$, and all our relations, are fixed independently of $G$. An implementation should therefore use for $G$ a function that none of its circuits can evaluate. Building $G$ from the same compression function as $h$, under reserved tags, is a further heuristic. The provers whose timings we quote do build it that way.

### Oracle proofs

We start from an *interactive oracle proof*, in which the prover sends long strings and the verifier reads a few symbols of each. Any public-coin proof with round-by-round knowledge (Definition 1) will do for extraction, and a release also needs one whose view can be sampled without the witness (Section F). The errors enter the theorems as parameters. The letters used for the oracle proof here and in Sections D and F have other meanings in the sections on claims and epochs.

Consensus fixes a finite set of identifiers. Each identifier $\mathsf{id}$ names a relation $`\mathcal{R}_{\mathsf{id}}`$, decidable in polynomial time, and a public-coin proof for it with $r$ rounds. In round $i$ the prover sends a string $f_i$ of $3^{e_i}$ symbols, and receives a challenge $`c_i\in\{0,1\}^{\kappa}`$. At the end, the verifier $V(x,c_1,\ldots,c_r)$ reads symbols, possibly adaptively, and decides whether to accept the statement $x$.

A message sent in the clear is a symbol that is always read, and a last prover message is followed by a challenge that is ignored. To allow *grinding*, a proof of work on the challenge, round $i$ has a set $`T_i\subseteq\{0,1\}^{\kappa}`$, and $V$ rejects if $c_i\notin T_i$. There is no preprocessing: $V$ evaluates the circuit's description itself.

We ask that a prover who has no witness can succeed only by being lucky in some one round.

**Definition 1 (round-by-round knowledge).** The proof has error $`\varepsilon_{\mathsf{id}}`$ if there are sets $`\mathrm{Bad}(x,f_1,c_1,\ldots,f_i)\subseteq\{0,1\}^{\kappa}`$, each of density at most $`\varepsilon_{\mathsf{id}}`$, and an algorithm $E$, with the following property. If $V$ accepts a full transcript, and no $c_i$ lies in the bad set of the prefix before it, then $E(x,\text{transcript})$ is a witness for $x$. We write $\varepsilon$ for the largest error over all identifiers, and so over all batch sizes.

This is a convenient form of the usual round-by-round notion.

**Lemma 1 (the usual round-by-round notion suffices).** A proof with round-by-round knowledge error $\varepsilon$ in the sense of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), Definition 8.5, meets Definition 1 with error $\varepsilon$.

*Proof.* Their definition has a state function that is 0 on the empty transcript, stays 0 under the prover's moves, and forces rejection if it is 0 at the end. If a prefix has state 0 and more than an $\varepsilon$ fraction of challenges move it to 1, then an extractor finds a witness from that prefix.

Let $\mathrm{Bad}$ be the set of challenges that move the prefix from 0 to 1 if that set has density at most $\varepsilon$, and let it be empty otherwise. An accepted transcript has a first challenge that moves the state to 1. If that challenge is not in $\mathrm{Bad}$, the fraction exceeds $\varepsilon$, and the extractor succeeds on its prefix. So $E$ tries all $r$ prefixes and tests the relation. $\square$

### Making the proof non-interactive

We use the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), which commits to each string with a Merkle tree and draws the challenges from a hash chain through the roots. It queries $G$ at four kinds of point, encoded injectively in $X$. Any other point is *malformed*.

Some points contain digests of other points, and we call those digests *pointers*. Each point has a *type*, which says where in a proof it belongs, and each pointer expects a point of one type.

| Point | Its type | Its pointers |
|-|-|-|
| $(\mathsf{init},\mathsf{id},x)$ | $(\mathsf{id},\mathsf{ch},0)$ | none |
| $(\mathsf{leaf},\mathsf{id},i,j,\eta,\phi)$ | $(\mathsf{id},i,0)$ | none |
| $(\mathsf{node},\mathsf{id},i,\ell,y_0,y_1,y_2)$ | $(\mathsf{id},i,\ell)$ | $y_0,y_1,y_2$, of type $(\mathsf{id},i,\ell-1)$ |
| $(\mathsf{chal},\mathsf{id},i,\eta,g,s,\mathsf{rt})$ | $(\mathsf{id},\mathsf{ch},i)$ | $s$, of type $(\mathsf{id},\mathsf{ch},i-1)$, and $\mathsf{rt}$, of type $(\mathsf{id},i,e_i)$ |

Here $i$ is a round, $\phi$ is the symbol at position $j$, $\eta$ is a $\lambda$-bit salt, and $\ell$ is a level from 1 to $e_i$. The grinding counter $g$ is below a fixed bound $\Gamma$. Following a pointer always leads down a tree or back a round, so a walk along pointers never returns to the type at which it began. Binary trees are the case of two pointers per node, and obey the same bounds.

The prover starts the chain at $`s_0=\mathrm{dig}\,G(\mathsf{init},\mathsf{id},x)`$. In round $i$ it commits to $f_i$ by the tree of leaf and node digests, with root $`\mathsf{rt}_i`$, and computes

```math
(s_i,c_i)=G(\mathsf{chal},\mathsf{id},i,\eta_i,g_i,s_{i-1},\mathsf{rt}_i)
```

for the least $g_i$ that gives $c_i\in T_i$. It aborts if there is none. The proof $\pi$ holds the roots, the $\eta_i$ and $g_i$, and the symbol, salt and siblings of each position that $V$ reads. The verifier recomputes the chain and the paths, and runs $V$. A hiding proof uses fresh uniform salts, and other proofs may fix them.

## B. The construction

The construction knows nothing about nullifiers, which return in Section G. A claim is a string of fixed length, and the application says how one claim may follow from others. The tags of Section A suffice for our claims and our 30 levels; longer claims or a deeper tree would extend the ranges of $\mathsf{lf}$ and $\mathsf{nd}$ to match.

Blocks have heights $0,1,\ldots$. An epoch has $B=4096$ blocks, so block $b$ is in epoch $\mathrm{ep}(b)=\lfloor b/B\rfloor$. Besides other data, a block holds entries and *releases*. A release is what a wallet publishes: a statement, with a hiding proof that may rely on registered claims.

### One tree in three layers

The lowest $d_0$ levels of the tree gather claims into an entry, and the service builds them. The next $d_1$ levels gather an epoch's entries, and the top $d_2$ gather the epochs. Validators build those two layers. Section I takes $d_0=10$, $d_1=11$ and $d_2=9$.

**Leaves and nodes.** A claim $z$ and a salt $s$ are encoded injectively as words $`w_1,\ldots,w_{2\mu+1}`$, not all zero, with the same $\mu$ for all claims. Their leaf is $`L(s,z)=y_{\mu}`$, the end of a chain of $\mu$ calls:

```math
y_1=h((\mathsf{lf},1);w_1,w_2,w_3),\qquad y_j=h((\mathsf{lf},j);y_{j-1},w_{2j},w_{2j+1}).
```

The *empty leaf* is the same chain on all-zero words. Leaves are at level 0, and a node at level $\ell\ge 1$ is $h((\mathsf{nd},\ell);\cdot)$ of its three children. An entry's root $\rho$ is at level $d_0$, so an entry has $3^{d_0}$ *slots*, each holding one leaf. We write $`\rho_{\emptyset}`$ for the root when all these leaves are empty.

**The ledger tree.** After block $b$, the ledger tree $U_b$ spans levels $d_0$ to $d_0+d_1+d_2$. It has slots of a second kind, at level $d_0$, each holding the root of a whole entry. These come in groups of $3^{d_1}$, one group per epoch, and each block has its own quota of $q\le 3^{d_1}/B$ of them. The root of entry number $`k<q`$ in block $t\le b$ sits in slot $`q\,(t-B\,\mathrm{ep}(t))+k`$ of the group for $\mathrm{ep}(t)$, and all other slots hold $`\rho_{\emptyset}`$. A root goes into its slot without being hashed again, so one path runs from a claim all the way up. The tree has $3^{d_2}$ groups, and we take the chain to end before it runs out of them.

**Anchors.** An *anchor* is a node at which a path may stop. The anchors of block $b$ are the top root and, for each epoch $m$, the root $R_m(b)$ of its group, at level $d_0+d_1$. The *context* $`\mathsf{ctx}_b`$ holds $b$, the anchors, and application data computed from the blocks up to $b$. Validators compute it for themselves. A statement contains $b$ and the part of the context that its identifier prescribes, and we write $`\mathsf{ctx}_b`$ for that part too.

**Receipts.** In place of a proof of $z$, a wallet holds a *receipt* $o=(s,p)$, which is the salt and a path. For each level from 1 to some $`\ell^{*}`$, the path $p$ gives a position digit and two siblings. $\mathrm{Check}(\mathsf{ctx},z,o)$ hashes $L(s,z)$ up the path, under the tags $`(\mathsf{nd},1),\ldots,(\mathsf{nd},\ell^{*})`$, and accepts if the result is an anchor of level $`\ell^{*}`$ in $\mathsf{ctx}$.

### What is proved and checked

As in proof-carrying data, the application supplies *compliance predicates*, which may evaluate $h$ and $F$. The predicate $\Phi(\mathsf{ctx},z;w,z_1,\ldots,z_J)$ says that a claim $z$ follows from a local witness $w$ and from earlier claims $z_1,\ldots,z_J$, its *children*. The predicate $\Psi(\mathsf{ctx},x';w,z_1,\ldots,z_J)$ says the same of a release's statement $x'$. The number $J\ge 0$ of children is bounded. Wherever a recursive proof would verify a child's proof, our two relations run Check.

- The *entry relation* has the statement $(\rho,\mathsf{ctx})$. For a batch size $M\le 3^{d_0}$, the witness assigns to each of the entry's first $M$ slots either "empty" or a tuple $`(s,z,w,(z_j,o_j)_{j\le J})`$. In each tuple, $\mathrm{Check}(\mathsf{ctx},z_j,o_j)$ accepts for every $j$, and $\Phi$ holds. The leaves of these slots, padded with empty leaves, have the root $\rho$ at level $d_0$.
- The *release relation* has the statement $(x',\mathsf{ctx})$. The witness is $`(w,(z_j,o_j)_{j\le J})`$, where every Check accepts and $\Psi$ holds.

To *register* claims, a service proves the entry relation and posts the entry $(\mathsf{id},\rho,b,\pi)$. The claims can be used once the entry is in a block. To *absorb* one, its holder runs Check and then proves a relation with the receipt in the witness. That is the entry relation if it wants to build a further claim, and the release relation if it wants to post a release $(\mathsf{id},x',b,\pi)$. So that releases look alike, a wallet uses a hiding proof, fresh randomness, a fixed $J$, and a canonical $b$ that is a public function of time.

**Validation.** Entries and releases have disjoint sets of identifiers. The algorithm $\mathrm{Valid}^G$ takes the blocks in order, and applies three rules to block $t$, for a fixed $`\Omega<B`$.

1. Every entry and release has $`b<t`$, and its proof $\pi$ verifies against the context $`\mathsf{ctx}_b`$ that the validator computed.
2. The block holds at most $q$ entries.
3. Every entry has $b\ge t-\Omega$. Its root differs from $`\rho_{\emptyset}`$ and from the roots of all earlier entries in blocks $t-\Omega,\ldots,t$.

The strict inequality in the first rule prevents circular reasoning, since a claim can cite only claims from earlier blocks. The third rule stops an entry from being replayed (Proposition 7). Validation queries each point of $G$ only once, and we write $q_V$ for the number of points that it queries.

## C. What security means

**Extraction.** We want more than a witness for each proof separately. The witnesses should fit together into one argument, in which every cited claim has itself been proved.

An adversary $\mathcal{A}^G$ outputs a chain and a list of *openings* $(b,z,o)$, which are receipts that it shows outside any proof, at heights $b$ of that chain. All honest provers count as part of $\mathcal{A}$, and $Q$ bounds the queries of $\mathcal{A}$ and of validation together. The extractor sees the output and the database $D$ of oracle queries and answers, and never rewinds. For a quantum adversary, the game runs $\mathcal{A}$ and validation against the compressed oracle of Section D, which they cannot tell from $G$, and $D$ is measured at the end. For every entry, the extractor must mark each slot as empty or fill it with a pair $(s,z)$, so that their leaves hash to the entry's root. It must then produce a *derivation*, which is a graph of the following kind.

- There is a vertex for every non-empty slot of every entry, labeled $(b,z,w)$ with that slot's claim $z$, and for every release, labeled $(b,x',w)$.
- Each vertex has $J$ ordered edges to slot vertices of entries in blocks at most $b$. Its predicate, $\Phi$ or $\Psi$, holds on $`\mathsf{ctx}_b`$, its label and the claims of those children.
- Each opening for which $`\mathrm{Check}(\mathsf{ctx}_b,z,o)`$ accepts is mapped to a slot vertex with claim $z$, in a block at most $b$.

The adversary wins the *extraction game* if the chain is valid and the extractor fails to produce a derivation. The game uses no property of consensus, so it covers any fork that a validator checks in full.

**The simulation variant.** An argument about privacy replaces honest releases by simulated ones, and we would like extraction to survive that. In this variant, $\mathcal{A}$ may ask the simulator of Lemma 7(a) for proofs of arbitrary release statements. A release gets no vertex if its $`(\mathsf{id},x',\mathsf{ctx}_b)`$ was asked for. The points that the simulator queries or programs count toward $Q$, and appear in $D$.

**Hiding.** For witness indistinguishability, an adversary outputs a statement with two valid witnesses, and receives a proof made from one of them. Let $`\varepsilon_{wi}`$ bound its advantage in telling which. For zero knowledge, it submits up to $n$ statements with valid witnesses, and receives either real proofs or simulated ones. Let $`\varepsilon_{zk}`$ bound its advantage in telling these apart.

## D. All witnesses from one database

An extractor for hash-based proofs reads the prover's strings out of the list of oracle queries, by following pointers. Two things can go wrong. Two queries might have the same digest, so that a pointer is ambiguous, or some challenge might be bad for the transcript before it. Both are properties of the list as a whole, and neither mentions any particular proof. So we bound their probability once, and get the witnesses of all the proofs on the chain together. The argument follows [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), whose Lemmas 8.13 and 5.7 are the models for our Lemmas 3 and 4.

### Reading a transcript

A *database* $D$ is a partial function from $X$ to $Y$, and we call its pairs *records*. It has a collision, written $\mathrm{Col}(D)$, if two records of one type have equal digests. Otherwise, a pointer of type $\tau$ with value $y$ *resolves* to the record of type $\tau$ with digest $y$, if there is one.

Let $\xi$ be a challenge point of round $i$, which need not be in $D$. We define the transcript that leads up to it,

```math
\mathrm{Read}_D(\xi)=(x,f_1,c_1,\ldots,f_i),
```

in two steps. First follow the pointers $s$ back to an $\mathsf{init}$ record. This gives $x$, the challenges $`c_1,\ldots,c_{i-1}`$ and the roots $`\mathsf{rt}_1,\ldots,\mathsf{rt}_i`$. If one of these pointers does not resolve, $`\mathrm{Read}_D(\xi)`$ is undefined. Then, to find symbol $j$ of a string, follow pointers down from its root along the digits of $j$. If they all resolve and the leaf record names position $j$, take its symbol. Otherwise take a fixed default symbol.

Let $\mathcal{P}$ be the set of databases in which something has gone wrong: either $\mathrm{Col}(D)$ holds, or some challenge record $(\xi,a)\in D$ has $`\mathrm{Read}_D(\xi)`$ defined and $`\mathrm{ch}(a)\in\mathrm{Bad}(\mathrm{Read}_D(\xi))`$. The empty database is not in $\mathcal{P}$.

**Lemma 2 (reading).** Let $D\notin\mathcal{P}$ contain every query and answer of an accepting verification of $(\mathsf{id},x,\pi)$, with challenge points $\xi_1,\ldots,\xi_r$. Then $E$, applied to $`\mathrm{Read}_D(\xi_r)`$ and $c_r$, gives a witness for $x$.

*Proof.* The pointer $s$ of $\xi_i$ resolves to $`\xi_{i-1}`$, and that of $\xi_1$ to $(\mathsf{init},\mathsf{id},x)$, because these records are in $D$ with the right type and digest, and there is no collision. So each $`\mathrm{Read}_D(\xi_i)`$ is defined, carries $x$ and the verifier's challenges, and is the round-$`i`$ prefix of $`\mathrm{Read}_D(\xi_r)`$.

For an opened position, the node and leaf records of its path are in $D$. The walk from the root resolves to them one by one, and so reads the opened symbol. By induction over its reads, $V$ behaves on the strings of $`\mathrm{Read}_D(\xi_r)`$ as it did in the verification, and accepts. No $c_i$ is in the bad set of its prefix, so Definition 1 applies. $\square$

A new record can change matters in only two ways. Its own challenge may be bad. Or its digest may equal a value that is already in the database, which makes a collision or lets a dangling pointer resolve, and so perhaps changes a string after the fact. The next lemma bounds moves both into $\mathcal{P}$ and out of it, because a quantum query can erase a record as well as add one.

**Lemma 3 (one new record).** Let $`\xi\notin\mathrm{dom}\,D`$, let $a$ be uniform in $Y$, and let $`D'=D\cup\{(\xi,a)\}`$. The probability that exactly one of $D$ and $D'$ lies in $\mathcal{P}$ is at most $\varepsilon+3|D|/2^{\sigma}$.

*Proof.* If $\xi$ is malformed, or $\mathrm{Col}(D)$ holds, membership does not change. Otherwise let $\tau$ be the type of $\xi$. Let $H$ contain the digests of the records of type $\tau$ in $D$, and the values of the pointers of type $\tau$ in $D$. A record of type $\tau$ has no pointer of that type, so each record contributes at most three values, and $\Pr[\mathrm{dig}(a)\in H]\le 3|D|/2^{\sigma}$.

Suppose that $\mathrm{dig}(a)\notin H$. Then $D'$ has no collision, and no pointer in $D$ resolves to the new record. A walk from an old record therefore reads the same transcript in $D$ and in $D'$. So $D\in\mathcal{P}$ implies $D'\in\mathcal{P}$, and if $D\notin\mathcal{P}$, only the new record can be bad. The walk from $\xi$ never looks up type $\tau$, so $`\mathrm{Read}_{D'}(\xi)=\mathrm{Read}_D(\xi)`$, which does not depend on $a$. Hence $\mathrm{ch}(a)$ falls in its bad set with probability at most $\varepsilon$. $\square$

### Quantum queries

Queries in superposition cannot simply be written down. [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* gives us a database all the same, by keeping the oracle's table in superposition, in a basis where untouched points look blank.

Let $N=|Y|$, and give each point of $X$ a quantum register, its *cell*, with basis $`Y\cup\{\bot\}`$. Let $|+\rangle$ be the uniform superposition over $Y$. The *purified* oracle starts every cell at $|+\rangle$. A query at $\xi$ applies an operator $U$ that XORs the value of cell $\xi$ into the output register, and does nothing on $\bot$. To the adversary this is exactly a uniformly random $G$.

Now put $v=|+\rangle-|\bot\rangle$ and $`C=1-vv^{*}`$. Since $\Vert v\Vert^2=2$, the operator $C$ is a reflection, and it swaps $|+\rangle$ and $|\bot\rangle$. Conjugating by $C$ on every cell leaves the adversary's view unchanged. In this *compressed* picture, cells start at $\bot$, and a query applies $CUC$ to cell $\xi$. After $j$ queries, at most $j$ cells differ from $\bot$. The database $D$ is the result of measuring all the cells at the end.

Classically, each query adds a little to the probability that $D\in\mathcal{P}$. Here it adds a little to the amplitude, and so the bound is quadratic in the number of queries.

**Lemma 4 (from one record to $Q$ quantum queries).** Let $\mathcal{P}$ be any set of databases that excludes the empty one. Suppose that for every $D$ with $`|D|<Q`$ and every $`\xi\notin\mathrm{dom}\,D`$, adding a uniform answer at $\xi$ changes membership in $\mathcal{P}$ with probability at most $I$. Then after $Q$ quantum queries, $\Pr[D\in\mathcal{P}]\le 8Q^2I$.

Chiesa, Manohar and Spooner obtain the better constant 6. The constant 8 has a short proof.

*Proof.* Defer all measurements. Let $\Pi$ project onto $\mathcal{P}$, let $O$ be the query operator, and let $\psi_j$ be the state after $j$ queries. The adversary's unitaries commute with $\Pi$, so

```math
\Vert\Pi\psi_j\Vert\le\Vert\Pi\psi_{j-1}\Vert+\omega,
```

where $\omega$ is the norm of $\Pi O(1-\Pi)$ on databases of size below $Q$. Since $\Pi\psi_0=0$, it is enough to show that $\omega\le 2\sqrt{2I}$.

Both $O$ and $\Pi$ are direct sums over pairs $(\xi,D_0)$, where $\xi$ is the queried point and $D_0$ is the content of the other cells. Fix one summand. Let $S\subseteq Y$ be the values of cell $\xi$ that put the database on the other side of $\mathcal{P}$ from $D_0$, so that $|S|\le IN$, and let $\Pi_S$ project the cell onto $S$. The operator to be bounded is $\Pi_SCUC(1-\Pi_S)$ if $D_0\notin\mathcal{P}$. Otherwise it is the adjoint of this, since $U$ is self-adjoint.

The vector $\Pi_Sv=\Pi_S|+\rangle$ has norm at most $\sqrt{I}$, so $`\Vert\Pi_Svv^{*}\Vert\le\sqrt{2I}`$. That limits what each $C$ can move into $S$. Take a unit vector $\varphi$ with $\Pi_S\varphi=0$. Then $`\Vert\Pi_SC\varphi\Vert=\Vert\Pi_Svv^{*}\varphi\Vert\le\sqrt{2I}`$. Since $U$ commutes with $\Pi_S$, the vector $\chi=UC\varphi$ also has $\Vert\Pi_S\chi\Vert\le\sqrt{2I}$. Finally,

```math
\Vert\Pi_SC\chi\Vert\le\Vert\Pi_S\chi\Vert+\Vert\Pi_Svv^{*}\chi\Vert\le 2\sqrt{2I}.\qquad\square
```

Lemma 2 also needs the verifier's own queries to appear in the measured database. They almost always do, by Lemma 2.6 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270).

**Lemma 5 (the last queries are recorded).** If the last $q_V$ queries are classical and at distinct points, then $D$ contains all of them, with their answers, except with probability $2q_V/N$.

*Proof.* In the purified picture, cells have no $\bot$ part, so after a classical query at $\xi$ with measured answer $a$, the cell is $|a\rangle$. Later queries do not touch it. In the compressed picture it is $C|a\rangle$, and $|\langle a|C|a\rangle|^2=(1-1/N)^2\ge 1-2/N$. Take a union bound. $\square$

## E. Extraction at any depth

Section D gives every entry a witness, and with it the tree of claims beneath the entry's root. It remains to connect the witnesses. A receipt is a path down from an anchor, and the extractor knows the whole tree below that anchor. So either the path follows the tree to a registered claim, or the place where it departs is a collision.

Write $W_b$ for this whole tree. It is $U_b$ with the tree from each entry's witness attached under its root, and the empty tree under each $`\rho_{\emptyset}`$. Every leaf, empty or not, carries its chain of $\mu$ calls.

**Lemma 6 (paths).** Suppose that each entry in the blocks up to $b$ has a witness for the entry relation, and that $`\mathrm{Check}(\mathsf{ctx}_b,z,(s,p))`$ accepts. Then either $(s,z)$ is the content of a non-empty slot of one of these entries, or an input of $h$ in Check collides with an input of $h$ in $W_b$, under the same tag.

*Proof.* The anchor is the value of a node of $W_b$ at level $`\ell^{*}`$. Walk down from it. Suppose that at level $\ell\ge 1$ the path's value equals that of a node of $W_b$. Both are outputs under the tag $(\mathsf{nd},\ell)$, so their input triples are equal or collide. If they are equal, the path's value at level $\ell-1$ equals that of the child named by the path's digit.

At level 0, then, $L(s,z)$ equals a leaf of $W_b$. Walk back along the two chains of $\mu$ calls. At step $j$ both use the tag $(\mathsf{lf},j)$, and again the triples are equal or collide. If none collide, all the words are equal. They are not all zero, so the slot is not empty, and equal words give equal $(s,z)$. $\square$

**Theorem 1 (extraction at any depth).** Let the oracle proofs have round-by-round knowledge error $\varepsilon$, and let $\mathcal{A}$ and validation make at most $Q$ queries together, of which validation makes $q_V$. There are an extractor and a collision finder $\mathcal{B}$, with success probability $`\varepsilon_{cr}`$, such that $\mathcal{A}$ wins the extraction game with probability at most

(a) $`Q\varepsilon+1.5Q^2/2^{\sigma}+\varepsilon_{cr}`$, if $\mathcal{A}$ is classical;

(b) $`8Q^2(\varepsilon+3Q/2^{\sigma})+2q_V/2^{\sigma}+\varepsilon_{cr}`$, if $\mathcal{A}$ is quantum, with classical output;

(c) the bound in (a), in the simulation variant, if $\mathcal{A}$ is classical.

The derivation is finite and acyclic. The finder $\mathcal{B}$ runs $\mathcal{A}$ once while simulating the oracle, validates the chain, runs $E$ once per entry and release, and walks the extracted paths. Its *time* is that of $\mathcal{A}$, validation and extraction, plus order $Q^2$ in (b). Its *evaluations of* $h$ are those of $\mathcal{A}$, of validation and of $E$, plus one per call in the extracted witnesses and the openings. Simulating the oracle makes none.

*Proof.* The extractor applies the procedure of Lemma 2 to every entry and release, and builds the trees $W_b$. It sends each extracted child $(z_j,o_j)$, and each opening, to the slot that the walk of Lemma 6 reaches. The finder $\mathcal{B}$ does the same, and outputs a collision if a walk finds one.

Suppose that the chain is valid, that $D\notin\mathcal{P}$, that $D$ holds all of validation's queries and answers, and that no walk finds a collision. By Lemma 2, every entry and release has a witness. Its statement contains the true $`\mathsf{ctx}_b`$, since validation computed that. By Lemma 6, each child and each accepted opening reaches a slot with the same claim, in a block at most $b$. The predicates hold because they are part of the relations.

An edge goes from a vertex in block $t$ to one in a block at most $`b<t`$, so there is no cycle, even if claims repeat. Each entry is extracted once, so all parents of a slot see the same label. We therefore have a derivation, and it remains to bound the probability that the conditions on $D$ fail.

(a) Sample $G$ lazily, so that $D$ lists all queries and answers. If the final $D$ is in $\mathcal{P}$, then for some $j$ the $j$-th new record moved it there. Given the history, that record's answer is uniform, so Lemma 3 bounds the probability by

```math
\sum_{j\le Q}\left(\varepsilon+\frac{3(j-1)}{2^{\sigma}}\right)\le Q\varepsilon+\frac{1.5Q^2}{2^{\sigma}}.
```

(b) Run $\mathcal{A}$ and then validation against the compressed oracle, and apply Lemmas 3, 4 and 5. Now $\mathcal{B}$ is quantum. It stores the cells sparsely, which takes quantum memory for $Q$ records and time of order $Q^2$, as in [Zhandry](https://eprint.iacr.org/2018/276) and in [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270).

(c) The simulator's challenges may well be bad, so we show that no proof of another statement can use them. Mark the programmed records, and let $\mathcal{P}'$ be $\mathcal{P}$ with badness tested only on unmarked records. The simulator programs only undefined points, and draws their digests uniformly at that moment. So by the proof of Lemma 3, a marked record moves $D$ into $\mathcal{P}'$ with probability at most $3|D|/2^{\sigma}$, and an unmarked record does so with the same bound as before.

If there is no collision, the chain behind a marked record resolves to the simulator's own records, and ends at the $\mathsf{init}$ point of a simulated statement. The challenge points of an accepted proof for any other $(\mathsf{id},x)$ lead to a different $\mathsf{init}$ point. So they are unmarked, and Lemma 2 goes through. Entries are never simulated, so Lemma 6 is unaffected. $\square$

### Why depth is free

An extractor for recursive proofs finds a child's proof inside its parent's witness, and must then extract again. Here every proof is on the chain from the start, and all are read from the same database. The number of proofs enters the bound only through $Q$ and the resources of $\mathcal{B}$.

The theorem sits close to two impossibility results. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for computations that query the oracle. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) rule out succinct incrementally verifiable computation in that model under mild extra conditions, for example for zero-knowledge proofs of knowledge when collision-resistant hashes exist. Neither applies, since our circuits never query $G$ and our validators check every proof. A nearer relative is [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html)'s *signed* random oracle, which signs its answers so that a circuit can check them without asking it. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially no security in that model. Here the ledger's check plays the part of the signature.

One might want to merge the releases, to save space, and check only the entries directly. This is why the game has openings. Suppose that releases are proved or merged by another system, which does not evaluate $G$ in a circuit. Theorem 1 still says that any efficiently produced witness for the release relation opens only claims that have a derivation. Obtaining that witness from a merged proof is then the other system's task.

## F. Releases hide their claims

A released proof should be [unlinkable to the proofs that it was made from](../../goals.md#r18). That is easy here, because the service's proof never enters the release. Only the claim and its receipt do, and they are part of the witness.

**Theorem 2 (hiding of releases).** Let an adversary choose $(x',\mathsf{ctx})$ and two witnesses for the release relation, with claims and receipts made by any parties, with any randomness. Its advantage in telling which witness a release was made from is at most $`\varepsilon_{wi}\le 2\varepsilon_{zk}`$.

*Proof.* Receipts enter the release only as part of the witness, and the relation does not depend on $G$. So this is the witness-indistinguishability game itself. Both proofs are within $`\varepsilon_{zk}`$ of the simulated one. $\square$

A release shows only $(\mathsf{id},x',b)$ and the time at which it appears. So a service cannot mark a client's proof with an unusual root, or an entry of its own. What $x'$ and the timing reveal is the subject of Sections G and H.

### The simulator

It remains to bound $`\varepsilon_{zk}`$ for our proof format. The verifier's *view* of the interactive proof consists of the challenges, each uniform in its $T_i$, and the symbols that it reads. We assume that the view can be sampled without the witness. The compiled proof adds two things to it. The digests of unread leaves look uniform to anyone who cannot guess their salts. And each challenge is the answer at a freshly salted point, which the simulator can program because nobody is likely to have asked about it.

Grinding needs a little care, since the counter $g_i$ tells everyone that the earlier attempts failed. Call the $\Gamma$ challenge points that differ only in $g$ a *slice*, and call an answer a *success* if its challenge lies in $T_i$.

The simulator samples a view, hashes the symbols in it with fresh salts, and takes uniform digests for all other leaves. It computes the trees and $s_0$ by queries. For round $i$ it draws $\eta_i$, and a *table* of $\Gamma$ uniform answers for the slice, conditioned on containing a success. It takes $g_i$ to be the first success, and replaces that answer's challenge by the view's $c_i$. This matches the real prover, because the first successful challenge in such a table is uniform in $T_i$ and independent of the rest.

Against a classical adversary, the simulator returns $\bot$ if any point of the slice is already defined, and otherwise programs the points with $g\le g_i$. Against a quantum adversary it overwrites the whole slice, and may read the answers above $g_i$ from a private oracle.

**Lemma 7 (zero knowledge).** Suppose that the view can be sampled from $x$ within statistical distance $\varepsilon_0$. Let $\alpha$ bound the probability that some round has no success among $\Gamma$ uniform challenges, and put $`\varepsilon_{hv}=\varepsilon_0+\alpha`$. Let $n_p$ be the number of leaf positions $(\mathsf{id},i,j)$. Let there be at most $n$ proofs and $Q$ queries in all, including the provers' and the simulator's points with $g\le g_i$.

(a) For classical adversaries,

```math
\varepsilon_{zk}\le n\left(\varepsilon_{hv}+\frac{(r+1)Q}{2^{\lambda}}\right).
```

(b) For adversaries that make quantum queries to $G$ and classical requests for proofs,

```math
\varepsilon_{zk}\le n\varepsilon_{hv}+\frac{3}{2}nr\sqrt{\frac{Q}{2^{\lambda}}}+2Q\sqrt{\frac{n}{2^{\lambda}}}+\frac{n^2n_p}{2^{\lambda}}.
```

*Proof.* (a) Replace the $n$ proofs one at a time, in three steps. Programming does not affect the validity of witnesses, since the relations do not depend on $G$.

First, draw the tables in advance and program them. This changes nothing unless a point of a slice was already defined, which has probability at most $Q/2^{\lambda}$ per round because $\eta_i$ is fresh. Condition the tables on containing a success, at a cost of $\alpha$. The strings $f_i$ and the set of positions read are now independent of $G$.

Second, replace the digests of unread leaves by uniform values. This changes nothing unless some other query, earlier or later, is a leaf point with the position and salt of an unread leaf. After the change these salts are independent of everything else, and a query names only one round and position, so this has probability at most $Q/2^{\lambda}$.

Third, the proof now depends on the witness only through the view, which we replace at a cost of $\varepsilon_0$.

(b) We take the same three steps, for all the proofs at once.

*Step 1: the challenges.* On challenge points, regard $G$ as a random function from pairs $(\eta,(\mathsf{id},i,s,\mathsf{rt}))$ to whole tables in $Y^{\Gamma}$. One query to $G$ takes one query to this function: place the output register at component $g$, and at the other components place uniform superpositions, which XOR leaves unchanged. Overwrite each slice with a uniform table just after $\eta_i$ is drawn. A prover reads the table with one query, so the number of queries does not depend on $g_i$, and is at most $Q$.

These are $nr$ reprogrammings at uniform $\eta$, and by Proposition 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) they cost the second term. Conditioning the tables on success costs $n\alpha$. The strings of a proof, and the positions read, are now fixed before it hashes anything.

*Step 2: the unread leaves.* At the start, draw a salt $`\eta_{k,\mathsf{id},i,j}`$ for each request number $k\le n$ and each position $(\mathsf{id},i,j)$. It is used if that leaf is unread, while leaves that are read draw their own. This changes no distribution. Condition on the $n$ salts of each position being distinct, at a cost of at most $n^2n_p/2^{\lambda}$.

Let $S$ be the set of points $`(\mathsf{leaf},\mathsf{id},i,j,\eta_{k,\mathsf{id},i,j},\phi)`$, over all indices and all symbols $\phi$. Let $\zeta$ list the values of $G$ on $S$, indexed by $(k,\mathsf{id},i,j,\phi)$, and let $G'$ be $G$ resampled on $S$. Consider the algorithm that, given $\zeta$ and an oracle $O$, runs the adversary and the provers. It takes the digests of unread leaves from $\zeta$, and everything else from $O$ and the tables, so it needs none of the salts drawn at the start.

With $O=G$, this algorithm plays the conditioned game. With $O=G'$, it plays the game in which unread leaves have uniform digests, because the pair $(\zeta,G')$ is uniform and independent of $S$, and each $(k,\mathsf{id},i,j)$ is looked up at most once. A fixed point lies in $S$ with probability at most $n/2^{\lambda}$, and therefore so does the measured input of a random query to $G'$. By the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3), the two games differ by at most $2Q\sqrt{n/2^{\lambda}}$.

*Step 3: the views.* Each proof now depends on its witness only through the view. Replacing the views costs $n\varepsilon_0$. $\square$

These bounds depend on the number of queries. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) give one similar to (a), in their Lemma 2.20. For statistical hiding, [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) use salts of twice the digest length (their Lemma 3.4).

To see how long our salts must be, take $n=2^{40}$ proofs, with $r+1\le 2^6$ and $n_p\le 2^{30}$. With $\lambda=256$, the oracle's term in (a) is at most $Q\cdot 2^{-210}$. [We compute](../../code/recursion/ledger-registered-claims/counts.py) that the oracle's terms in (b) sum to about $2^{-43}$ at $Q=2^{64}$, and are vacuous from $Q=2^{107}$. For the same $2^{-43}$ at $2^{128}$ quantum queries, take $\lambda=384$.

The term $n\varepsilon_0$ stays within $2^{-43}$ only if $\varepsilon_0\le 2^{-83}$. Aborts are easily made negligible: if $\Gamma$ is $2^8$ times the largest expected number of attempts, then $\alpha\le re^{-256}$.

The lemma takes the provers' randomness to be uniform. If each proof expands it from a fresh seed, a hybrid over the proofs adds $n\varepsilon'$, where $\varepsilon'$ bounds the advantage in telling one expansion from uniform. For a 32-byte seed and a quantum adversary of time $t_A$, the generic value of $\varepsilon'$ is $t_A^2/2^{256}$. By the same script, the term is then $2^{-88}$ at $t_A=2^{64}$, and reaches 1 at $2^{108}$. So at $2^{128}$ the seed, and the state of the function that expands it, must grow with the salts. A 48-byte seed gives $2^{-88}$ again.

The simulator programs the oracle, so it is not available if a circuit verifies the release.

Theorem 1 and Lemma 7 are about the format of Section A. [The prover whose timings we quote](../short-proofs/blake3-leaf-proof.md) has another format, with its own bound for extraction (Theorem 2 there). We sketch what carries over to it. The two results on hiding ask little of the format. Theorem 2 needs only $`\varepsilon_{wi}`$, which Section G of that page bounds under its conditions on the prover's randomness. Theorem 4 needs some simulator that sees only the statement. That prover's simulator holds a simulation trapdoor as advice, assuming that one exists, and programs nothing, so $`\varepsilon_{zk}`$ is that page's bound on witness indistinguishability over all attempts at proving, with its term for seeded randomness. That term and $`\varepsilon_{prf}`$ must hold against distinguishers that are given the trapdoor.

The trapdoor also weakens extraction. Lemma 6 and the inductions in Theorems 1 and 3 hold for any format. But the oracle's terms, and with them the figures of Section I, give way to those of Theorem 2 of that page. And since the circuit accepts the trapdoor in place of a witness, there is a further term for finding it, which is a free-start preimage of the compression function. Our proof of Theorem 1(c) does not apply to this simulator. Theorem 5(c) of that page gives a weaker form, under its own conditions, for classical attackers and for simulated proofs of statements with a known witness.

## G. Claims that a note is unspent

We now choose the claims, and the predicates $\Phi$ and $\Psi$, so that a release is a spend. Two checks share the work of stopping a second spend. Validators remember the last few epochs and look there for a repeated nullifier, and a registered claim vouches for the epochs before the cutoff.

### Nullifiers and covers

Write an epoch $`i<2^{13}`$ as bits $`i_1\ldots i_{13}`$, most significant first. A node $v$ of the GGM tree is a string of 1 to 13 bits, and its *interval* is the set of epochs with prefix $v$.

All that we need of a note is its *occurrence*, the pair $(\mathsf{mk},c)$ of its master key and its creation epoch. For a bit $\theta$, the keys in the occurrence's tree are

```math
k_{\theta}=F_{\theta}(\mathsf{mk},(\mathsf{root},c)),\qquad k_{v\theta}=F_{\theta}(k_v,\mathsf{node}),
```

and its nullifier for epoch $i$ is the leaf $`\mathsf{nf}_i=k_{i_1\ldots i_{13}}`$. Putting $c$ in the first call costs nothing, and gives a fresh tree to a master key that is used again in another epoch.

The *cover* of a range of epochs $[a,u)$ consists of the left siblings on the walk to leaf $u$, leaving out any that lie wholly before $a$. Precisely, for $`a<u`$, call a position $`\ell\in\{1,\ldots,13\}`$ *live* for $(a,u)$ if $`u_{\ell}=1`$ and the interval of $`u_1\ldots u_{\ell-1}0`$ meets $[a,u)$. Then $K=\mathrm{Cov}(\mathsf{mk},c,a,u)$ is the list of 13 words with $`K_{\ell}=k_{u_1\ldots u_{\ell-1}0}`$ in live positions, and zero elsewhere.

In the tree of eight epochs, the cover of $[4,6)$ is just the key at node 10. The cover of $[3,6)$ needs the key at node 0 as well, and so also gives away epochs 0 to 2. A cover can reach back before $a$, but it never reaches the cutoff $u$.

A service sees only 13 words, and cannot check that they come from one tree. So we define its two operations for any words $K$.

- *Evaluation* computes the value for one epoch. For $`i<u`$, let $\ell(i,u)$ be the first position at which their bits differ, so that $i$ has a 0 there and $u$ has a 1. Then $\mathrm{val}(K,u,i)$ is obtained from $`K_{\ell(i,u)}`$ by applying $`F_{i_j}(\cdot,\mathsf{node})`$ for $j=\ell(i,u)+1,\ldots,13$.
- *Restriction* gives the words for an earlier cutoff $u'$, where $`a<u'<u`$. It keeps the keys above the point $\ell^{\circ}=\ell(u',u)$ at which the two walks part, and then walks down to $u'$, collecting left siblings. That is, $K'=\mathrm{Res}(K,a,u,u')$ has $`K'_{\ell}=K_{\ell}`$ for $`\ell<\ell^{\circ}`$, and $`K'_{\ell^{\circ}}=0`$. Let $`y_{\ell^{\circ}}=K_{\ell^{\circ}}`$ and, for $\ell>\ell^{\circ}$, let $`y_{\ell}=F_{u'_{\ell}}(y_{\ell-1},\mathsf{node})`$. Then $`K'_{\ell}=F_0(y_{\ell-1},\mathsf{node})`$ if $\ell$ is live for $(a,u')$, and zero otherwise.

For example, restricting Alice's cover to cutoff 5 keeps the key at node 0, and replaces the key at node 10 by its left child.

**Lemma 8 (covers).** Let $`a<u`$, and in (ii) and (iii) let $`a<u'<u`$.

(i) If $K=\mathrm{Cov}(\mathsf{mk},c,a,u)$ and $i\in[a,u)$, then $`\mathrm{val}(K,u,i)=\mathsf{nf}_i`$.

(ii) For any $K$, if $K'=\mathrm{Res}(K,a,u,u')$ and $i\in[a,u')$, then $\mathrm{val}(K',u',i)=\mathrm{val}(K,u,i)$.

(iii) The restriction of the cover of $[a,u)$ is the cover of $[a,u')$.

(iv) Every node in a cover with cutoff $u$ has its interval inside $[0,u)$.

*Proof.* (i) With $\ell=\ell(i,u)$, the string $`u_1\ldots u_{\ell-1}0`$ is a prefix of $i$. So the position is live, and the descent follows the definition of $`\mathsf{nf}_i`$.

(ii) Let $\ell=\ell(i,u')$. This position is live for $(a,u')$, and it is not $\ell^{\circ}$, since $`u'_{\ell^{\circ}}=0`$. If $`\ell<\ell^{\circ}`$, then $\ell(i,u)=\ell$ and $`K'_{\ell}=K_{\ell}`$. If $\ell>\ell^{\circ}$, then $\ell(i,u)=\ell^{\circ}$, and the descent from $`K_{\ell^{\circ}}`$ along $i$ passes $`y_{\ell-1}`$ and then $`F_0(y_{\ell-1},\mathsf{node})=K'_{\ell}`$.

(iii) For $`\ell<\ell^{\circ}`$, the two walks have the same left sibling, if any. Its interval lies below $u'$, so it is live for both ranges or for neither. Position $\ell^{\circ}$ is live for $(a,u)$ because its interval contains $u'$, so the $`y_{\ell}`$ are the true keys on the walk to $u'$.

(iv) When $`u_{\ell}=1`$, every epoch with prefix $`u_1\ldots u_{\ell-1}0`$ is below $u$. $\square$

### What the service proves

To show that a value was never published in an epoch, the service exhibits its two neighbors in that epoch's sorted list.

**Epoch trees.** Let $N_i$ be the set of all values published in the blocks of epoch $i$, read as integers. Sort $`N_i\cup\{0,2^{256}-1\}`$ as $`x_0<x_1<\ldots`$. The *epoch tree* has a leaf $`h(\mathsf{gap};x_j,x_{j+1},0)`$ for each adjacent pair, padding leaves $h(\mathsf{gap};0,0,0)$, node tags $(\mathsf{set},\ell)$ and root $S_i$. Its depth $d_S$ is fixed, and consensus caps the values in a block at $(3^{d_S}-1)/B$ so that all the leaves fit.

Validators have $\Delta$ blocks in which to build the tree, so $`\mathsf{ctx}_b`$ contains $S_i$ for all $`i<\mathrm{ep}(b-\Delta)`$. An *absence witness* for $y$ in epoch $i$ is a pair $(x,x^{+})$ with $`x<y<x^{+}`$, and a path of length $d_S$ from $h(\mathsf{gap};x,x^{+},0)$ to $S_i$.

**Claims.** A claim is $z=(K,a,u)$ with $`a<u<2^{13}`$. It is *true* on a chain if $\mathrm{val}(K,u,i)\notin N_i$ for all $i\in[a,u)$. Its leaf hashes the salt $s$, one nonzero word for $(a,u)$, and $`K_1,\ldots,K_{13}`$, which makes 15 words and 7 calls. The predicate $\Phi$ requires $`a<u\le\mathrm{ep}(b-\Delta)`$, so that every epoch below the cutoff has its tree, and then allows two cases.

- A *base claim* has no child. Its witness is an absence witness for $\mathrm{val}(K,u,i)$ in each epoch $i\in[a,u)$.
- An *extension* has one child, the older claim $(\mathrm{Res}(K,a,u,u'),a,u')$ with $`a<u'<u`$. It needs absence witnesses only for $i\in[u',u)$.

### What the wallet proves

**Releases.** A spend made late in one epoch may be mined in the next, so it publishes the nullifiers of $\nu$ consecutive epochs, for a fixed $`\nu\in\{1,2,3\}`$. The statement is $`x'=(u,y_0,\ldots,y_{\nu-1},x_{\mathrm{host}})`$ with $u+\nu\le 2^{13}$, where $`x_{\mathrm{host}}`$ is the rest of the transaction's public data. The witness holds $(\mathsf{mk},c)$, and $\Psi$ requires three things.

1. The values are right: $`y_j=\mathsf{nf}_{u+j}`$ for each $j$, and $c\le\mathrm{ep}(b)$.
2. Either $c\ge u$ and there is no child, or there is a child $(\mathrm{Cov}(\mathsf{mk},c,a,u),a,u)$ with $`a\le c<u`$.
3. The *payment predicate* holds. This stands for everything else that the payment protocol checks.

One circuit serves young notes and old, since a hidden bit can switch off the final equality of the path. A second hidden bit chooses between two anchors, $`R_{\mathrm{ep}(b)}(b)`$ and $`R_{\mathrm{ep}(b)-1}(b)`$. So the claim must have been registered in the epoch of block $b$ or the one before, and its path has only $d_0+d_1$ levels.

**The window rule.** Validators accept a release in epoch $m$ only if $u\le m\le u+\nu-1$. They take its values one at a time. Each must differ from all values published before it in epochs $m-\nu+1,\ldots,m$, which we call the *window*, and it then joins $N_m$.

With $\nu=2$, a release whose cutoff is the current epoch [survives one epoch boundary](../../goals.md#r25). With $\nu=1$, no note from an earlier epoch can be spent in an epoch's first $\Delta$ blocks.

**The payment protocol's part.** The theorems below speak of occurrences, and the payment predicate must tie these to notes. It must show that a note commitment that determines $\mathsf{mk}$ was published in epoch $c$ exactly. Showing that it was published *by* epoch $c$ would allow one spend for each choice of $c$. Two commitments with the same epoch and master key are one occurrence, so only one of them can be spent.

The natural way to show this is membership in $N_c$. Nullifiers and padding values must then be impossible to open as commitments. And since $S_c$ does not exist before block $(c+1)B+\Delta$, younger notes need another accumulator, and the payment protocol must hide which of the two a spend uses.

Published values can also block a note. Suppose that someone else publishes $`\mathsf{nf}_i`$ in an epoch $i\ge c$. From then on the window rule rejects every release of the occurrence with a cutoff up to $i$, and no true claim serves a later cutoff, so the note is frozen. A pending release shows such values before their epochs close, and so does a cover that is handed out before epoch $u$ begins. The payment protocol must therefore keep commitments and padding values from being set to a chosen word. It must also be hard to find another occurrence that has a given value among its nullifiers. Pseudorandomness of $F$ does not imply this, since the attacker chooses the key. Our theorems do not cover freezing.

### No double spend

Whatever its cutoff, a spend mined in epoch $m$ puts $`\mathsf{nf}_m`$ into $N_m$. A second spend must either repeat that value while validators still remember it, or cite a claim that it is absent.

**Theorem 3 (no double spend).** Let the finder $\mathcal{B}$ also compare each extracted absence witness with the true epoch tree. On a valid chain, every claim in the derivation is true, and no two releases have the same extracted $(\mathsf{mk},c)$, except with the probability in Theorem 1(a) for a classical adversary, or in Theorem 1(b) for a quantum one.

*Proof.* As in Lemma 6, the path of an absence witness ends in a leaf of the epoch tree with an equal triple, or else $\mathcal{B}$ finds a collision under one tag. The leaf is not padding, since $`x<x^{+}`$. So outside the failure events, $(x,x^{+})$ is an adjacent pair and $y\notin N_i$. That set is final, since $`i<\mathrm{ep}(b)`$. Now use induction on block height. A base claim is true directly. For an extension, the child is true, Lemma 8(ii) carries over the epochs in $[a,u')$, and the rest have absence witnesses.

Suppose that releases with the same $(\mathsf{mk},c)$ and cutoffs $u$ and $u'$ are accepted in that order, in epochs $m\le m'$. The first publishes $`\mathsf{nf}_m`$ in epoch $m$, since $u\le m\le u+\nu-1$, and it has $c\le m$.

If $`m<u'`$, then $`c<u'`$, so the second release has a true child with $`a'\le c\le m<u'`$. By Lemma 8(i), $`\mathsf{nf}_m\notin N_m`$, a contradiction. If $m\ge u'$, then $m\le m'\le u'+\nu-1$, so the second release also publishes $`\mathsf{nf}_m`$. Since $m\ge u'\ge m'-\nu+1$, the first copy is inside the window, and the second release is rejected. $\square$

If a release has several inputs at one cutoff, the proof applies to each pair of inputs. Two inputs of one release with the same $(\mathsf{mk},c)$ both publish $`\mathsf{nf}_u`$, and taking the values one at a time catches the second.

### Unlinkability

A service that holds a cover knows some keys to the left of the walk to leaf $u$. The spend shows leaf $u$ and those just after it, which hang from keys that the service never saw. The following game makes this precise. It leaves out the payment predicate and $`x_{\mathrm{host}}`$.

The adversary names a cutoff $`u^{*}`$ and two different *targets* $(j_0,c_0)$ and $(j_1,c_1)$, with $`j_0,j_1\in\{0,1\}`$. The challenger draws uniform master keys $`\mathsf{mk}_0,\mathsf{mk}_1`$ and a bit $\beta$, and a pair $(j,c)$ stands for the occurrence $`(\mathsf{mk}_j,c)`$. Equal values of $j$ model a sender who makes a master key repeat, which is a sender's only power here. Besides $G$, the adversary has three oracles. It calls them classically, with $`c<2^{13}`$, and gets at most $n$ proofs in all.

- $\mathrm{Deleg}(j,c,a,u)$ returns $`\mathrm{Cov}(\mathsf{mk}_j,c,a,u)`$, as a wallet would to a service. It refuses if $(j,c)$ is a target and $`u>u^{*}`$.
- $\mathrm{Rel}(j,c,\mathsf{ctx},u,a,o)$ returns a release's statement and proof, if the witness is valid. It refuses if $(j,c)$ is a target and $`u>u^{*}-\nu`$.
- $\mathrm{Chal}(\mathsf{ctx},a_0,o_0,a_1,o_1)$ refuses unless both targets have valid witnesses at cutoff $`u^{*}`$, in which case we call them *eligible*. Its first answer is the release of target $\beta$, its second is that of target $1-\beta$, and it then stops.

The adversary chooses each $\mathsf{ctx}$ freely, so it plays all the services and miners at once.

**Theorem 4 (unlinkability).** The probabilities that the adversary outputs 1 when $\beta=0$ and when $\beta=1$ differ by at most $`2\varepsilon_{zk}+100\varepsilon_{prf}`$. This holds for classical and for quantum adversaries, with the matching $`\varepsilon_{zk}`$ and $`\varepsilon_{prf}`$. If the targets and the cutoff are chosen adaptively, the second term grows by a factor of at most $2^{27}$.

*Proof.* Fix $\beta$, and simulate all the proofs, at a cost of $`\varepsilon_{zk}`$. The challenger now uses $`\mathsf{mk}_j`$ only in $`F(\mathsf{mk}_j,(\mathsf{root},c))`$. Replace both of these functions by random ones, at a cost of $`2\varepsilon_{prf}`$. Different pairs $(j,c)$ now have independent trees.

Call $`u^{*},\ldots,u^{*}+\nu-1`$ the *challenge leaves*, and let $A$ be the set of their ancestors at depths 1 to 12. These leaves lie in at most two sibling pairs, so $|A|\le 24$. For a target, the answers of Deleg and Rel and all validity checks use only covers with cutoffs up to $`u^{*}`$, and leaves below $`u^{*}`$. By Lemma 8(iv), these nodes have intervals inside $`[0,u^{*})`$, so none is in $A$ or is a challenge leaf.

In both target trees, take the nodes of $A$ in order of depth. Each has a uniform key once its parent's output is uniform, and that key is used on one input of $F$ and nowhere else. So we can replace the output by uniform words, at a cost of $`48\varepsilon_{prf}`$ in all.

Now the $2\nu$ challenge leaves are independent uniform words, and appear only in the answers of Chal. Refusals do not depend on $\beta$, and a simulated proof depends only on its statement. So this game does not depend on $\beta$, and it is within $`\varepsilon_{zk}+50\varepsilon_{prf}`$ of each real game. The reductions work for quantum adversaries too, since they never rewind, evaluate $F$ only on classical inputs, and pass on the queries to $G$ outside the programmed slices.

In the adaptive game, the targets and the cutoff are named at the first call of Chal, which we may assume is made, and the output is set to 0 if earlier calls broke the rules for them. Simulate the proofs and replace the two functions as before. Then take the $2^{14}$ pairs $(j,c)$ one at a time, and in each step let Chal show fresh uniform words in place of that pair's challenge leaves, if the pair is a target. A step changes nothing in runs where the pair is not a target. Split the other runs over the $2^{13}$ values of $`u^{*}`$. For each value, consider the adversary that names it and this target in advance, and outputs 0 as soon as the run is inconsistent with them. In both games, it has exactly that part of the event "output 1". For this adversary, the games before and after the step are each within $`24\varepsilon_{prf}`$ of one game, in which the nodes of $A$ in this tree have uniform outputs, and so its challenge leaves are uniform. The last game does not depend on $\beta$, so the factor on $`\varepsilon_{prf}`$ is $2(2+48\cdot 2^{27})\le 100\cdot 2^{27}$. $\square$

The factor on $`\varepsilon_{prf}`$ [costs](../../code/recursion/ledger-registered-claims/counts.py) 6.6 bits, or 33.6 with adaptive targets. Suppose that $`\varepsilon_{prf}`$ has its generic value for an adversary of time $t_A$, which is $t_A/2^{256}$ classically and $t_A^2/2^{256}$ quantumly. Then the term reaches 1 at times $2^{249}$ and $2^{124.7}$, or at $2^{222}$ and $2^{111}$ with adaptive targets.

The game has two master keys and one challenge, and a ledger has many of each. Let there be $n_k$ honest master keys, and let the adversary's calls name at most $n_o$ occurrences. Let it choose any number of challenges adaptively, each with its own targets and cutoff, with one bit $\beta$ for all and no occurrence in two of them. Number the occurrences by their first call, and take them one at a time in place of the pairs. The same proof then gives $`2\varepsilon_{zk}+(2n_k+96\cdot 2^{13}n_o)\varepsilon_{prf}`$, with no factor for the number of challenges. For $n_k\le n_o=2^{40}$ the factor costs 59.6 bits, and the term reaches 1 at times $2^{196}$ and $2^{98}$.

A real payment protocol has two more steps to prove, once the proofs are simulated: that its master keys are pseudorandom, even given the note commitments that determine them, and that $`x_{\mathrm{host}}`$ hides the note.

Two simple attacks on our construction show why Deleg must stop at the cutoff, and why the first call includes $c$.

**Proposition 5 (two conditions are needed).** Let $\gamma$ be the probability that two independent keys give the same nullifier at $`u^{*}`$. The game can be won with advantage $1-\gamma$ (i) if Deleg answers for one target at cutoff $`u^{*}+1`$, and also (ii) if the first call ignores $c$.

*Proof.* Take the targets $(0,0)$ and $(1,0)$, and $`u^{*}=0`$. Both are eligible with no child. In case (i), $\mathrm{Deleg}(0,0,0,1)$ returns $`\mathsf{nf}_0`$ of target 0. In case (ii), $\mathrm{Deleg}(0,3,3,4)$ is an honest request for a later occurrence of key 0. It returns the node with interval $[0,4)$, which yields the same value. Compare this value with the first answer of Chal. $\square$

By (i), once a wallet extends a note's claim to a later cutoff, the service can tell whether any spend at the earlier cutoff was of that note. Attack (ii) uses a cover that reaches back before $a$. An exact cover of $[a,u)$, or a wallet that remembers its spent keys, would stop this request too.

### Every entry must be checked

A release never shows which entry it relies on. That is its privacy, and it is also why one false entry can do its damage unseen.

**Proposition 6 (an unchecked entry is fatal).** Suppose that validation skips the proof of one entry. Whoever places that entry can spend up to $3^{d_0}$ of their already spent occurrences again, if these were created before the epoch of the next block, using only honest release proofs, whenever the new nullifiers are not in the window.

*Proof.* Let the entry be in block $t$, and let $u=\mathrm{ep}(t+1)$. For each occurrence with $`c<u`$, put the leaf of the claim $(\mathrm{Cov}(\mathsf{mk},c,c,u),c,u)$ under the entry's root. Take a release at cutoff $u$ with $b=t$, to be mined in epoch $u$. It has $c\le\mathrm{ep}(t)$, and the entry's root lies under the anchor $`R_{\mathrm{ep}(t)}(t)`$. So its witness is valid, and its honest proof verifies. If the occurrence's last release had cutoff at most $u-\nu$, then no earlier release of it published any of the new values. $\square$

The second spend can also be hidden. If the occurrence's earlier releases had cutoffs at most $u-\nu$, the oracle Rel allows them. So by Theorem 4, the new spend looks like that of any eligible occurrence that meets the game's conditions, though showing the cover would expose the earlier spends.

One false entry can serve later epochs too, by holding leaves with later cutoffs $u'$. A release's anchors reach only the current and the previous epoch, but an extension can still cite the entry after that. So once epoch $u'$ closes without $`\mathsf{nf}_{u'}`$, a valid extension carries such a leaf into a fresh entry, with cutoff $u'+1$. An occurrence can thus be spent many times, though Theorem 4 hides only the latest of those spends.

A validator that joins late is therefore covered by Theorem 1 only if it verifies every past entry. It might instead trust history, or check one recursive proof of all the entries, which puts $G$ back in a circuit. Both lie outside the theorem. Proposition 6 does not rule out some other way of compressing the checks.

Last, we check that an honest service can register its claims, and that nobody can use up the slots by replaying old entries.

**Proposition 7 (completeness and replay).** (i) An entry accepted once is not accepted again with the same $(\rho,b)$.

(ii) Let $`a<u<2^{13}`$ and $u\le\mathrm{ep}(b-\Delta)$, and let $`\mathsf{nf}_i\notin N_i\cup\{0,2^{256}-1\}`$ for all $i\in[a,u)$. Then the cover's base claim satisfies $\Phi$ at $`\mathsf{ctx}_b`$. Take an entry $(\mathsf{id},\rho,b,\pi)$ that holds this claim and verifies, and any $t$ with $`b<t\le b+\Omega`$. Whatever blocks $b+1,\ldots,t-1$ hold, either the producer of block $t$ can include the entry, or $\rho$ is already in the ledger tree.

*Proof.* (i) Both blocks would lie in $(b,b+\Omega]$, so the third validation rule finds the first copy and rejects the second.

(ii) By Lemma 8(i), the claim's values are the $`\mathsf{nf}_i`$. Each lies strictly between two adjacent elements of the sorted list, and by the cap that pair is a leaf. Block $t$ has its own $q$ slots. As its first entry, ours fails only if $\rho$ was posted before, or equals $`\rho_{\emptyset}`$, which fills the slots of block $t$ in $`U_{t-1}`$. $\square$

Part (ii) is about base claims whose proof was completed, and does not treat extensions, releases or the prover's abort. Fresh entries with a single claim are cheap to make, so slots must still be rationed, by fees and by each block's producer. Services cannot share an entry unless one prover sees all their keys.

## H. Wallet rules and remaining leaks

Theorem 4 compares two notes that meet its conditions. How many notes do, and what must a wallet do to stay among them? Here we look informally at what our design still leaks, taking $\nu=2$.

**The crowd.** A spend at cutoff $u$ hides among the occurrences that are eligible at its anchors, were never delegated past $u$, and have no release, mined or not, at a cutoff above $u-2$, apart from one at $u$ itself. Two spends hide each other only if both occurrences are eligible at the anchors of both. In practice this *crowd* consists of the notes spent at the same cutoff, abandoned notes, and decoys, each of which costs as many bytes on chain as a real claim. Notes created in epoch $u$ or later count only if the payment protocol hides its choice of accumulator. An entry's proof need not be hiding, so it may show cover keys to everyone, who can then rule notes out just as the service can.

**Switching to a new cutoff.** Claims for cutoff $u$ can appear only after block $uB+\Delta$. If wallets switch to it at once, the crowd restarts from nothing, and a miner who admits just one entry with one leaf narrows the spend of an old note to that leaf.

A delay helps. Fix $\delta>\Delta$ and let everyone use the cutoff $u=\mathrm{ep}(b-\delta)$, so that claims gather for $\delta-\Delta$ blocks before their first use. A release stays valid until epoch $u+1$ ends, at least $B-\delta$ blocks after $b$. Taking $\delta=B/2$, or 1.8 days, costs no calls or bytes. It does halve a release's shortest lifetime, and one made in the first half of an epoch survives no boundary. A delay of a whole epoch needs $\nu=3$.

But a wallet that has handed out the cover for cutoff $u+1$ must wait for the switch, or the service will recognize $`\mathsf{nf}_u`$. Registering early thus ties up a note for as much as 1.8 days, mainly for the good of others. The incentive is against it, so we cannot promise a crowd of any size.

**The wallet must remember.** To keep to the conditions of Theorem 4, a wallet must know which covers it has handed out and which spends it has released. A clone, rollback or restore that forgets can let the service recognize its spend on chain. So this wallet's files are [more than a cache](../../goals.md#r39).

**Expired releases leak.** A release at cutoff $u$ that expires unmined has still shown $`\mathsf{nf}_u`$ and $`\mathsf{nf}_{u+1}`$. A retry at cutoff $u+1$ repeats the second value. From cutoff $u+2$ on, the wallet's cover yields that value, because $\Psi$ demands a single range that starts at $a\le c\le u+1$. So the service links its client to the expired release. Theorem 4 still covers a retry from $u+2$ on, but only if its payment data are fresh. A new proof under [the same signed data](../../goals.md#r7) and [transaction id](../../goals.md#r9) is linked to the old one.

It would not be enough to delegate a second range that starts at $u+2$, because covers reach back. That range's cover still yields $`\mathsf{nf}_{u+1}`$ at 50% of cutoffs if it is one epoch long, and at 99% if it is 103 epochs long. Exact covers of several ranges might work, for more calls and one claim per range, and we leave that open.

**Smaller leaks.** The service sees $a$, which bounds the note's age from above. It can link two requests for one occurrence, and sees when they stop. An entry's identifier may show the ages of its claims (Section I), and the timing of a release may point to the registration that it waited for. A reorganization of the chain that drops an entry shows which pending releases needed it, and one across an epoch boundary changes $c$ for an unconfirmed note. A wallet that registers its own claims needs a hiding entry proof and a hiding leaf, which Theorem 4 does not cover.

**Against Tachyon's goals.** The largest concessions are that the service [holds keys](../../goals.md#r15), and that every proof stays on chain. The latter works against [aggregation](../../goals.md#r26), [stripping](../../goals.md#r27), [pruning](../../goals.md#r30) and [keeping little data on chain](../../goals.md#r35). Besides, a note's history is hard to [split among services](../../goals.md#r23), since each one that extends a claim needs all of $K$. Validators [have an accumulator to build](../../goals.md#r33) after each epoch, where Tachyon lets [anyone build the evidence as the epoch runs](../../goals.md#r24). And our privacy is computational and has the leaks above, which strains the goals of [hiding a note's age](../../goals.md#r17) and of [privacy against later readers of the chain](../../goals.md#r19).

## I. Costs and concrete bounds

We count hash calls with [two small scripts](../../code/recursion/ledger-registered-claims/README.md), leaving out comparisons and selections. Times and proof sizes are carried over from our provers' runs on other circuits. A transaction has two inputs and publishes nine values, and the load is 100 transactions per second unless we say 50,000. With blocks of 75 s, a year has 103 epochs.

**Depths.** Our $2^{13}$ epochs last 79.7 years, and fit under $d_2=9$ levels. A base claim costs at least 27 calls, so an entry of $2^{20}$ calls holds fewer than $3^{10}$ claims, and we take $d_0=10$. With $d_1=11$, a block has room for $q=43$ entries. An epoch has $2.8\cdot 10^8$ values, which needs $d_S=18$, and that depth caps the load at 140 transactions per second. At 50,000 per second we need $d_S=24$.

### The wallet

| Step, for $\nu=2$ | Calls | Running total |
|-|-|-|
| Hash the claim into a leaf | 7 | 7 |
| Follow its path to an epoch's anchor | 21 | 28 |
| Walk to leaf $u$, which gives the cover and $`\mathsf{nf}_u`$ | 13 | 41 |
| Reach leaf $u+1$ | at most 12 | 53 |
| Follow the note's path, through $S_c$ and a tree of depth 9 over the $S_i$ | 28 | 81 |

Deriving $\mathsf{mk}$ is extra. Leaf $u+1$ costs one call for each trailing 1 of $u$, so circuits chosen by the public cutoff would average 42 calls in place of 53.

[Our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), with error $2^{-148}$ per round, takes 205 ms for 1,983 steps of a Merkle path, and has room for 1,755 calls that need more wiring. At those average rates, we estimate 6 ms for 53 calls, and 8 to 10 ms for 81. These are shares of a larger proof, whose time grows in steps.

A receipt has 1.4 kB. The wallet gets its lowest 10 levels from the service. To avoid showing which entry it wants, it computes the rest from both epochs' whole lists of roots, a download of up to 5.6 MB each.

### Three ways to do without entries

The figures below are for a year-old note. Each alternative's count covers a different part of the spend, so each stands beside our count for that part.

| Alternative | What is counted | Calls | Ours | The alternative's time |
|-|-|-|-|-|
| [Hash recursion](../zero-knowledge/unlinkable-reproofs.md) (Appendix G there) | Absorbing one 99 kB proof, with a path of 20 calls | 1,845 | 28 | 0.15 s |
| Local proving | The nullifiers, and 103 absence witnesses of 125 kB in all | at most 2,092 | 53 | 0.22 s, estimated |
| [Routed nullifiers](../sets/routed-nullifiers.md) | Nullifiers, absence, the note's path and key derivation | 221 | 81, plus key derivation | 9 to 13 ms added to a proof |

We gain 0.15 s per input against recursion, and 0.21 s against local proving. The better argument for registration is that it avoids the drawbacks of both. Recursion has to assume extraction. Local proving keeps Theorem 1, with no entries at all, and the server that supplies its witnesses sees only nullifiers that our service could compute. But its cost is linear in the age to which notes are padded. Routed nullifiers come much closer, for ages up to 2.45 years, and post nothing per claim. At their measured rate, the 140 calls that we save take 6 to 8 ms.

### The service

An absence witness costs 19 calls. A base claim for a year takes 103 of them, at most 110 calls to expand the keys, and 8 for its leaf and its share of the entry's tree, which makes 2,075. That is about 0.1 s at the rate per call of the first proof in the next table, and a service under recursion would prove the same lookups.

An extension by one epoch costs two leaves, one path, one absence witness, a share of the tree and up to 12 expansions, or 55 to 67 calls. This takes the older claim's epoch anchor as a public input, and a path to the top root costs 9 more. A claim serves only one cutoff, so keeping a note ready to spend takes 103 extensions per year. That is 5,665 to 6,901 calls, and each extension needs a new key from the wallet.

These counts wire the expansions for a public range $(a,u)$, the same for a whole entry. One circuit can also take claims of different ages. It is wired for the oldest start $a_0$ that it allows, checks that $a\ge a_0$, and switches off the lookups for epochs before $a$. The value for an epoch $i\ge a$ comes from a live position, so the expansion finds it as before. This adds no calls, but every claim then pays for the oldest age, which is 2,075 calls if that is a year. The identifier then shows only the oldest age allowed, and a hiding entry proof with hiding leaves would keep the ages of these base claims from everyone but the service. A service also stores 0.9 TB of values per year, or 2.3 TB with the trees' nodes.

### The chain

A block has 15,000 inputs and only 43 entries, so what matters is how many claims fit in an entry. The table takes all claims to be a year old.

| Calls in an entry | Proof | Prover | Verifier | Claims | On chain per claim | Inputs served |
|-|-|-|-|-|-|-|
| 24,801 | 182 kB | 1.2 s, up to 1.1 GB | 15 ms | 11 | 16.5 kB | 3% |
| $2^{17}$ | 2.1 MB | 0.6 s, 1.3 GB | 11 to 19 ms | 63 | 33 kB | 18% |
| $2^{20}$, estimated | 200 to 400 kB | about 50 s, up to 46 GB | 0.65 s | 505 | 0.4 to 0.8 kB | all |

The first proof was measured with [our BLAKE3 prover](../short-proofs/blake3-leaf-proof.md), and the second with [our wide batch prover](verifier-trace-batch-prover.md). That one trades bytes for speed. Its prover's figures include the witness phase, and its verifier's time leaves out a final accumulator check of under 2 ms. The third row multiplies the first one's times and memory by 42, and assumes that the proof's size grows only slowly. On that estimate, 30 entries serve a block, for 6 to 12 MB and 19 core-seconds of verification. Any extensions for held notes need room in the same slots.

At 50,000 transactions per second, where a year-old claim takes 2,693 calls, even these entries serve only 0.2% of inputs with such claims, or 18% if every claim is for a single epoch.

The releases cost far more space than the entries. Theorem 3 needs validators to check each one directly. At about 100 kB and 2.8 ms for the wallet proof above, we estimate 750 MB and 21 core-seconds per block. If releases are merged, only the guarantee for openings in Section E remains. Safety against double spends is then unproved, and Lemma 7 does not apply.

Validators must also build the epoch tree. None of its leaves is final until the epoch closes, so the work comes in a burst: a sort of 8.8 GB and $4.1\cdot 10^8$ hashes. At [10.6 million keys per core-second](../../code/sets/routed-nullifiers/native/tile_build.out) for the sort, measured in memory, and [13 ns per hash](../zero-knowledge/hiding-binary-iop.md), we estimate 31 core-seconds, or 15,800 at 50,000 transactions per second. A lag of $\Delta=64$ blocks allows 4,800 s. A reorganization across the boundary repeats the work.

### What Theorem 1 guarantees

We evaluate the bounds for our [two profiles](../../conventions.md#security-bounds) of proof. The table gives the number of queries $Q$ at which the oracle's terms, that is, all but $`\varepsilon_{cr}`$, reach 1.

| Profile | Round error $\varepsilon$ | Digest bits $\sigma$ | Classical | Quantum |
|-|-|-|-|-|
| P1 | $2^{-128}$ | 256 | $2^{127.1}$ | $2^{62.5}$ |
| P2 | $2^{-256}$ | 384 | $2^{191.7}$ | $2^{126.1}$ |

Two things qualify the last column. First, $Q$ includes the honest provers' queries, and the bound charges them as quantum although they are classical. A single wallet proof makes roughly 3.0 million; hence $2^{41}$ of them exhaust the quantum bound at P1. The services' proofs also count. Scaling the first row of the table of entries by 42, [we estimate](../../code/recursion/ledger-registered-claims/counts.py) 160 million queries for an entry of $2^{20}$ calls. At 100 transactions per second, the wallets and 30 such entries per block exhaust the bound in about 560 years, and the wallets alone in 680. At 50,000 the bound lasts 1.4 years. We leave open whether classical queries can be charged less. The compressed oracle of [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) for mixed classical and quantum queries may be the tool for it.

Second, there is $`\varepsilon_{cr}`$. The generic quantum collision search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) takes about $2^{85}$ evaluations of our $h$, whose output has 32 bytes. Raising $\sigma$ lengthens only the digests of $G$, so for P2, in either column, $h$ must be widened to 48 bytes as well, as in the last variant below. The search then takes $2^{128}$.

Our quantum finder $\mathcal{B}$ spends time of order $Q^2$ just on simulating the oracle. So assuming that a collision takes as long to find as in the generic search says nothing about $`\varepsilon_{cr}`$ beyond $Q=2^{42.5}$, or $2^{64}$ with the wider $h$, and $2^{21}$ wallet proofs already pass the first. The simulation never evaluates $h$, so it is natural to charge $\mathcal{B}$ only for its evaluations of $h$. Without quantum random-access memory, the last column describes the whole bound only under that heuristic.

Such memory changes this at P1. Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md#with-qram) simulates the oracle with a hash table, at about $2^{22}$ gates per query for points of 826 bits, and that page prices a hash call at $2^{15}$ gates. [We compute](../../code/recursion/ledger-registered-claims/counts.py) that at $Q=2^{62.5}$ the simulation takes the time of about $2^{70}$ calls, well short of $2^{85}$. The longest point sets the cost of every query, at most in proportion to its length. Points of $2^{21}$ bits, which would hold the roots of all $2^{13}$ epochs, raise the time to $2^{78}$ calls.

This route needs a table of about $2^{79}$ qubits at 826 bits, and an assumption on $h$ against machines with such memory. It also adds an error term, which is below $2^{-10}$ at the parameters of that lemma, or below $2^{-64}$ for three times the gates. At P2 a query takes over $2^{24}$ gates. At the same price for a call, the limit moves from $2^{64}$ to $2^{118.7}$, short of $2^{126.1}$.

### Two variants

**The standard hash mode.** To assume only that BLAKE3 itself resists collisions, make the trees binary, and hash each node, claim and gap as one ordinary message, of 64, 480 and 64 bytes. The proofs of Lemma 6 and Theorem 3 go through with two children, and with one comparison of messages in place of the leaf's chain. Now $d_0=15$, $d_1=18$ and $d_S=29$. The wallet pays $25+8+33=66$ calls for the nullifiers, leaf and path, against 53, or 109 with the note's path, against 81. A year-old claim costs 3,209 calls, against 2,075, so a block needs 47 entries of $2^{20}$ calls, and has room for $q=64$.

**Longer words.** Profile P2 needs $h$ to have 48 bytes of output. Let words have 48 bytes, and let $h(\tau;y_0,y_1,y_2)$ be BLAKE2b-384 of the first 128 bytes of the triple, with the last 16 in the salt field and $\tau$ in the personalization field. That is one compression, and we assume collision resistance when the attacker also chooses the salt. Let $F(k,m)$ be BLAKE2b-512 of $k\Vert m$, again one compression, so keys and nullifiers keep their 32 bytes. A gap pads such values with zeros that leave them unchanged as integers, and a leaf packs its 480 bytes into ten words and a zero word, which take $\mu=5$ calls. Note commitments must determine $\mathsf{mk}$, so they need 48 bytes as well, and an epoch tree that holds them ends its sorted list at $2^{384}-1$.

Lemma 6 and Theorems 1 and 3 use only that $h$ maps three words to one and that these encodings are injective, so their proofs hold as they stand. The figures for Theorem 4 depend on the keys, and do not change, so the quantum ones stay below the $2^{128}$ at which P2 aims. Lemma 7 needs the longer salts and seeds of Section F.

The wallet pays 25 calls for the walks, 5 for the leaf and 21 for the path, which makes 51. In Section 6.1 of [our hiding proof system](../zero-knowledge/hiding-binary-iop.md), a prototype sized for P2 takes about 420 microseconds for each call of BLAKE2b, so we estimate 22 ms. A receipt grows to 2.1 kB. [A wallet proof sized for P2](../short-proofs/blake3-leaf-proof.md) has 288 kB, which makes 2.2 GB of releases per block in place of 750 MB.

## J. What Lean checks

[The Lean proofs](../../lean/recursion/ledger-registered-claims/README.md) cover Theorems 1(a), 1(b) and 3 in two halves. The first is probabilistic: every proof that validation accepts has a witness in the database, except with the oracle's share of the error. The second is deterministic: given those witnesses, there is a derivation and no second spend, unless an input of $h$ on an extracted path collides with one in the tree that the path claims to follow. Handing the witnesses from the first half to the second, and the running times of the extractor and the finder, are argued on paper.

| Result | Theorems | What is proved |
|-|-|-|
| Lemma 2 | `IOP.reading` | The statement, for any family of oracle proofs that meets Definition 1, compiled as in Section A |
| Lemma 3 | `Format.flip`, `IOP.format`, `bad_walk` | The bound, for any typed points with at most three pointers, none of their own type, and bad sets that depend on the records reached. The points of Section A, with the set $\mathcal{P}$ of Section D, are an instance |
| Lemma 4 | `instability_bound`, `instability_bound_prog`, `view_eq` | The bound for every state that $Q$ queries can reach, and for an adversary written as a list of steps that each end in a query. Such an adversary has the same view of the compressed oracle as of a random function |
| Lemma 5 | `Alg.recorded` | The bound, for any measured output that names $q_V$ queries with their answers and can occur only if $G$ gives those answers |
| Theorem 1(a) and (b), the oracle's terms | `IOP.extraction_classical`, `IOP.extraction_quantum` | With all but $Q\varepsilon+1.5Q^2/2^{\sigma}$, or $8Q^2(\varepsilon+3Q/2^{\sigma})+2q_V/N$, the extractor finds a witness for every accepted proof. Here $N=2^{\sigma+\kappa}$, as in Lemma 5, which Theorem 1(b) rounds down to $2^{\sigma}$ |
| Lemma 6 | `Ledger.paths` | The statement, with ternary trees, chained leaves, empty slots, anchors at any level and collisions under one tag |
| Theorem 1, from witnesses to a derivation | `Ledger.derivation` | Given a witness for every entry, whose children pass Check at anchors over strictly earlier entries, and no collision on their paths, every non-empty slot has a derivation, and so has every opening that passes Check without a collision |
| Lemma 8 | `val_Cov`, `val_Res`, `Res_Cov`, `mem_Cov` | All four parts, at any depth |
| Theorem 3, from a derivation | `absent`, `derived_true`, `double_spend` | In a tree whose leaves are gaps of the published set, an absence witness shows absence or a collision. Without such collisions every derived claim is true, and if two releases of one occurrence are published in turn and meet conditions 1 and 2 of $\Psi$, each in an epoch from its cutoff $u$ to $u+\nu-1$, the first no earlier than the creation epoch, and the second one's child, if any, is derived, then the second repeats a value of the first inside its window |

Lemmas 1 and 7, Theorems 1(c), 2 and 4, and Propositions 5 to 7 are proved on paper.

## K. Related work

Posting something that validators check, and later proving hidden membership, is the pattern that [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) use in Zerocash. [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) trace it to the electronic cash of Sander and Ta-Shma (CRYPTO 1999), in which a payer proves that its coin lies on a hidden path of a public Merkle tree. In Zexe, [Bowe et al.](https://eprint.iacr.org/2018/962) extend the pattern from coins to the results of general computations, and [Garman, Green and Miers](https://eprint.iacr.org/2013/622) use it, with accumulators, for anonymous credentials. [Rosenberg, White, Garman and Miers](https://eprint.iacr.org/2022/878)'s zk-creds issues such credentials through a public registry, and [Shih, Rosenberg, Kailad and Miers](https://eprint.iacr.org/2024/1260)'s zk-promises gives them state, with proofs posted to a bulletin board. A *fact registry* is a related mechanism: a contract that verifies a proof once, and records the fact for later use. We apply the pattern to a batch of claims under one proof, so that it can stand in for recursion.

Several designs batch proofs in a similar way, but by recursion. In [Deng and Du](https://eprint.iacr.org/2023/208)'s zkTree, the chain verifies one proof for a root, and users later show membership under it. [Rathee et al.](https://eprint.iacr.org/2022/1286) and [Garoffolo, Kaidalov and Oliynykov](https://eprint.iacr.org/2024/099) let untrusted parties aggregate many proofs into one for the chain, and [Beal and Fisch](https://eprint.iacr.org/2023/273) carry membership proofs through a private pool as proof-carrying data.

[Bowe and Miers](https://eprint.iacr.org/2025/2031) propose evolving nullifiers. [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) describe, in their Section 3, how to prune old nullifiers and prove absence under each historical root, and credit design notes for [Miden](https://polygon.technology/blog/polygon-miden-state-model) and [Aztec](https://forum.aztec.network/t/global-state-epochs/2704). Binding a nullifier to the note's creation epoch resembles Sapling's binding to the note's position.

Handing out inner keys of a GGM tree gives the constrained pseudorandom function of [Boneh and Waters](https://eprint.iacr.org/2013/352) and of [Boyle, Goldwasser and Ivan](https://eprint.iacr.org/2013/401), and the delegation of ranges of [Kiayias, Papadopoulos, Triandopoulos and Zacharias](https://eprint.iacr.org/2013/379). [Fuchsbauer, Konstantinov, Pietrzak and Rao](https://eprint.iacr.org/2014/416) study such functions against adaptive adversaries, and improve on guessing the target for deep trees. Ours is shallow enough that Theorem 4 simply guesses the cutoff.
