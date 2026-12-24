# Hash-based proofs on plain hash calls

A hash-based proof uses its hash function for many things: the leaves of a Merkle tree, the nodes above them, the transcript, the challenges. Our proof systems keep these uses apart cheaply, by calling BLAKE3 under public keys or counters, and they read up to 64 bytes from a call. We assume that such *keyed calls* act as a random oracle, as [the page on hash modes](../systems/hash-modes.md) explains. We apply the published analyses of the BLAKE family, by [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) and by [Gunsing](https://eprint.iacr.org/2022/283), only to *plain calls*: the ordinary unkeyed hash of a whole message, read to its ordinary length. What does it cost to build the proofs from plain calls?

The idea is to let the message say what the key used to say. To join two digests in a Merkle tree, compute

```math
H(P\,\Vert\,\mathrm{left}\,\Vert\,\mathrm{right}),
```

where the *prefix* $P$ is a constant 64-byte block that means, say, "a node at height 5 of the first tree, which is the left child of its parent". The prefix fills a whole block, so its compression is a constant that a circuit can have built in, and the node still costs the circuit one compression, or *hash call*. And because the prefix names the node's role so exactly, a cheater who hopes for a lucky digest has little to aim at. Each earlier query offers at most one target to each later one.

That gives a short proof of extraction. Model $H$ as a random oracle, independent of the circuits, and let all parties make $c$ queries. Then every proof that passes full verification outside a circuit yields a witness for its own circuit, except with probability

```math
c\epsilon+c^2/2^{257},
```

where $\epsilon=2^{-132}$ bounds the soundness error of one round. The second term is just the birthday bound. The sum reaches 1/2 at $2^{127.9}$ queries, and a similar bound reaches it at $2^{127.1}$ if we idealize only the block cipher inside BLAKE3. The extraction bounds and security figures on this page are for classical attackers.

Plain calls serve two of our designs. The [recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. With prefixes, its 128 kB and 81 kB proofs keep their sizes, though with the smaller proofs a wallet that has been offline needs more steps to catch up. The [flat design](../systems/flat-design.md) has no recursion, and can build its oracles from a chain of plain BLAKE2b calls. That adds no bytes and, for the wallet timed in Section 4, 11% to its proving time, and it lowers our security bound by up to two bits.

What all this buys is a more familiar assumption about the hash, in all but a few of its uses (Section 8). It does not help with recursion. Our circuits compute the real hash, so they are not independent of it, and the bound says nothing about the proofs that they verify. With real BLAKE3, the recursive design still assumes extraction.

Two further ideas shorten the recursive design's proofs: a cheaper way to turn claims about bits into claims about words (Section 6), and constraints for addition that store fewer bits (Section 7). Together with tighter encodings from another page, they bring the 128 kB proof down to a computed 115 kB at equal modeled proving time.

## 1. A prefix for every place

### The proofs being hashed

The recursive design's proof system is specified in [the format of the self-verifying proof](../recursion/self-verifying-proof-format.md), which we call the *format page*. Round labels such as C0 or L3, and any symbols not defined here, come from there. Other letters are local to their section. We need the following outline.

The design has sixteen fixed circuits, each with an *id*, and the *registry key* is a digest of them all. A proof shows that a committed table of 64-bit words satisfies one of the circuits at a public input $x$. The proof's *shape* fixes the size of the table and the parameters of its codes. *Narrow* shapes serve ordinary proofs, and *wide* ones serve merges of many proofs at once. The prover commits to Reed–Solomon codewords at several *levels* $l$, each by a Merkle tree whose leaves are *columns*, one for each evaluation point. A level's points are split into *strata* of $2^{d_l}$ points. Each stratum has its own binary subtree, and the root hashes the top pair of nodes from every stratum.

The verifier $V^{\circ}$ never reads the circuit's matrices. It takes two evaluations of them as *hints*, and outputs two *matrix claims*, which say that the hints are right. Outside a circuit, one simply checks these claims. A proof that verifies other proofs, its *children*, instead *folds* their claims into one by a sumcheck. The verifier $`V_{\mathrm{acc}}`$ checks the children and the fold. A proof's *header*, which is part of $x$, is a hash of its id, its output and its folded claim, among other fields. In a hiding proof the fold is masked by random *pads* $\pi$. The prover commits to them with two hashes, fp and fc, by sending $t'$, $k'$ and $d$ such that $`d=H_{\mathrm{fc}}(y',s'')`$ and $`y'+k'+t's''=H_{\mathrm{fp}}(\pi)`$.

The circuits also verify two other kinds of proof, specified on [the page on inner proofs](recursive-inner-proofs.md). A *history proof* shows that a note was not spent in past *epochs*, or fixed runs of blocks: in each epoch, the *nullifier* that a spend would have published is absent. A *service proof* shows the same absence for values whose key the prover does not know. Each kind has a *start string*, FD, which is a digest of its main parameters and constraints.

### The format

Every hash input has the form $`P\,\Vert\,\mathrm{data}`$. The prefix $P$ is a constant 64-byte block that holds three things:

- A digest of the shape and its parameters. For a fold this is a digest of the circuit's id and its children's shapes, and for a history or service proof it is FD. Headers, fc and fp are common to all shapes, and have zero here.
- The use of the call and its indices, as in the first column of the table below.
- A format constant. Any change of constraints or layout that the digest misses must take a new one.

The *class* of an input is its prefix together with its length, and inputs in no class play no part. A *window* is a 32-byte field of an input that is meant to hold a digest from one particular class, and we say that it *names* that class. The node of our example has two windows. One names the left children at height 4, and the other names the right children. A *match* for a window is a queried input of the named class whose digest is the value in the window.

The transcript is hashed in a chain of *steps*. A step's data begin with the *state*, which is the digest that the previous step passed on. The prover's messages are appended one by one, and a round takes its challenge from the digest of the input so far. So a step is a family of inputs, each extending the last, and only the longest passes its digest on. A round that needs more than 256 bits of challenge ends its step, and draws the rest from *challenge inputs*, which hash the new state with a counter.

| Class | Data | What its windows name |
| --- | --- | --- |
| Tree node $(l,i,\sigma)$, at level $l$ and height $`i<d_l`$, on side $`\sigma\in\{0,1\}`$ of its parent. At $i=d_l-1$ the class also has the stratum $j$ | The column if $i=0$; otherwise left and right | $(l,i-1,0)$ by left, and $(l,i-1,1)$ by right |
| Root $l$ | One top pair per stratum | Each class $(l,d_l-1,j,\sigma)$ |
| Step $n$ | The state, then messages. The first step has the registry key as its state | The longest input of step $n-1$; a root, if one is sent; in the first step the header, whose length is fixed by the registry key and the id |
| Challenge input $n$ | The state and a counter | The longest input of step $n$ |
| Fold step $n$, and its challenge inputs | As for steps, with one child per step | Fold step $n-1$; the last step of the child's shape; fc, by $d$; fp, by $y'+k'+t's''$, if $d$ has a match when the step is queried |
| Header, fc, fp | Their fields | Nothing |

The window for fp is the only one that is not literally a field: it is the sum shown, with $y'$ and $s''$ taken from the match for $d$. History and service proofs differ in two small ways. Their first step has no state, and they have no root inputs, since their steps hold and name the top pairs directly.

The proof of extraction uses three rules.

- **(F1)** Prefixes differ between uses, indices and proof systems, and those of trees, steps and challenge inputs also between shapes. The classes can be ranked so that an input names only lower classes, each by at most one window. A window lies wholly within one input, and so do $t'$, $k'$ and $d$ together.
- **(F2)** The inputs of one step extend each other by nonempty messages. Only the longest is named, and padding words are 0.
- **(F3)** A round's challenges, including the bits that grinding must make zero, are disjoint bits of the following digests: that of the input that ends with the round's message, nonce included, and, if this input is the longest of its step, those of the challenge inputs on its digest. The steps hold every word that is sent, except for columns, Merkle paths, hints, and the value $w$ of a history or service proof, which its other messages determine. The fold's steps hold the hints. The registry key, $x$, the salt key $a$ of round C0 and the first root come before every challenge. In a history or service proof, the statement and the first tree's top pairs do. The path to a point is read from the bits of the point.

No call has a key or an output past 32 bytes, and a leaf does not hash its own index. [Our prover](../../code/shared/recursive-proof) implements this format for the proofs and folds of the sixteen circuits, and [a test](../../code/short-proofs/plain-hash-calls/prover) compares the calls in six of its circuits with standard BLAKE3, the table and the rules. The test cannot see which bits of a digest a round uses.

Other parts of a ledger also call the hash. A complete design has to ensure that none of its other calls, including those for memos and signing devices, begins with one of the prefix blocks. The statements below do not depend on this.

## 2. Extraction

Before any hashing, the proofs are *round-by-round* sound. Every partial transcript has a small *bad set* of next challenges, and an accepted transcript with no bad challenge and true matrix claims decodes to a satisfying table. Let $\epsilon$ bound the density of every bad set, where all the challenges drawn from one input count together. We compute these values:

- $2^{-132}$ for proofs of the sixteen circuits. This is Theorem 1 of the format page for the 81 kB variant, and Theorem A of [the page on the coding step](self-verifying-proof-coding.md) for the 128 kB variant. The shorter shapes of Section 5 have the same value, by the results listed there.
- At most $2^{-134}$ for folds, by Theorem 2 of the format page and, where their challenges are shortened, Lemma L4 of [the page on tighter encodings](proof-codecs-split-merge.md).
- $2^{-160}$ for history proofs and $2^{-140}$ for service proofs, by Theorem 1 of [the page on inner proofs](recursive-inner-proofs.md). Theorem 1′ there gives the same values at the 128 kB variant's sizes. We take that page's index mask $\mu$ to be all ones, so that every point has a leaf of its own.

So the hash has one job. When a challenge is drawn, the transcript before it must already be fixed, down to every column under every root. Then each query is a single try at a bad set.

The extractor finds that transcript by walking backward through the queries: from a step to the step before, from a root to its children, and so on down to the columns. The walk can go wrong in two ways. A window may have two matches, or it may get a match only after the input that holds it was hashed. In either case a new digest has landed on a value that an older query had already singled out. By (F1), each older query singles out at most one value for the new one: its own digest if the two are in the same class, or one of its windows if it names the new query's class.

### With a random oracle

Let $\mathcal{O}$ be a uniformly random function from strings to 256 bits, and put $p=2^{-256}$. A *query* is the first evaluation of an input by any party, verifiers and decoders included, and the *log* lists the queries. The circuits, the registry key and the prefixes are fixed before any query, and are independent of $\mathcal{O}$.

**Theorem (plain calls).** Let all parties together make $c$ queries, and let $\epsilon$ be the largest round error among the formats considered. Except with probability $c\epsilon+c^2p/2$, the following hold at every moment.

(a) Each proof that $V^{\circ}$ accepts on logged queries, for an $x$ that names an id of the proof's shape, reads as an accepted transcript with no bad challenge. So if its matrix claims are true, it gives a satisfying table.

(b) Each run that $`V_{\mathrm{acc}}`$ accepts on logged queries has no challenge that is bad for the fold, in the sense of Theorem 2 of the format page.

(c) The same as (a) holds for history and service proofs.

The extractor reads only the log, and does not need its order.

*Proof.* Say that an older query *bars* a value for a new query if the value is its digest and the two are in the same class, or if the value is in a window by which it names the new query's class. A *hit* is a query, in a class that can be named, whose digest is barred. By (F1) an older query bars at most one value, and a new digest is uniform given the log. So the $j$-th query hits with probability at most $(j-1)p$, and the sum over $j$ is below $c^2p/2$.

The *reading* of a step input $z$ on a log is the partial transcript found as follows. Follow the states through their matches back to a first step. For the sixteen circuits, this step must hold the registry key and, in a proof, an id of the right shape; otherwise there is no reading. Take the messages from the inputs found. The earlier challenges are the values of $\mathcal{O}$ at the inputs given by (F3), whether or not these have been queried. Find each column by descending from its root along the bits of its point, and take it to be 0 if a look-up fails. For (b), also follow the children's chains of steps, the headers and the pads; if one is missing, there is no reading. We make four observations about the time before the first hit.

(1) A window has at most one match, and that match is older than the query that holds the window.

(2) Every look-up is by a window of $z$, or of a match already reached. So by (1), the reading of $z$ on the log just before its query is also its reading on every later log.

(3) Let the $j$-th query be an input $z$ of step $n$. Fix the log before it, and fix $\mathcal{O}$ everywhere except at $z$ and at the unqueried challenge inputs of step $n$. This fixes the reading of $z$, because by (F1) and (F2) the reading consults $\mathcal{O}$ off the log only at step inputs other than $z$ and at the challenge inputs of other steps. The value $\mathcal{O}(z)$ is still uniform. If it is not barred, then the challenge inputs on it have not been queried, so their digests are uniform too. Hence the event "there has been no hit so far, and the challenges of $z$ are bad for its reading" has probability at most $\epsilon$. Summing over $j$ gives $c\epsilon$. A prover may query a shorter input of a step after a longer one, and that input is then charged at its own query.

(4) In an accepting run, each state, each root and each node computed along an opened path is the digest of one of the verifier's own inputs in the named class. By (1), that input is the match. So on the current log the readings of the verifier's steps extend each other, and at each level the opened columns are those of a single committed oracle. All the inputs that give the verifier its challenges are logged. By (2) and (3), none of these challenges is bad. In (b), the children's chains, the hints and $d$ fix the claims and the pads, as in Theorem 3 of the format page. ∎

Nothing here stops two proofs, even for different circuits, from sharing a tree. Every committed oracle has its bad sets, and each step has its own reading.

### With an ideal cipher

BLAKE3 is not a monolithic function, and an attacker can evaluate its parts in any order. We would like to idealize only the block cipher at its core, as [Gunsing](https://eprint.iacr.org/2022/283) does in analyzing its mode (Section 5.2 there). But [Chiesa and Orrù](https://eprint.iacr.org/2025/536) point out that indifferentiability alone does not give knowledge soundness. So we argue directly, by recovering the log of whole inputs from the queries to the cipher.

BLAKE3's compression function runs the cipher, keyed by a 64-byte block, on a 512-bit state. The state holds a chaining value, four 32-bit constants, a counter, a block length and flags. The digest is the XOR of the two halves of the final state. A message is cut into chunks of 16 blocks. A chunk's first compression has the flag START and the constant IV as its chaining value, each later one takes the digest before it, and the last has END. Compressions with the flag PARENT join the chunks in a tree, and the last compression of all has ROOT.

We model the cipher as an independent uniform permutation of the $2^{512}$ states for each block, independent of the circuits, the registry key and the prefixes. Parties may query it forward and backward. Hash inputs are shorter than $2^{42}$ bytes. The *slice* is the set of states that have the four constants, a counter below $2^{32}$, a length of at most 64, and flags among START, END, PARENT and ROOT. It contains every state from which a plain call starts a compression, and its share of all states is $\nu\le 2^{32+7+4-256}=2^{-213}$.

Running the cipher backward will almost never land in so thin a slice. And a compression can hardly be evaluated before those that feed it, since that means guessing a digest. So whoever computes a hash does the ROOT compression last, and at that moment we can read off the whole input.

**Lemma (cipher calls).** Let all parties together make $c$ queries to the cipher, including those made in evaluating plain calls and those on prefixes. Let the log be the set of inputs, with their digests, whose whole evaluation lies among the recorded cipher queries. Then the conclusions of the theorem hold except with probability

```math
c(\epsilon+\nu)+3c^2p/2+c^22^{-513}.
```

*Proof.* Ignore queries whose answer is already recorded. Draw each new answer uniformly from all states. Stop if it repeats a state under the same block, which costs $c^22^{-513}$, or if a backward answer lies in the slice, which costs $c\nu$. Now every recorded entry in the slice comes from a forward query, and each new digest is uniform.

The *sources* of a query in the slice are the digests that it takes as input: both halves of its block if it has PARENT, none if it has START but not PARENT, and otherwise its chaining value. Such a query is *placed* if, when it is drawn, each of its sources is the digest of an older placed query without ROOT. Stop also if the digest of a new placed query without ROOT equals the digest of an older such query, or a source of an older unplaced query. An older query bars at most two values, so this costs $c^2p$. Before a stop, a placed query has exactly one tree of placed queries below it, and that tree is fixed when the query is drawn.

Suppose that all the queries in the evaluation of an input $M$ are recorded. They lie in the slice, and only the last has ROOT. All of them are placed, by induction from the first blocks. For if a query were unplaced while its children were placed, then some child would be younger than it, and that child's digest would have met one of its sources. So the tree below the ROOT query is the evaluation of $M$, and the ROOT query is the youngest in it.

A tree shows its blocks and their lengths, so it evaluates at most one $M$, and each $M$ has only one evaluation. Hence, when a new placed ROOT query completes the evaluation of some $M$, that $M$ is new. We may take $\mathcal{O}(M)$ as its digest, and draw the final state uniformly among those with that digest. The stopped run is then a program that makes at most $c$ queries to $\mathcal{O}$, and its log is the one in the statement. Apply the theorem. ∎

### The figures

[We compute](../../code/short-proofs/plain-hash-calls/figures.py) $\log_2$ of the number of queries at which each bound reaches 1/2, and at which it reaches $2^{-20}$. Here and below, such figures are rounded down.

| Proof | Calls | Oracle, 1/2 | Oracle, $2^{-20}$ | Cipher, 1/2 | Cipher, $2^{-20}$ |
| --- | --- | --- | --- | --- | --- |
| The sixteen circuits | plain | 127.9 | 111.99 | 127.1 | 111.99 |
| | keyed | 124.5 | 111.97 | 127.4, or 127.1 with over 64 strata | 111.99 |
| History | plain | 127.99 | 118.49 | 127.2 | 117.7 |
| | keyed | 127.99 | 118.49 | 127.99 | 118.49 |
| Service | plain | 127.99 | 118.2 | 127.2 | 117.5 |
| | keyed | 127.99 | 118.2 | 127.99 | 118.2 |

With a random oracle, the first two rows differ by about three bits at 1/2. The keyed format hashes all nodes of one height alike, so a root over $t$ strata offers $2t$ targets at once. They count once a step holds the root, so they cost the attacker two queries, and the corresponding term of the bound is $c\epsilon+(t+1)c^2p/4$, with $t=237$ in the format page's widest shape (Lemma 2 of [the page on this system's non-succinct twins](../recursion/proof-cycle-twins.md)). This gap arises only because the oracle counts a long root as one query, and it vanishes when we count compressions.

In the cipher columns, plain calls come out up to 0.8 bits lower. The keyed figures there are from Theorem 3 of the format page and Theorem 2 of the page on inner proofs, which model the keyed compressions as a random function on their slice.

### Where the theorem stops

The theorem takes the oracle to be independent of the circuits, and our circuits contain BLAKE3's code. So even for a proof checked outside a circuit, putting BLAKE3 in place of $\mathcal{O}$ applies the random-oracle heuristic to a circuit that computes its own challenge hash. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that the heuristic can fail for such circuits, and we assume that it holds for ours.

Every circuit also computes its own header, so an honest proof's header is hashed by BLAKE3's code. Part (a) never follows a header, and so it holds in that case too. Short of a collision in that code, the table of a correct circuit then holds the output in the header (Lemma 3 of the format page).

About a child inside an extracted table, the theorem says nothing at all, since the child was accepted by BLAKE3's code and not by $\mathcal{O}$. The same goes for the design's folds, history proofs and service proofs, which it checks only inside circuits. Indeed, a proof made with $\mathcal{O}$ cannot serve as a child, so the ideal model has no honest recursion at all. Nor can part (b) be joined to the format page's descent from parent to child, since (b) needs ideal headers and the descent needs the headers that the circuit computes. The keyed format has the same limits (Section 6 of the format page), and [the chapter on recursion](../../07-recursion.md) explains why extraction is then assumed.

The theorem also does not bound the extractor's time. It does not cover a registry key chosen after queries have been made, attackers in several stages, or a programmed oracle. Last, [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) analyze BLAKE2 with a *weakly ideal* cipher, which allows for a known symmetry of the real one (Appendix A of [the one-proof design](../systems/one-proof-design.md) describes it). A bound in that model for the recursive design's calls, plain or keyed, is open.

Our tools are familiar ones. [Bellare, Davis and Günther](https://eprint.iacr.org/2020/241) formalize domain separation, and [Bernstein et al.](https://eprint.iacr.org/2019/1086) tweak every call in SPHINCS+ by its position. [Chiesa and Yogev](https://eprint.iacr.org/2021/188) prefix each query of a Merkle tree with its place in the tree, and so prove tight bounds for Micali's hash-based arguments. Chiesa and Orrù analyze Fiat–Shamir down to an ideal permutation, and [Coratger, Khovratovich, Mennink and Wagner](https://eprint.iacr.org/2026/089) prove that Plonky3's Merkle trees are extractable.

## 3. Service links and hiding

Two more arguments in the design depend on how the hash is called.

### Tying a service proof to a key

A *sync service* proves on a wallet's behalf that certain values $g$ are absent from past epochs, without knowing the key that they come from. Each *line* of the proof's table reads one epoch, and hashes its $g$ into a chain. Later the wallet's circuit `bd` recomputes that chain from its own nullifiers, one *link* per epoch. If the two chains end in the same value, it writes the fact that those nullifiers are absent.

On keyed calls, a link hashes $g$ and its epoch under the previous link as the key, so the argument needs collision resistance across different keys. On plain calls the previous link, which we still call the key, must go into the message. Together with $g$ it fills the block after the prefix, and leaves no room for the epoch. But the epoch is not needed. Under the *one-word rule* of [the non-spend proof for pruned epochs](../sets/pruned-epoch-nonspend.md), each epoch's record points to that of the epoch just before, so a link's position in the chain already fixes its epoch.

**Lemma (service link).** Let a line of a service proof and a link of `bd` both compute $`\mathrm{out}=H(P\,\Vert\,\mathrm{key}\,\Vert\,g)`$, where $H$ is plain BLAKE3 read to 32 bytes and $P$ is one constant prefix, with no epoch in the input. Change the constraints in Appendix A of [the page on inner proofs](recursive-inner-proofs.md) as follows.

- The key moves to words 476–479, and constraints (14,0) and (14,1) read it there.
- Constraint (15,6) also fixes the chaining words to their value after $P$, with length 64 and flags END and ROOT.
- The message is $(\mathrm{key},g)$.

Then Lemma 1 and Theorem 1 of that page hold. Under the one-word rule and the other assumptions of its Section 2, either a fact that `bd` writes is true, or the service proof's chain and that of `bd` hold two distinct inputs of $H$ that collide.

*Proof.* The constraints keep the forms that Theorem 1 uses, and the links of Lemma 1 hold for any function. Position (15,6), which now has eight constraints, and position (15,3) make $\mathrm{out}$ the last compression of $H$. Let the fact cover the epochs from $e-1$ down to $\mathrm{lo}$. By the one-word rule, the service proof reads exactly these, one per line. The circuit `bd` lowers its epoch by one per link, from $e$ to $\mathrm{lo}$ (see [the circuits' relations](../recursion/self-verifying-proof-relations.md)). So in both chains link $i$ belongs to epoch $e-i$, and the chains have the same length and the same end. Walk them back from that end. Either their inputs are equal throughout, so that each $g$ is the nullifier of its epoch, or two distinct inputs collide. ∎

So links, like headers, now need only the collision resistance of the plain hash. The one-word rule remains a hypothesis about the ledger, since the start string FD does not record which rule a ledger follows.

### Hiding

[What one recursive step hides](../zero-knowledge/proof-cycle-node-hiding.md), which we call the *hiding page*, proves that a masked proof of the 81 kB variant is witness indistinguishable when the prover has true randomness. That proof works for every hash function, so we should expect it to carry over. It makes three assumptions about the implementation: (Z), that the circuits read no mask; (S), that they have the stated structure; and (C), that they accept honest values and the provers compute as stated. With seeded randomness the bound gains PRF and collision terms and needs a fourth assumption (D), that a run of the prover depends only on a listed set of inputs.

The one new question concerns the *simulation trapdoor*, [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010)'s way of turning witness indistinguishability into zero knowledge. A hiding circuit lets its prover claim any output, given a value $td$ such that $\mathsf{F}(td)$ is a fixed 64-byte target. Nobody generates a secret, since the target is a public constant, though whoever found a preimage could forge proofs. The simulator needs $\mathsf{F}$ to stretch 32 uniform bytes into 64 that look uniform. On keyed calls $\mathsf{F}$ is one call under the key $td$, and this follows from the designers' claim that [BLAKE3](https://github.com/BLAKE3-team/BLAKE3-specs) is a PRF. A plain call gives only 32 bytes, so we make two, at the cost of one more hash call in each of the 12 hiding circuits.

**Proposition (hiding on plain calls).** Assume (Z), (S), (C) and (D) of the hiding page for circuits and provers in the format of Section 1, on the shape of that page's Section 3. Let leaf $t$ be hashed by $`H_t=H(P_t\,\Vert\,\cdot)`$, where $P_t$ is its prefix, and let $\mathsf{F}(td)$ be two plain calls on $td$ under two prefixes. Then Lemmas 3, 5 and 8, Theorems 6, 9 and 11–13, Proposition 7 and Corollary 10 of the hiding page hold for every function $H$ to 256 bits, each with its own terms and hypotheses.

*Proof.* We go through the sections of the hiding page, in its notation. Section 4 reads no hash. Sections 5 and 6 use only that $H_t$, $H'$ and $H''$ have 256 bits of output, and that $H_t$ reads neither the salt key $\kappa$ nor the transcript. That still holds, because $P_t$ depends only on the place of $t$. All other hashing counts there as a *strategy*, meaning an arbitrary way of deriving challenges from the messages so far, and appended messages and challenge inputs are one such way.

Many leaves now share one function $H_t$. But Theorem 9 needs neither distinct $H_t$ nor distinct columns $U_t$. Given $\kappa$ and the masks, the digests are independent because their salts are, and each term of the bound depends only on the distribution of $(\kappa,U_t)$. The unsalted trees are functions of the masked row $f_1$ and the challenges.

Sections 7 to 9 meet $H$ only in the provers and the verifier, which the reductions run, and in $\mathsf{F}$. This function still has at most $2^{256}$ values, and the advantage $\mathsf{prg}$ in telling its output from uniform is a term of the bounds. ∎

To use these bounds we assume that $\mathsf{prg}$ is small, as it would be if $H$ were a random oracle. The hiding page's mechanical check of (Z), (S) and the first half of (C) reads the circuit files on keyed calls, so on plain calls all four assumptions stay hypotheses. Proposition B of [the page on the coding step](self-verifying-proof-coding.md) carries the hiding page's results to the shape of the 128 kB variant. Its proof meets the hash in the same places, so the argument above applies to it as well.

## 4. What the flat design pays

In the flat design, validators derive every challenge from digests on chain, and one *block proof* covers the remaining checks on a block's payments. No circuit evaluates the design's oracles, so here extraction is proved, and a better model of the hash reaches all the way to *supply integrity*, the guarantee that no value is created.

These oracles have long inputs and long outputs. [The page on chained BLAKE2b calls](../quantum-proofs/chained-blake2b-oracles.md) builds them from plain calls of one block each, and its Lemma B shows that the chain is indifferentiable from a random oracle if each call is random. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) supply the other half: BLAKE2's compression function is indifferentiable from a random function when its cipher is weakly ideal. The Transfer theorem that follows Lemma B joins the two. It carries a bound from the oracles to the cipher, for any event that can be decided by watching a run, such as the creation of value. The price is a negligible added term and a factor of four in the attacker's time, which pays for the simulators.

Statements about extractors do not transfer, and a transfer for quantum queries is open, so our quantum figures for this design stay on ideal oracles. Treating the real cipher as weakly ideal is a heuristic. The transfer also requires that no circuit, signature scheme, KEM or memo cipher calls BLAKE2b, among the theorem's other hypotheses.

### Bits

We price two parameter sets from [the page on shorter proofs](shorter-proofs-priced.md), for a payment with two inputs on a chain that is 20 years old. With SLH-DSA-128f signatures, a wallet uploads 366 kB on [set W](../quantum-proofs/quantum-ledger-reductions-set.md) and 287 kB on [set A](../systems/flat-parameter-set.md). A factor of four in time can cost at most two bits. The table gives $\log_2$ of the total work at which set A's bound on supply integrity reaches each probability.

| Note commitments | Ideal oracles, 1/2 | Plain calls, 1/2 | Ideal oracles, $2^{-20}$ | Plain calls, $2^{-20}$ |
| --- | --- | --- | --- | --- |
| 60 bytes | 120.2 | 119.2 | 106.9 | 104.9 |
| 61 bytes | 122.1 | 121.1 | 106.9 | 104.9 |

The commitments are so wide because the reduction finds a collision in about the square of the attacker's work. They are truncated TurboSHAKE256, and following the claim of [Bertoni et al.](https://eprint.iacr.org/2023/342) we take a collision to cost $2^{240}$ at 60 bytes and $2^{244}$ at 61. So one more byte per commitment, or two per payment, more than wins back the bit lost at 1/2. Set A's own page takes 61 bytes, and the width is fixed at genesis.

These figures [come](../../code/systems/flat-parameter-set/chained_cells.out) from Section 4 of the page on set A, and inherit the hypotheses of its Theorem 1. That theorem rests on our [random-modulus test](random-modulus-rows.md), takes the circuits to be correct, and uses [the flat ledger's standing assumptions](../systems/flat-ledger-premises.md). It covers upgrades that change only the circuits and parameters of wallet proofs and block proofs. It also needs a round error for [the block proof](flat-block-proof.md), which we compute for 15 sizes of block, [with SLH-DSA too](../../code/short-proofs/flat-block-proof/levels.out). Any other size needs its own computation. Set A's bound on privacy is only sketched, both on ideal oracles and on plain calls (Theorem 3 of its page). The terms that we can evaluate reach $2^{-20}$ at $2^{105.1}$ work on the first, and at $2^{103.3}$ on the second.

### Bytes and time

Plain calls change how challenges and digests are computed, and add no bytes. Set A's wallet proof [measures](../../code/short-proofs/shorter-proofs-priced/payment-build/size.out) 287 kB, or 194 kB with [our variant of SPHINCS+](../signing/hash-signer-many-keys.md). A payment using SLH-DSA and 60-byte commitments puts [654 bytes](../../code/short-proofs/shorter-proofs-priced/flat-bytes/kept_bytes.py) on-chain, plus its part of a block proof whose size [is](../../code/shared/keccak-block-proof/means.out) 103 kB for a full block of 910 payments and 69 kB for a block of 75. The two totals are 767 and 1,571 bytes, before the memo that the design requires. A 61st commitment byte adds 2 bytes to both. Memos, times and the comparison of set A with set W are priced in [the shorter-proofs page](shorter-proofs-priced.md).

Most of the extra cost comes from grinding: each attempt needs 57 ns with the chain versus 36 ns with keyed BLAKE3. That puts about 60 ms, or 11%, on top of a wallet's 0.54 s for set A, [measured on a single core](../../code/quantum-proofs/chained-blake2b-oracles/bench.out). A relay's check stays near 6 ms, but rises from 10.5 to 17.5 ms if spam fills the tree-node tables of set A that the relay rehashes. A validator's work on a payment in a full block goes from [0.46](../../code/shared/keccak-block-proof/times.out) to [0.53 ms](../../code/shared/keccak-block-proof/times-chain.out).

A [block proof with hidden openings](hidden-opening-block-proofs.md) is shorter, but its bound is classical and for ideal oracles, and for 120 bits on set W it needs a collision of the hash inside its circuits to cost at least $2^{252}$. We have no bound on plain calls for a chain that uses it.

## 5. What the recursive design pays

Two sizes matter in the recursive design. A wallet uploads a *mergeable proof*, which anyone can merge again, and a block carries one final *block proof*. We name a choice of shapes by the two sizes in kB, so the 128 kB variant is 128/107 and the 81 kB variant is 81/60. They differ in the Reed–Solomon bounds behind their round error. The first rests on the *cube-root bound*, Lemma 4(i) of [the page on the coding step](self-verifying-proof-coding.md). The second works at [the Johnson radius](../../06-short-proofs.md), by our [lemmas on folded openings](folded-tower-openings.md) or the bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and its last level uses our [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md).

Both variants have unchanged shapes and sizes on plain calls, and neither calls for a new coding lemma. Hashing a node, or a block of a column, is still one compression, provided that the chaining value after each prefix is stored. Appending messages to a step brings a small saving: [by our count](../../code/short-proofs/plain-hash-calls/calls.out), verifying these proofs uses 1 to 4% fewer hash calls, and folding one or two children about a fifth fewer. [Our prover](../../code/shared/recursive-proof) closes the cycle on plain calls at both pairs of sizes, with small relations in place of the ledger's. [On one core](../../code/short-proofs/plain-hash-calls/prover/times.out), proving times change by less than 2%, except for block proofs, which are timed on one input and so on one outcome of grinding (10% less at 81 kB, 5% more at 128). Checking a merge of two proofs or a block proof takes 4 to 6% longer.

### Catching up

History and service proofs pay more. Their keyed format fills the key with data too, so that one hash call takes three digests where a plain one takes two. On plain calls their verifiers make [27% and 26% more hash calls](../../code/short-proofs/plain-hash-calls/calls.out), and those calls must fit in circuits of a fixed size.

What gets squeezed out is the speed at which a wallet catches up. A wallet keeps a cached proof that its notes are unspent. A *cache step* verifies a history proof and moves the cache forward, by as many epochs as the rest of its circuit has room for. We call this number its *reach*. A *service step* does the same with a service proof. In the 81 kB variant, plain calls cut the reach of a cache step from 65 epochs to 17, and that of a service step from 98 to 62. The 128 kB variant has a larger table, and room for 109 and 176.

Take a wallet that has slept for ten years, at 103 epochs per year. It needs 61 cache steps on plain calls, against 16 on keyed calls, each followed by a step that joins the result to the old cache. If it runs a service prover itself after one cache step, it needs 18 such pairs against 11. Alternatively, a larger table keeps the cache step's 65 epochs. On the shorter shapes below, without cubic constraints, it does so for [7 kB more](../../code/short-proofs/plain-hash-calls/sizes.out) in a mergeable proof and up to 1.6 kB more in a block proof. In the design's [bounded-depth variant](../systems/recursive-design-specification.md), the wallet's own proof verifies the history proof, and would have to take on its 761 extra calls. The 3,558 calls in all exceed the 3,104 blocks of [that proof's shape](recursive-inner-proofs.md), which would have to grow.

### Shorter shapes

Plain calls do not stand in the way of shorter proofs. We start from Lemmas L1–L4 of [the page on tighter encodings](proof-codecs-split-merge.md), which give 123/101 and 79.5/57.4 on keyed calls. Those sizes are in a *short encoding*, which omits what the verifier can recompute, such as a Merkle sibling that lies on another opened path. The *long form* leaves all that in. We then add the *short switch* of Section 6, which replaces one round of the proof, and the cubic constraints of Section 7. [A search](../../code/short-proofs/plain-hash-calls/shapes.py) retunes the shapes at each step, at the proving time of the original variant in that page's linear model. It sizes each table by its hash calls. The sizes below are computed, and the short ones are padded lengths that about 99% of proofs fit. Our prover has neither the short switch nor cubic constraints.

| Mergeable and block proof, [in kB](../../code/short-proofs/plain-hash-calls/sizes.out) | 128 kB variant | Long form | 81 kB variant | Long form |
| --- | --- | --- | --- | --- |
| Lemmas L1–L4 on plain calls | 122.4 / 100.2 | 129.3 / 121.4 | 78.8 / 57.4 | 82.4 / 67.2 |
| With the short switch | 120.9 / 99.2 | 128.2 / 120.4 | 77.7 / 56.3 | 81.3 / 66.1 |
| With cubic constraints too | 115.0 / 93.4 | 122.1 / 113.7 | 75.8 / 53.5 | 79.6 / 62.4 |

Every round [keeps 132 bits](../../code/short-proofs/plain-hash-calls/rounds.out). The first column keeps the cube-root bound, on smaller tables: in the three rows a cache step reaches 91, 93 and 79 epochs in place of 109, and a service step 158, 160 and 146 in place of 176. The third column also uses [the test on short agreement sets](small-field-agreement-sets.md), as on keyed calls, and has the shortened reach. The last row rests on an estimate of what cubic constraints cost the prover (Section 7).

The lemmas on hiding in Sections 6 and 7 are for the shape of the hiding page, and do not cover these shapes. Cubic constraints also leave some wires of the circuit uncommitted, which asks more of the extraction assumption.

## 6. A ring switch in 18 elements

A proof commits to 64-bit words, but BLAKE3's constraints speak of single bits. So the proof's *front*, the part that reduces all the constraints to one linear claim, must at some point turn a weighted sum of bits into a weighted sum of words. Following [Diamond and Posen](https://eprint.iacr.org/2024/504), we call this step a *ring switch*. In round L3 of [the format page](../recursion/self-verifying-proof-format.md), the prover does it by sending one field element for each of the 64 bit positions. The short switch sends 18. An element takes 24 bytes, so this saves 1,104 bytes. We use it on narrow shapes, while wide shapes keep L3.

### Halving a sum of roots

Words are elements of a field $K$ of size $2^{64}$, and weights and challenges lie in its extension $F$, of size $q=2^{192}$. In these fields square roots are unique, and the root of a sum is the sum of the roots. The *trace* of a word, $`\mathrm{Tr}\,y=\sum_{n<64}y^{2^{-n}}`$, is always 0 or 1, and each bit of a word is the trace of a fixed multiple of that word. Weights can be moved under the roots, so any weighted sum of bits has the form

```math
S=z_0+z_1^{1/2}+z_2^{1/4}+\cdots+z_{63}^{2^{-63}},
```

where each $z_n$ is a weighted sum of words. This form comes from [Soukhanov's Hashcaster](https://github.com/morgana-proofs/hashcaster), which Diamond and Posen describe. Now only the roots are in our way.

Suppose that there were just two terms, and the prover claimed that $z_0+\sqrt{z_1}=S$. It sends one element $\varepsilon$, which should be $\sqrt{z_1}$. Now it has made two claims about words, $z_0=S+\varepsilon$ and $z_1=\varepsilon^2$, and the verifier merges them with a random $\lambda$:

```math
z_0+\lambda z_1=S+\varepsilon+\lambda\varepsilon^2.
```

If $S$ was wrong, then so is one of the two claims, and at most one $\lambda$ hides the error.

With 64 terms, the prover sends the sum of the last 32. Squaring it 32 times gives a sum with the same roots as the first 32 terms, so the two halves merge into one sum of 32 terms. Six such halvings, of one element each, leave a single term with no root. [Li et al.](https://eprint.iacr.org/2026/2081) use a similar halving to evaluate a linearized polynomial.

The other twelve elements deal with the circuit's matrices, which enter the weights but which the verifier does not read. Before halving, we run six ordinary sumcheck rounds of two elements each. They reduce the matrices' part to one evaluation, which the verifier takes as a hint. In another of our proof systems, [skew rounds](packed-bit-rounds.md) let halving replace the sumcheck too, at the price of a larger folded claim.

### The rounds

Before L3, the claim on the verifier's running value $c$ is

```math
c=\langle\mathsf{n},s'\rangle+\Lambda.
```

Here $`s'_i=\sum\mathsf{t}(u,j)W[u,j]_i`$ is a weighted sum of bit $i$ over the words of the table $W$, and $`\mathsf{n}_i=\sum_j\mathrm{eq}(\ell,j)N(i,j)`$ comes from the matrices. The rest, $\Lambda=\langle(\Gamma+\Gamma')\prod\ell_e+\Gamma'',W\rangle+\langle\mathsf{G},G\rangle$, is already linear in the words and in $G$. This is a random row, whose entries a hiding proof adds to its messages. From here on, *pads* are such masks on messages, and not those of the fold.

First we change basis, from bits to the traces $\mathrm{Tr}(\mathsf{x}^ky)$, where $\mathsf{x}$ is the generator of $K$. The matrix $`\mathsf{H}=(\mathrm{Tr}\,\mathsf{x}^{i+k})_{i,k<64}`$ of the trace form is symmetric and invertible. Put $`s^{*}=\mathsf{H}s'`$ and $`\mathsf{n}^{*}=\mathsf{H}^{-1}\mathsf{n}`$, so that $`\langle\mathsf{n}^{*},s^{*}\rangle=\langle\mathsf{n},s'\rangle`$. Then we replace L3 by two groups of rounds.

**L3a.** Run six sum rounds on $`\mathsf{n}^{*}`$ and $`s^{*}`$, without pads. They have degree 2, and draw a point $\ell'\in F^6$. The first matrix claim takes the weights $\mathsf{H}^{-1}\mathrm{eq}(\ell',\cdot)$ in place of $s'$, so the true value of its hint is $`v_1=\langle\mathsf{n}^{*},\mathrm{eq}(\ell',\cdot)\rangle`$. For $`n<64`$, with powers of $\mathsf{t}$ taken entry by entry, put

```math
A_n=\prod_{e<6}\big(1+\ell_e^{\prime\,2^n}(1+\mathsf{x}^{2^e})\big),\qquad z_n=A_n\langle\mathsf{t}^{2^n},W\rangle.
```

**L3b.** For $h=32,16,\ldots,1$, run one round of degree 1. The prover sends $\varepsilon$, honestly $`\sum_{h\le n<2h}z_n^{2^{-n}}`$. The verifier draws $`\lambda'_h`$, and adds $`v_1(\varepsilon+\lambda'_h\varepsilon^{2^h})`$ to $c$. Each $z_n$ with $`n<h`$ is replaced by $`z_n+\lambda_h^{\prime\,2^n}z_{n+h}`$.

The claim is now $c=\langle\mathsf{W},W\rangle+\langle\mathsf{G},G\rangle$, as it was after L3. The weights $\mathsf{G}$ have been scaled by $`\prod\ell'_e`$, and

```math
\mathsf{W}=v_1\sum_{n<64}\Xi_nA_n\mathsf{t}^{2^n}+\prod\ell'_e\cdot\Big((\Gamma+\Gamma')\prod\ell_e+\Gamma''\Big),
```

where $`\Xi_n=\prod\lambda_h^{\prime\,2^{n\bmod h}}`$, with $h$ running over the powers of two in the binary expansion of $n$.

For hiding, the scaling by $`\prod\ell'_e`$ needs care, since a zero there would wipe out a mask. The prover of [the hiding page](../zero-knowledge/proof-cycle-node-hiding.md) already has *stops*: on a few unlucky challenges it abandons the attempt and releases nothing. We give it one more reason to stop.

**Lemma (short switch).** Replace L3 by L3a and L3b on narrow shapes.

(a) Define $c$ and $\mathsf{W}$ with the true $v_1$. Then Lemma 2 and Theorems 1–3 of the format page hold, with the degrees 2 and 1 in place of L3's $2^{31}$, and with Theorem 3(b) reading $\ell'$ in place of $s'$. Its Theorem 4 holds if the changed circuits are correct, in the sense of its Hypothesis (F).

(b) On the shape of Section 3 of the hiding page, add the condition "some $`\ell'_e=0`$" to stop T4, and let the messages that Proposition 7 considers end as soon as it occurs. Take the verifier's view to include $s'$, although it is no longer sent. Then Lemma 5, Theorem 6 and Proposition 7 of that page hold, with $`\mathsf{W}'[96]=\lambda_2\prod\ell'_e\cdot\mathrm{eq}(\vartheta,42)`$, and with $`87/q<2^{-185.5}`$ in place of $`81/q<2^{-185.6}`$ for the probability of stops T1 to T4. So do its Theorem 9, Corollary 10 and Theorems 11–13, under their own hypotheses.

*Proof.* (a) Since roots in $F$ are unique and additive,

```math
s_k^{*}=\sum\mathsf{t}(u,j)\,\mathrm{Tr}(\mathsf{x}^kW[u,j])=\sum_{n<64}\big(\mathsf{x}^k\langle\mathsf{t}^{2^n},W\rangle\big)^{2^{-n}}.
```

Write $`S_h=\sum_{n<h}z_n^{2^{-n}}`$ for the sum that remains when $h$ terms are left. As $\sum_k\mathrm{eq}(\ell',k)^{2^n}\mathsf{x}^k=A_n$, we get $`\langle s^{*},\mathrm{eq}(\ell',\cdot)\rangle=S_{64}`$. So the sumcheck L3a, which is move (I) of the format page, leaves the claim $`c=v_1S_{64}+\Lambda\prod\ell'_e`$. The true $v_1$ is fixed by the circuit and the challenges before L3b begins.

In a round of L3b, the true $\varepsilon$ has $`\varepsilon^{2^h}=\sum_{n<h}z_{n+h}^{2^{-n}}`$, so $`S_{2h}+\varepsilon+\lambda'_h\varepsilon^{2^h}`$ is the new $S_h$. Suppose that the claim is off by $\Delta\ne 0$, and that the $\varepsilon$ sent is off by $\delta$. Then the new claim is off by $`\Delta+v_1(\delta+\lambda'_h\delta^{2^h})`$. This is nonzero if $v_1\delta=0$, and otherwise it vanishes for only one $`\lambda'_h`$. At the end $S_1=z_0=\sum\Xi_nA_n\langle\mathsf{t}^{2^n},W\rangle$, which gives the stated $\mathsf{W}$. Later rounds use only that $\mathsf{W}$ is fixed before their challenges, and the fold of Theorem 2 takes claims with any weights.

(b) With $\Delta=\delta=0$, the same computation gives the identity of Lemma 5. The weights $\mathsf{W}$ still depend only on the circuit and the challenges, and among the table's masks they touch the same positions as before. Since $`\langle\mathsf{t}^{2^n},W\rangle=\sum_i\mathsf{x}^i{s'_i}^{\,2^n}`$, all 18 elements are functions of $s'$, the circuit and the challenges. So they show no more than L3 did.

The proof of Theorem 6 needs $\mathsf{W}'[96]\ne 0$, to mask the inner product $I=\langle\mathsf{W}',f\rangle$ of the folded weights and the folded table. Hence the six more values in T4. No search for a nonce lies between L3a and that stop, so the messages up to a zero $`\ell'_e`$ still fix how many nonces the prover tries. The later results use the front only through Lemma 5, Theorem 6 and Proposition 7. ∎

Theorem A of [the page on the coding step](self-verifying-proof-coding.md) and Theorem 1′ of [the page on one word per symbol](folded-row-per-level.md) take their front from the format page's Lemma 2, so part (a) serves them too. It does not cover [the non-succinct twins](../recursion/proof-cycle-twins.md).

## 7. Cubic constraints for addition

A proof opens whole columns of its encoded table, so a table with fewer rows gives shorter openings. The table is made of *blocks*, one for each hash call, and most of a block is taken up by BLAKE3's additions. Its XORs and rotations are free, because they only form XORs of bits that are already stored. We call such an XOR a *linear form*.

Of the additions in a compression, 112 have three terms: $o=a\boxplus a'\boxplus m$, where $\boxplus$ is addition modulo $2^{32}$ and we keep $+$ for XOR. The format page treats them as a carry-save adder does. The sum of three numbers is their XOR plus twice their bitwise majority $v$. So a narrow block stores $v$, checks it with one product per bit, and is left with an addition of two terms. In the 81 kB variant, these majorities fill 14 of the table's 52 rows.

But a majority is only one product away from the bits that we already have:

```math
v=(a+m)(a'+m)+m.
```

Why store it? We can write that product into the constraint that uses it. Let $s=a+a'+m$, let $y=2v$ be $v$ shifted up one place, and let $c=s+y+o$ be the carries of $s\boxplus y$. The constraint on bit $t$ is

```math
(s_t+c_t)(y_t+c_t)=c_t+c_{t+1}.
```

With $y$ of degree two, this looks as if it had degree four. But $y$ cancels in the second factor, which is just $s_t+o_t$. So the degree is three.

We pay for the higher degree with longer sumcheck messages. On the shape of the 81 kB variant's mergeable proof, the front would send 86 more elements, or 2.1 kB, while its 48 opened columns would each lose 14 words, or 5.4 kB in all. Shorter columns are also quicker to encode, and take fewer hash calls to verify.

The extra proving work comes in rounds N1 and N2. Between them they cover three quarters of the constraints, and one of those quarters goes from two factors to four, at degree 3. Counting extensions and products, we expect these rounds to take about twice as long. For the 128 kB variant, they make up 7 to 8% of [a merge's proving time](../../code/short-proofs/plain-hash-calls/front_share.out), a third of which [our model attributes](../../code/short-proofs/plain-hash-calls/calls.out) to blocks. A block thus becomes about a fifth more expensive, and the search of Section 5 charges a quarter. At equal modeled time, cubic constraints then cut about 6 kB from each proof of the 128 kB variant, and 2 and 3 kB from those of the 81 kB variant. With no rise in cost, the mergeable proofs [would shrink by](../../code/short-proofs/plain-hash-calls/sizes.out) 7.5 and 4.3 kB; with a rise of a half, the saving would vanish.

Trading stored values for degree is a familiar move. [Ben-Sasson](https://eprint.iacr.org/2021/582) describes it for the hash in ethSTARK, and [Setty, Thaler and Wahby](https://eprint.iacr.org/2023/552) show that with sumcheck a higher degree need cost the prover only field operations. For the parts that we adapt, see the binary adder of [Diamond and Posen](https://eprint.iacr.org/2023/1784) and the zero check of [Gruen](https://eprint.iacr.org/2024/108).

### The constraints

The stored sums of a narrow block move to words 56–165, and words 0–55 are left out. Take a shape with $\kappa_0\ge 5$, so that these words fill whole rows of the table, namely those below $56/2^{8-\kappa_0}$. These rows are zero and are not committed. Words from 166 on, the glue constraints between blocks, the ids and the wide blocks do not change.

The bit constraints of a block have indices $(i,j)$, with $`i<64`$ and $`j<256`$. Each has three linear forms $A,B,C$, which are the entries at $(i,j)$ of $\mathsf{A}z_u,\mathsf{B}z_u,\mathsf{C}z_u$, for the block's bits $z_u$. Split the indices into four quarters, by writing $j=64g+n$ with $`n<64`$. The quarter $g=0$ will hold the cubic constraints, and $g=1,2$ the ordinary ones. The quarter $g=3$ constrains nothing. We use its forms to supply the two factors of each majority,

```math
P_{i,n}=A_{i,192+n},\qquad Q_{i,n}=B_{i,192+n},
```

so that no new matrix is needed. Both are zero at $n=0$ and $n=32$, and by convention at $n=64$. The matrix $\mathsf{C}$ is zero at $g=3$, and at $g=0,3$ all the forms with $i\ge 56$ are zero. The format page's condition (bits) becomes:

**(bits′)** At $g=1,2$ we require $AB=C$, and at $g=0$ we require

```math
E_{i,n}:=AB+C+(B+1)P_{i,n}Q_{i,n}+P_{i,n+1}Q_{i,n+1}=0.
```

Each $`i<56`$ takes two of the three-term sums. Bit $`t<32`$ of sum number $2i+h$, for $`h<2`$, lies at $n=32h+t$. Take the linear forms $\mathsf{p}=a+m$, $\mathsf{q}=a'+m$ and $r=o+a+a'+m$, and read bits of index $-1$ as zero. Then $`P_{i,n}=\mathsf{p}_{t-1}`$ and $`Q_{i,n}=\mathsf{q}_{t-1}`$, and the other forms are these.

| Bit | $A$ | $B$ | $C$ |
| --- | --- | --- | --- |
| $`t<31`$ | $`o_t+m_{t-1}`$ | $r_t$ | $`m_{t-1}+m_t+r_t+r_{t+1}`$ |
| $t=31$ | $0$ | $`\mathsf{p}_{30}`$ | $r_0$ |

The constraints of the two-term sums move to $j=64,\ldots,119$, and those at $j\ge 168$ move to $j-48$.

**Lemma (cubic blocks).** Lemma 1 of the format page holds under (bits′), except for its last sentence, that every wire is a linear form. Dropping the majorities $v$ is a bijection from the blocks that satisfy (bits) to those that satisfy (bits′).

*Proof.* Define $v=\mathsf{pq}+m$, which is the majority of $a,a',m$, and put $y=2v$ and $c=r+y$. Since $`y_t=P_{i,n}Q_{i,n}+m_{t-1}`$, the constraint for $`t<31`$ reads $`(o_t+y_t)r_t=c_t+c_{t+1}`$. This is the format page's constraint on the carries. The constraint for $t=31$ reads $c_0=0$, because $`(\mathsf{p}_{30}+1)\mathsf{p}_{30}=0`$, $`P_{i,n+1}=0`$ and $y_0=0$. And the format page's constraints on a stored $v$ force just the value that we defined. ∎

### The front

A cubic constraint holds two majority products, its own and its neighbor's. Fortunately the front begins by adding up 64 neighboring constraints, with the weights $\mathsf{x}^n$. In that sum we can hand the second product back to the neighbor, with a factor $\mathsf{x}^{-1}$. Put $\varkappa=1+\mathsf{x}^{-1}$. Since $`P_{i,0}=P_{i,64}=0`$,

```math
\sum_{n<64}\mathsf{x}^nE_{i,n}=\sum_{n<64}\mathsf{x}^n\big(AB+C+(B+\varkappa)P_{i,n}Q_{i,n}\big).
```

So the sumcheck needs only one new term, and never has to look at a shifted table.

From here on, $c$, $r_e$ and $y_e$ are the front's running value and challenges again. The front checks the bit constraints in its *lane 0*, through tables $a_0,b_0,c_0$ that interpolate $A,B,C$ in the index $i$. Define $p_0,q_0$ in the same way, from $P,Q$ at $g=0$ and as zero at the other $g$, and read $a_0,b_0,c_0$ as zero at $g=3$. Lane 0 becomes $a_0b_0+c_0+(b_0+\varkappa)p_0q_0$, and the rounds change as follows.

- **N1**, of degree 189. Send $`R_0,\ldots,R_{125}`$, draw $z$, and set $`c=\sigma_6(z)\big(\sum_{i<64}R_iz^i+(\sigma_6(z)+1)\sum_{i<62}R_{64+i}z^i\big)`$. As before, $\sigma_6$ is the vanishing polynomial of the 64 interpolation points.
- **N2 and N3**, of degree 3. Each round sends $h_1,h_2,h_3$. A round of N2 adds $`\sum_{d=1}^3(r_e+y_e^d)h_d`$ to $c$, and N3 adds $`\sum_{d=1}^3\lambda_1^dh_d`$.
- **N4**, of degree 10. Also send the two new factors $p',q'$, and after drawing $\alpha$ also add $`(b'_0+\varkappa)p'q'+\alpha^9p'+\alpha^{10}q'`$. The weight $\mathsf{r}$ at $(i,192+n)$ becomes $\alpha^8$ times that at $(i,n)$.

The fold evaluates these weights at its point, as part of the first matrix claim. To their factor for index bits 6 and 7, which hold $g$, it now adds $\big(y_6y_7+\alpha^8(1+y_6)(1+y_7)\big)$ times the product of the point's entries for those two bits.

**Lemma (cubic front).** Lemma 2 and Theorems 1–3 of the format page hold for (bits′) with these degrees, which are all below that of N0. Its Theorem 4 holds given Hypothesis (F) for the changed circuits.

*Proof.* We follow the proof of Lemma 2, and name its moves. In N0, the identity above turns lane 0 at $g=0$ into $`\sum_n\mathsf{x}^nE_{i,n}`$. The $`E_{i,n}`$ are bits, so this sum vanishes only if they all do, and the step is a rewriting (R). The polynomial $`\mathsf{h}^{*}`$ of N1 has degree $3\cdot 63=189$. The 126 polynomials that multiply the $R_i$ inside the parentheses span all degrees below 126, so N1 is again an interpolation (I). N2 and N3 are (I) of degree 3.

N4 opens eight factors by (O), and merges the claims by (M), using each power of $\alpha$ from 0 to 10 once. The two new powers come from $g=3$, where $\alpha^8(\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C})$ gives $\alpha^9P+\alpha^{10}Q$. Pads are move (Z), wherever in the table they lie. The rows left out are zero in every table that the extractor considers, and Theorem 2 takes claims with any weights. ∎

Only rounds N0 to N4 change. So cubic constraints combine with the short switch, and serve the same Theorems A and 1′.

### The masks

The hiding page pads each of 140 elements with an entry $G[p]$ of a random row. Each such pad needs a position of its own in the *zone*, the first 256 positions, where all the table's rows are random. With cubic constraints there are 226 elements to pad, more than the zone has positions to spare. So we pad the 126 elements of N1 directly with words of the zone, three words to an element.

Take the short switch, with its added stop, on the shape of the hiding page's Section 3. It has $b=12$ and $\kappa_0=6$, and now rows 14 to 51. Write $`W_{\nu}[p]`$ for the word in row $\nu$ at position $p$.

- Pad $R_i$ by the *triple* $`\sum_{a<3}\mathsf{y}^aW_{49+a}[128+i]`$, where $1,\mathsf{y},\mathsf{y}^2$ is the basis of $F$ over $K$. Its words join the weights $\Gamma'$, each with $\mathsf{y}^a$ times the factor of $R_i$ in $c$.
- L4 takes the pads $G[97..108]$, and the 88 elements from N2 to L2 take $G[109..196]$. The pads of $p'$ and $q'$ have the weights $\lambda_1\alpha^9$ and $\lambda_1\alpha^{10}$.
- Stop T3 reads the words $`56\le j<208`$, and T4 reads rows 16 to 31 in place of the rows below 16. The salt key shrinks with the columns, to $\kappa\in K^{48}$.

**Lemma (cubic masks).** With these changes, Lemma 5 of the hiding page holds, with $\mathsf{G}$ supported on positions 97 to 196. On the zone, $\mathsf{W}$ is supported on positions 64 to 96 and, in rows 49 to 51, on 128 to 253, and $\mathsf{W}'[96]$ is as for the short switch. Its Theorem 6 and Proposition 7 hold with 226 padded elements, 38 rows, and $`90/q<2^{-185.5}`$ in place of $81/q$. So do its Theorem 9, Corollary 10 and Theorems 11–13, under their own hypotheses.

*Proof.* *The identity.* All the $`E_{i,n}`$ are zero, so after the sum over $n$, lane 0 vanishes at the 64 points. The triples pass through N2 to N4 unchanged, and through the later rounds as $\Gamma'$ does. With its pads, the product $`(b'_0+\varkappa)p'q'`$ has degree 3 in $\lambda_1$, and N3 cancels all but its constant term.

*The view.* Theorem 6 lists what the verifier sees in an order where each item is made uniform by masks of its own, and reads no later mask. We now use this order:

1. The masked row $f_1=f+\lambda_3G$, and then $s'$, as before.
2. Each $R_i$, masked by its triple.
3. The elements from N2 to L2, with N4 before N3.
4. The inner product $I$, masked by rows 16 to 31 at position 96.
5. The padded elements of L4.
6. The opened columns, as before.

Once $f_1$ is fixed, an element padded by $G[p]$ contains a nonzero multiple of $f[p]$, so it is masked by rows 16 to 31 at position $p$. These rows hold neither a triple nor the word $`W_{42}[96]`$ that L2 reads. For $p\ge 128$ the element also reads a triple, but that is an earlier mask. The value $I$ and the true values of L4 read the zone only at 64 to 96 and at 128 to 253, where there is no later mask. In particular, the masks of L4 lie where $\mathsf{W}$ vanishes. Proposition 7(a) argues separately for the messages that come before the two unpadded elements at the end of L4. For those, mask $s'$ first, then the $R_i$ by their triples, and then each other element by its own $G[p]$.

*The stops.* For T3, suppose that $`\ell_6\notin\{0,1\}`$ and $\ell_7\ne 1$, which excludes three values where the hiding page excluded one. Then the weights of words 64 to 191 are a nonzero multiple of $`\mathrm{eq}(\ell_{0..5},\cdot)\otimes\mathrm{eq}(y_{8..10},\cdot)\otimes(1,\tau')`$, where $\tau'=\ell_7(1+\ell_6)/(\ell_6(1+\ell_7))$. As $\tau'$ is injective in $\ell_7$, each value of $\tau'$ has probability at most $1/q$. So the bound of Lemma 4(a) of that page applies, and these weights span $F$ except with probability $4.01/q$. T4 excludes eight values of the $\vartheta_e$ in place of seven, and six values of the $`\ell'_e`$. As before, there are 64 bad values for $z$ and one each for $\rho,\lambda_1,\lambda_2,\lambda_3$. In units of $1/q$ these come to $3+4.01+8+6+64+4$. Lemma 4(b) adds $4\cdot 2^{-384}$ for the span in T4, which leaves the total below $90/q$. ∎

### Wires that are no longer committed

Every variable of the constraints is still committed before any challenge. But 6,944 wires per hash call, the 31 majority bits and 31 carries of each three-term sum, are no longer linear forms in stored bits. Each is a linear form plus one product of linear forms, and no other sum reads it.

With ideal challenges this does no harm, as the lemmas show. It bears on the step to a real hash. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir for a proof system based on GKR, using uncommitted wires that compute the proof's own challenge. The [recursive design](../systems/recursive-design.md) assumes that no attack of this kind applies to it. Its history and service proofs already leave wires uncommitted, and with cubic constraints so do its narrow proofs. Whether wires that are only one product deep make any difference is open. We have no proof that excludes such an attack with them or without them.

## 8. The calls that are still not plain

The prefixes cover the hashing of the proofs themselves. Two other calls in the recursive design's circuits use no key, and yet are not plain. Each is an assumption of its own, outside the bounds of Section 2.

- **The nullifier's split call.** A nullifier is a hash of a note's key and an epoch. A history proof is handed the chaining value that follows the key, and runs only the last compression for each epoch. So the design treats that compression as a function in its own right. A whole call can take its place if that is chosen at genesis, since the nullifiers' values change: derive a 32-byte key $\mathrm{ka}$ from the note's key by a plain call, and put $`\mathrm{nf}=H(P\,\Vert\,\mathrm{ka}\,\Vert\,\mathrm{epoch})`$. The derivation and the nullifier each take a prefix of their own. As for the service link, the key moves into the message, the constraints fix the chaining words to their value after $P$ and the length to 64, the epoch keeping its 32 bytes, and a line still makes one compression.
- **The signer's long read.** [Our hash-based signer](../signing/recursive-hash-signer.md) reads 64 bytes from one unkeyed call, and takes them all as random.

The whole nullifier call widens the history proof. Nine of the message's 32-bit words enter each of the compression's seven rounds, in place of one. The 56 further sums and the key take a line from 416 words of 64 bits to 448, and from $2^8$ positions for constraints to $2^9$. In the 81 kB variant, at the same grinding, 160 bits [then need](../../code/short-proofs/plain-hash-calls/nullifier.out) 57 strata at the first level in place of 56. The history proof grows by 2 kB, and its verifier from 3,558 hash calls to 3,619. That cuts the reach of a cache step from 17 epochs to 13. It also puts `pay`, the circuit that verifies a history proof for a payment's reads, 39 blocks over its room, so the variant's shapes would have to be retuned.

Outside the circuits, some seeds and keys are still derived by keyed calls. Three options in [the design's specification](../systems/recursive-design-specification.md) also remain on keyed calls: [signing and proving in either order](../../goals.md#r6), the bounded-depth variant's layer of batch proofs for high loads, and smaller block proofs made in other proof systems.

The extraction theorem asks only for a random oracle, so another hash could stand in for BLAKE3, if the circuits compute it whenever they verify a proof. TurboSHAKE128, the twelve-round Keccak sponge of [Bertoni et al.](https://eprint.iacr.org/2023/342), would bring a question of its own. History proofs compute the same permutation, and leave its rounds uncommitted (Section 6 of [the page on inner proofs](recursive-inner-proofs.md)). They would then draw their challenges from it too, which moves them closer to the setting of Khovratovich, Rothblum and Soukhanov.

## 9. What Lean checks

[The Lean files](../../lean/short-proofs/plain-hash-calls) check the algebra of Sections 6 and 7, in three separate parts. The theorem `HashRowRounds.block` says that the cubic constraints of one sum hold exactly when the sum is right. The other two are about one fixed table of bits. By `falseRowBound`, with $P$ zero at both ends, a false bit constraint makes the running claim false and keeps it false in rounds N0 to N4, taken without the terms that ride along. By `table_sound`, a false claim stays false in the short switch, for the true $v_1$. Both hold whatever the prover sends, except in each round for at most as many challenges as the round's degree. They assume that the first 64 powers of $\mathsf{x}$ are independent over $`\mathbb{F}_2`$ and that $\mathsf{H}$ is invertible, and Lean proves both for our field. The files do not model hiding, most of the pads, the hashing of the transcript or the verifier's code.
