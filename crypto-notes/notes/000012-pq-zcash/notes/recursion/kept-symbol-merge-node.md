# Extracting from deep merges with one kept symbol per node

[Tachyon](../../01-tachyon.md) lets [anyone merge proofs and take them apart again](../../goals.md#r26), to any depth, by folding curve commitments. It keeps no bytes for either operation. To prove a post-quantum replacement sound, we have to extract every wallet's witness from the top of a deep pile of merges. Rewinding does that one level at a time, at a cost exponential in the depth. Can keeping some bytes on chain make the cost polynomial?

We start from a design that keeps a few digests of every proof on chain, 128 to 400 bytes for a merge in our examples. To these we add one field element, of about 16 bytes, each time a merge proof is merged again. It is one symbol of a Reed–Solomon encoding of the proof that is about to be thrown away. By rerunning the adversary, an extractor collects more symbols and decodes that proof directly, however deep it lies (Theorem 1).

The theorem is for classical attackers, and it rests on hypotheses about the proof system for a single merge. We derive these from explicit axioms for folding schemes and for hash-based proofs, and show that a six-round merge proof over Keccak meets them (Proposition 17). With that proof, a symbol on each leaf too, the top proofs kept whole, an ideal oracle and the birthday cost for collisions of its 64-byte hash, the bound on the extraction error reaches 1/2 at $2^{113}$ work for one leaf at depth 20. With a bilinear form of the symbol, it does so at $2^{109}$ for 4,096 leaves under at most 4,095 merges, of any shape. For an error of $2^{-20}$ the figures are $2^{96}$ and $2^{97}$. The verifier checks no limit on the number of merges, so such a limit has to come from the ledger. The gain is for deep trees: on shallow, wide ones ordinary rewinding does as well or better.

## Why depth is expensive

In ordinary recursion a circuit computes its own challenge hash. That leaves the random-oracle model, so [extraction is usually assumed](../../07-recursion.md). We can stay in the model by having [validators derive every challenge outside the circuit](native-challenge-aggregation.md). Each proof then has two parts. Its *stub* is one short digest per round, which stays on chain and determines the challenges. Its *body* is the rest, perhaps a megabyte.

Picture the proofs as the *nodes* of a tree, with wallet proofs at the leaves. A merge proves that its children have valid bodies, and then discards those bodies. In the end only the *top* node has one.

To recover a child's body, the usual extractor rewinds the adversary until it has several bodies of the parent, under different challenges. For a grandchild it needs several bodies of the child, and each of those takes several of the top. With the folding scheme that we assume in Section J and 64-byte digests, this *nesting* costs a factor of $c_Y=9$ per level just to reach a single leaf. At depth 20, with constants, that comes to $2^{69}$, on top of the usual factor for the number of the adversary's queries.

## The idea

Pack a body $o$ into the $k$ coefficients of a polynomial $P_o$ over a large field $\mathbb{K}$. When the oracle gives a merge its last challenge, let it also give a random point $a\in\mathbb{K}$. Whoever merges this node into a parent publishes the *symbol* $s=P_o(a)$, and the parent's proof includes the claim that $s$ is right.

Take $k=2$, so that the body is a line and the chain shows one point on it. The extractor rewinds the adversary to the moment when $a$ was drawn, and gives it the same last challenge with a fresh $a$. The node's stub and challenges have not changed, so if they bind the body, the line has not changed either. When this rerun also ends with the node somewhere below an accepted top, the chain shows a second point. If both symbols are true, they give the line. In general $k$ true symbols give the body, and the extractor has never looked inside an ancestor.

But the adversary may lie about $s$. Our only reason to believe a symbol is the parent's proof, which has been discarded too, and extracting it to check each symbol would bring the nesting back. So the extractor does not check. If a fraction $\alpha$ of the symbols that it sees are true, list decoding finds the polynomial from about $k/\alpha^2$ of them, without being told which. The extractor then tests each candidate on the list for validity.

This leaves the nodes whose reruns show a true symbol less than a fraction $\alpha$ of the time. Call them *light*, and look at a highest light node in the original run. Its parent is not light, so we can get the parent's body, and one step of ordinary extraction gives a body of the child that agrees with the symbol. Unless a local step of this kind has gone wrong, then, this run shows a true symbol at a light node, which is just what light nodes rarely do.

To count, let $\varepsilon$ be the probability that some local step goes wrong, and $M$ the probability that one does or that the run has a light node. With at most $D$ merges below the top, the expected number of light nodes is at most $DM$. So

```math
M\le\varepsilon+\alpha DM,
```

and $\alpha=1/(2D)$ gives $M\le 2\varepsilon$, from on the order of $kD^2$ symbols per node. The reduction still takes the step from parent to child, but it always starts from a decoded body or the top's. So it pays the factor for that step once, and not once per level.

Decoding a prover's noisy answers is also how [Dodis, Vadhan and Wichs](https://eprint.iacr.org/2009/041) extract a file from a proof of retrievability. [Szepieniec](https://eprint.iacr.org/2024/1752) uses one evaluation at a random point as part of a commitment, to aggregate STARKs.

## The result

Three refinements turn this sketch into the theorem.

First, merges may overlap, so the nodes form a graph with any number of tops. Anyone may also *cut* a child away from a merge. We give two ways for a parent to refer to its child. In *open mode* a cut leaves the child's public data behind. For a four-round merge of two children that is at least 208 bytes with 32-byte digests, or 336 with 64-byte ones. In *keyed mode* it leaves only a 32-byte hash of those data, under a key that the oracle chose.

Second, a reduction that reruns the adversary is slow, and the $2^{128}$ cost of a collision in a 32-byte digest gives it little room. So we allow a node to have up to $K$ bodies, and ask only that $K+1$ be hard to find. For a generic hash with a wide enough internal state, finding 32 inputs with the same 32-byte digest takes over $2^{251}$ work. The threshold becomes $\alpha=1/(2KD)$.

Third, the local steps become hypotheses, which Section C states in full.

- **(T)** The bodies of the tops are in hand, or can be read from the run except with probability $\kappa$.
- **(U)** A valid body can be recovered from its packing, and $K+1$ valid bodies of one merge with distinct packings solve a hard problem, such as Module-SIS or finding a multicollision.
- **(N)** One step of extraction works, on all edges at once. Given any algorithm that supplies a node's body, an extractor returns the child's body, with $P_o(a)=s$, at about $c_Y$ times the cost. At a leaf it returns the witness. Where it fails, a solver wins with probability at least $1/\vartheta$, apart from an error $\varepsilon_N$. The solver's cost factors are $c_N$ at merges and $c_L$ at leaves.

**Theorem 1 (summary form).** Assume (T), (U) and (N), and use keyed mode with the univariate symbols above. Let one run of the adversary and the verifier take time $T$ and make $Q$ oracle queries, counted as in Section C. Let the graphs that the verifier accepts, with any overlaps and cuts, have fan-in at most $f$ and at most $D$ merges in all below their tops. Let merges have $g$ bits of proof of work in their last round, let $`t_{\mathrm{dec}}`$ be the time of one decoding, and let $W_h$ be the expected work to break the keyed hash (Section A). Put

```math
Q'=Q2^{-g},\qquad\nu=6kK^2D^2,\qquad\Gamma=\nu Q'T+Dt_{\mathrm{dec}}.
```

Then, for any efficiently chosen set of leaves of those graphs, an extractor returns witnesses for all of them at once, except with probability at most

```math
\kappa+2\Big[\varepsilon_N+\vartheta p^{*}+De^{-kKD/43}+\frac{16Q'\nu}{|\mathbb{K}|}+\frac{2QT+fc_Y\Gamma+t_0}{W_h}\Big].
```

Here $`p^{*}`$ is the probability that one explicit solver, which includes the extractor, solves a hard problem. Its expected time is at most $T+(c_N+(K+c_L)fc_Y)\Gamma+t_0$, where $t_0$ does not depend on $\nu$. For a single leaf, $D$ need only count the merges on its path, and $f$ can be replaced by 1.

The quantity to watch is $\nu$, the number of symbols collected for a node. It is multiplied by $Q'$ because a rerun may not use the node at all, as in any rewinding of a Fiat–Shamir proof. The last three terms of the bound pay for an unlucky sample, for repeated points $a$, and for the keyed hash. The depth does not appear, and the verifier checks no limit on it or on $D$. The adversary chooses the graphs, and the theorem promises nothing for a run that exceeds $D$. With no limit but the adversary's queries, the bound for our concrete node reaches 1/2 by $2^{82}$ work (Section E), so a ledger should limit $D$ by other means.

Section E proves a general form, which covers open mode and two ways to improve on $D^2$, each with its own error terms. An extractor that also tries starting up to $\phi$ ancestors higher, and descending from there, pays $kK^2D^{o(1)}$ in place of $\nu$, for fixed $fc_Y$ and a suitable $\phi$. And a *bilinear* symbol, which treats the body as a matrix and multiplies it by a random vector on each side, gives $\nu\approx 14kKD$.

The factor $k$ is needed in at least one simple model. Theorem 2, in Section H, concerns a deep chain of linear folds that hides $k$ symbols and shows one per edge. There a classical extractor needs about $k/2$ runs. That model says nothing about the other factors, and it does not cover short lattice vectors as bodies. [Bernhard, Warinschi and Nguyen](https://eprint.iacr.org/2015/712) prove other limits on rewinding, against adaptive provers.

## What it gains

Section J evaluates the bound for two kinds of node. The first is the hash-based node of Proposition 17, in open mode. It has six rounds, fan-in 2 and a body of 180 kB. A merge keeps 397 bytes of digests and nonces, and a 16-byte symbol for each child, leaves included (Corollary 11). One step of extraction costs a factor of $2^{16}$ here, so nesting loses 8 bits per level: for one leaf it [proves](../../code/recursion/kept-symbol-merge-node/node.py) 114 bits at depth 1 and 40 at depth 10. With symbols the bound gives 113 bits at depth 20 and 104 at depth 1,000. With bilinear symbols it gives 111 at depth 1,000, and 109 for all of 4,096 leaves under at most 4,095 merges.

The second is an assumed folding scheme, with four rounds, fan-in 2 and a 1 MB body. Each merge in a tree keeps 256 bytes of digests if they are 64 bytes wide ($K=1$), or 128 bytes if they are 32 bytes wide ($K=31$), and the symbol adds 16. The leaves and the shape of the graph take further bytes.

Suppose that time $t$ solves a hard problem with probability at most $t/2^{251}$. With $Q=T$, the solver runs for roughly $T^2$ times a factor that we call the *loss*. So the proof keeps about half of the bits that remain of 251 once the loss is paid. The table gives the loss, and then, in bits, the work $T$ at which each of three terms of the bound reaches 1. The smallest figure in a row is the one that counts. We [compute](../../code/recursion/kept-symbol-merge-node/bits.py) them with $g=0$ and without the decoding time, which in these rows is below the time of the reruns once $T$ exceeds $2^{59}$.

| Digests | Extracting | Loss | Solver | 16-byte symbol | Keyed hash |
| --- | --- | --- | --- | --- | --- |
| 64 bytes | one leaf at depth 20, by nesting in open mode | $2^{69}$ | 89 | | |
| 64 bytes | one leaf at depth 20, with symbols | $2^{37}$ | 105 | 95 | 112 or 73 |
| 64 bytes | all leaves under 4,096 merges, with symbols | $2^{54}$ | 97 | 80 | 104 or 68 |
| 64 bytes | the same, with bilinear symbols | $2^{43}$ | 102 | 100 | 109 or 72 |
| 32 bytes | one leaf at depth 20, by nesting in open mode | $2^{170}$ | 39 | | |
| 32 bytes | one leaf at depth 20, with symbols | $2^{57}$ | 96 | 86 | 105 or 69 |

The last column applies only in keyed mode. Its first figure assumes $W_h=2^{256}$ against expected-time algorithms, and its second assumes that strength only against algorithms with a strict time limit. The bilinear row needs an 8 kB point from the oracle, and its decoder adds a failure probability of up to $2^{-51}$ that does not grow with $T$.

So for one leaf at depth 20, with 64-byte digests, our bound gives 95 bits for this fold, against 89 for nesting. In keyed mode, where a cut leaves one 32-byte hash, that row falls to 73 if we assume the keyed hash strong only against strict time.

For folds, nesting is a closer rival than the $2^{170}$ suggests, since widening just the last digest of each merge to 64 bytes brings that down to $2^{74}$. For one leaf, it has the smaller loss below depth 10 with wide digests, and below depth 6 with narrow ones. At fan-in 8, with wide digests, it extracts all 4,096 leaves of a balanced tree at a loss of $2^{32}$. What the symbol buys is a bound for every shape of a given size, long chains included.

## Where it stops

Our concrete node is hash-based and works in open mode, where a cut leaves 509 bytes. Its leaves do not hide a witness, so they serve soundness only. Finding a practical lattice fold that meets the axioms of Section F, or any node that works in keyed mode, is an open problem. Section I says where the candidates fall short. In keyed mode the symbol itself adds only about 1% to a slot's witness if the relation admits inner products of witness parts (Section B), but the parent must also compute the child's other weights.

The same six rounds have another extractor, in [merging and cutting proofs](merging-cutting-proofs.md). It proves a few bits more and leaves only 51 bytes at a cut, but there each merge declares the size of what lies below it, and the verifier enforces a cap.

Nor do we show a gain in cost over ordinary recursion. The symbol adds no round, and [computing it](../../code/recursion/kept-symbol-merge-node/symbol.c) takes 0.4 to 3.5 ms, depending on the field and the packing. But a parent still proves its child's whole check, which is 1,493 calls of the Keccak permutation in our node. Validators derive the challenges of every node, so their work is linear in the size of the graph.

The extractor's time also carries over to any argument that uses the extracted witnesses. For a ledger that relies on the collision resistance of a 256-bit hash, this reduction proves only 30 to 50 bits with the assumed fold (Section J). The figures for our concrete node carry over only to a ledger whose hashes are about as strong as the node's 64-byte one.

There are other routes to depth. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses almost nothing when circuits may call the oracle and the extractor need not rewind, and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) build hash-based accumulation with such an extractor. [Chen](https://eprint.iacr.org/2025/1905) keeps the challenge hash out of circuits and folds many statements at once, and [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) build multi-hop batch arguments from LWE. In these notes, [keeled nodes](keeled-escrow-nodes.md) are a hash-based design that extracts at any depth from encrypted witnesses, under hypotheses of its own.

## A. The model

We leave the proof system of a single node abstract, and fix only how nodes use the oracle and refer to one another. Logarithms are to base 2, and oracle inputs are typed and injectively encoded.

### The oracle and the hard problems

$G$ is a random oracle. Parties evaluate it on bytes that they hold, and no proved relation evaluates it. So a hash that stands for $G$ has to act as an oracle independent of the hashes that the relations compute. The relation of Proposition 17 computes Keccak, so its $G$ should be built on another primitive.

We fix a list of search problems, such as finding collisions or multicollisions of a concrete hash, or short kernel vectors of a uniform public matrix (SIS or Module-SIS). A *solution* is an efficiently checkable solution of any one of them, and the time of an algorithm includes checking its output. Following [Rogaway](https://eprint.iacr.org/2006/281), we assume hardness only for the explicit solver that we build, stopped early or repeated.

That solver runs in expected time, which matters for concrete bounds, as [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) discuss. So we need two measures of hardness. The list has *level* $W$ if strict time $t$ finds a solution with probability at most $t/W$. It has *work factor* $W$ if the same holds for expected time $t$.

**Lemma 1 (strict and expected time).** At level $W$, an algorithm of expected time $t$ finds a solution with probability at most $2\sqrt{t/W}$. If the instances are fixed and not sampled, the probability is also at most $4t/W$, so level $W$ gives work factor $W/4$.

*Proof.* Stop the algorithm at time $\sqrt{tW}$. By Markov's inequality this changes the outcome with probability at most $\sqrt{t/W}$, and the stopped algorithm wins with probability at most $\sqrt{tW}/W$. For fixed instances, let $p>0$ be the success probability. Repeating with fresh randomness succeeds in expected time $t/p$. Stopping that at time $W/2$ gives $1-2t/(pW)\le 1/2$. ∎

Keyed mode also uses a concrete keyed hash $`h_{\mathsf{k}}`$, which has $\lambda_0$-bit keys, takes time $t_h$ and does not call $G$. We assume [Halevi and Krawczyk](https://doi.org/10.1007/11818175_3)'s *enhanced target-collision resistance*, in the form that [Reyhanitabar, Susilo and Mu](https://eprint.iacr.org/2009/051) give. The solver outputs $z$, receives a uniform key $\mathsf{k}$, and wins with any $(\mathsf{k}',z')\ne(\mathsf{k},z)$ such that $`h_{\mathsf{k}'}(z')=h_{\mathsf{k}}(z)`$. $W_h$ is the work factor of this game, for the whole function, on the inputs to which we apply it. For an ideal $h$ a birthday search does not help, since the key arrives only after $z$ is chosen. A real one has to use the key in every call (Section I).

### Nodes and their queries

Consensus fixes a finite table of *identifiers*, one for each type of node. An identifier $\mathrm{id}$ says whether the node is a *leaf* or a *merge*, how many *slots* it has for children (at most $f$, where $f\ge 2$), and which identifiers each slot admits. It also fixes all public parameters, the number $R$ of rounds, the challenge sets, the algorithms below, and *grinding* lengths $g_1,\ldots,g_R$, which are the bits of proof of work in each round. A merge identifier may admit itself. No node declares a height, and there is no cap on depth.

All merge identifiers share a finite field $\mathbb{K}$, integers $k\ge 2$ and $K\ge 1$, and one of two forms of symbol. A *word* is a vector $u\in\mathbb{K}^k$, and its symbol is $P_u(a)$, at a point $a$ from a set $\mathbb{A}$.

- In the *univariate form*, $\mathbb{A}=\mathbb{K}$ and $`P_u(a)=\sum_{i<k}u_ia^i`$.
- In the *bilinear form*, words are the $k_1\times k_2$ matrices supported on a fixed set of $k$ cells, $\mathbb{A}=\mathbb{K}^{k_1+k_2}$, and $`P_u(a',a'')=a^{\prime\top}u\,a''`$.

A node has an identifier, an *input* $\mathrm{in}$ and a *stub* $(\delta_1,\ldots,\delta_R)$ of short strings. Its queries are

```math
q_i=(\mathrm{id},\mathrm{in},\delta_1,\ldots,\delta_i),\qquad i=1,\ldots,R.
```

The answer $G(q_i)$ consists of independent *blocks*: $g_i$ grinding bits and a challenge $\rho_i$. For a merge, $G(q_R)$ has one more independent block, the point $a$. It is uniform in $\mathbb{A}$ and is not expanded from a seed, so an extractor can set it to any value and leave the rest of the answer alone. Each $\rho_i$ is exactly uniform on its set too. We identify a node with its last query $q_R$, and call $(\mathrm{id},\mathrm{in})$ its *class*.

A hash gives bits, and our bounds have no term for turning them into uniform elements. Rejection sampling, from a separate stream for each block, needs none, and an extractor sets $a$ by overwriting the accepted draws. If an answer instead holds $n$ integers, each reduced from a string with $t$ more bits than its range needs, then it is within $n2^{-t}$ of an exact one, and $Qn2^{-t}$ is added to the extraction error. Short draws are costly. The last challenge of Proposition 17 picks one of 640 columns in each of 32 sets, and reducing 10 bits each time could [multiply](../../code/recursion/kept-symbol-merge-node/node.out) that round's error by $1.25^{32}=2^{10.3}$.

### How a parent refers to a child

Every node has a *statement* $x$. For a leaf, $x$ is a statement of a relation $\mathcal{R}$ that does not use the oracle, and $\mathrm{in}=x$ in full. A merge's statement depends on the mode, as we will see shortly.

A node's *record* is what its body is checked against:

```math
\mathrm{rec}=(q_R,\rho_1,\ldots,\rho_R,\mathrm{nat}).
```

The *derived values* $\mathrm{nat}$ are computed outside the circuit. They are an efficient function of $(\mathrm{id},x,\rho_1,\ldots,\rho_R)$, of fixed length.

An *entry* is what a parent knows of a child. It is $z=\mathrm{rec}$ for a leaf identifier, and $z=(\mathrm{rec},a,s)$ with $s\in\mathbb{K}$ for a merge identifier. A *link query* is $(\mathrm{link},z)$, and we write $G(z)$ for its $\lambda_0$-bit answer. The input of a merge is $`\mathrm{in}=(\mathrm{in}_1,\mathrm{in}_2,\ldots)`$, with one *link value* $`\mathrm{in}_l=\mathrm{lv}(z_l)`$ for each slot $l$. Consensus fixes one of two modes.

- In *open mode*, $\mathrm{lv}(z)=G(z)$. A relation cannot recompute this, so the statement carries the entries: $x=(\mathrm{in},z_1,z_2,\ldots)$. Derived values may then depend on the children's challenges.
- In *keyed mode*, $`\mathrm{lv}(z)=h_{G(z)}(z)`$ and $x=\mathrm{in}$. The parent's relation takes the key and the entry as witnesses and recomputes $h$. It must also compute everything that is derived from the child's challenges.

Records and entries have fixed length, so statements do not grow with the subtree. In particular, a leaf identifier fixes the length of $x$. Statements of several sizes can have one identifier per size, which reveals the size and makes longer entries for the parent to hash. Or $x$ can be a hash, at the loss that Section J gives for application hashes.

Every identifier also names the mode, $h$, the form of symbol, and a tag for the table and the network. Every query and entry contains an identifier, and so binds these choices.

### Bodies and witnesses

A *body* $o$ is *valid* for a record if $\mathrm{Check}(\mathrm{rec};o)$ accepts, where Check is one efficient predicate that does not call $G$. Check is the relation that parents prove. Any bounds in it are those that a parent proves, which may be looser than those that an honest prover meets. For merges, an efficient map $\mathrm{pk}$ packs bodies into words, and $P_o$ means $`P_{\mathrm{pk}(o)}`$.

A body $o$ *fits* an entry $z$ in slot $l$ if the slot admits the identifier in $z$, the body is valid for the record in $z$, and, when that identifier is a merge, $P_o(a)=s$.

A node claims to know a *slot witness* for each of its slots. For slot $l$ of a merge in open mode, this is a body that fits $z_l$. In keyed mode it is a triple $(\mathsf{k}',z',o)$ such that $`h_{\mathsf{k}'}(z')=\mathrm{in}_l`$ and $o$ fits $z'$. A leaf has one slot, whose witness is a $w$ with $(x,w)\in\mathcal{R}$.

## B. Merging, cutting and verifying

What gets published is a *merge graph*: a finite directed acyclic graph of *presented* nodes. Each keeps its identifier and stub, and a leaf also keeps $x$. A slot of a merge is either *active* or *cut*. An active slot holds a pointer to a child, together with $s$ if the child is a merge. A cut slot holds a *leftover*, which is an arbitrary entry in open mode and an arbitrary link value in keyed mode. One node may be presented several times, with different cuts.

Nodes presented without a parent are *tops*. They come with their bodies, or with one *final proof*, which uses separate oracle tags and whose statement lists their records in full.

Each identifier comes with a prover. It takes $x$ and a witness for every slot, queries $G$, and returns a valid body and a stub whose grinding bits are all zero. There are three operations.

- **Merge** takes children with valid bodies $o_l$. It derives their records and points, computes $`s_l=P_{o_l}(a_l)`$ for each child that is a merge, forms the entries and link values, and runs the prover. It keeps the new body and forgets the $o_l$. An unused slot repeats a child that it admits.
- **Cut** replaces an active slot by its leftover, and drops whatever is no longer reachable. It needs no proving.
- **Verify** derives entries, link values, records and points from the bottom up. It checks that identifiers are admitted and grinding bits are zero, and it checks the tops' bodies or the final proof.

The symbol belongs to the edge, so two parents of one child may hold different values of $s$. In a tree there is one symbol for each merge other than the top.

**Lemma 2 (basic properties).**

- (a) If the provers are complete, merging valid children of admitted types gives an accepted merge graph, at any depth and with any overlaps and repeats.
- (b) Cut keeps Verify accepting.
- (c) Let $\mathbb{K}$ have basis $(\psi_j)$ over a subfield $\mathbb{F}$, and let the coordinates $`y_{i,j}`$ of $`\mathrm{pk}(o)_i`$ be $\mathbb{F}$-affine in the parent's witness variables. For given $(a,s)$, the claim $P_o(a)=s$ is one affine claim on these variables, with weights in $\mathbb{K}$. In the univariate form with $k=2^m$, the weight of $`y_{i,j}`$ is a product of $m+1$ factors, one for each bit of $i$ and one for $j$.
- (d) Everything that Merge outputs is an efficient randomized function of the children's public data, their bodies and $G$.

*Proof.* (a) The $o_l$ fit their entries by the choice of $s_l$, and in keyed mode $(G(z_l),z_l,o_l)$ is a slot witness. (b) The parent's input and statement are unchanged, and so are all remaining queries and checks. (c) $P_u(a)$ is $\mathbb{K}$-linear in $u$, with $`u_i=\sum_j\psi_jy_{i,j}`$, and $`a^i=\prod_{n<m}(1+i_n(a^{2^n}-1))`$ for the bits $i_n$ of $i$. (d) This holds by construction. ∎

Part (d) says that merging reveals nothing beyond what the wallets handed to the merger. A simulator for the leaves, stub and body, also simulates all merge graphs and symbols, with the same error and the same kind of hiding. Symbols stay on chain forever, though, and this argument covers observers with unlimited time only if the leaves are simulated statistically.

Part (c) is about the cost of proving a symbol, and Theorem 1 does not use it. In open mode, when $\mathbb{K}$ extends the parent's field and the packing is affine, the symbol is one more affine claim with public weights.

In keyed mode $a$ is part of the parent's witness, so the claim is no longer affine, and the relation has to compute the weights. The cost depends on the equations that the relation may use. With one product per equation, Horner's rule adds $k$ elements of $\mathbb{K}$ per child, as many as the child's word has. A fold (Section F) spreads a slot over several columns, and these products double their number. For the shape of Section J, going from 8 columns to 16 adds one bit to the loss.

An equation may instead be an inner product of two parts of the witness, as in [LaBRADOR](https://eprint.iacr.org/2022/1341). Then put $n=\lceil\sqrt{k}\,\rceil$. The witness gains the $n$ powers $a^j$ and the $n$ powers $a^{nj}$, each a product of two earlier ones, and the $n$ sums $`y_j=\sum_{i<n}u_{nj+i}a^i`$. The claim is $s=\sum_jy_ja^{nj}$. That is $3n$ elements per child, or [768 at $k=2^{16}$](../../code/recursion/kept-symbol-merge-node/bits.py), about 1% of the word. So for such a relation the symbol is no obstacle to keyed mode. But the parent must compute the child's other weights too. Those that are products over two or three indices cost as little, and Section G ends with a node whose weights cost too much.

Bodies that still await a final proof are not on chain. If one is lost, the wallets prove their leaves again and the merges are redone.

## C. The game and the hypotheses

### The main run

The extractor starts from one ordinary execution, the *main run*, which has four steps.

1. An adversary $\mathcal{A}^G$, which contains all honest parties, outputs merge graphs.
2. Verify runs on them.
3. An efficient deterministic *selector* names a set, possibly empty, of presented leaves of accepted graphs.
4. A procedure Top reads steps 1 and 2. It returns $\bot$, or a valid body for every top of an accepted graph.

The *history* $\xi$ is the sequence of all randomness and oracle answers in the run. Any sampled problem instances come before all queries. $G$ is sampled lazily, no party programs it, and repeated queries are answered from the log. We add queries where needed, so that $`q_1,\ldots,q_{i-1}`$ are always asked before $q_i$, and the node queries inside an entry $z$ before the link query on $z$.

$Q$ bounds the *original* queries, those that $\mathcal{A}$ and Verify make before we add any. $T$ bounds the strict time of the main run, Top included, plus the bookkeeping that goes with a run. That means computing and comparing all link values, the walk below, and the local work after one rerun: Check, $\mathrm{pk}$, fetching Top's bodies, openings, comparisons and building a solution.

### A link names one older child

We want a link value to name a single child, which was complete before its parent began. Two events express this. *Unique* says that logged link queries on different entries have different link values. *Ordered* says that no logged link query has its link value among the input components of an older query of a merge.

For a query of a merge, the *logged entry* of slot $l$ is the first $z$ with $`\mathrm{lv}(z)=\mathrm{in}_l`$ whose link query is older than the merge's $q_1$, if there is one.

**Lemma 3 (links).**

- (a) In open mode, Unique or Ordered fails with probability at most $(f+1)Q^22^{-\lambda_0}$.
- (b) In keyed mode, Unique fails with probability at most $QT/W_h$, and Ordered with probability at most $fQ^22^{-\lambda_0}+2Q(T+fQt_h)/W_h$.
- (c) Assume Unique and Ordered, and let Verify have computed $\mathrm{lv}(z)=y$. Then $z$ is the logged entry of every slot $l$ of every logged merge query with $`\mathrm{in}_l=y`$, and the node queries inside $z$ are older than that merge's $q_1$.

*Proof.* An original query brings at most one input, with at most $f$ components, and at most one link query. For (a), each of at most $Q$ fresh link answers is uniform and must avoid at most $(f+1)Q$ values.

For (b) we build $Q$ solvers against $h$. Solver $j$ performs the main run, submits the entry $z$ of the $j$-th fresh link query, and uses the key $\mathsf{k}$ that it receives as the oracle's answer. This simulation is perfect. For Unique, it finishes the run and compares $`h_{\mathsf{k}}(z)`$ with all logged link values. If Unique fails then some solver wins, and each takes time $T$.

For Ordered, let $\mathcal{V}$ be the set of older input components, of which there are at most $fQ$. The solver need not know a preimage of any of them, so a hit is not yet a collision. Let $p_y$ be the probability over $\mathsf{k}$ that $`h_{\mathsf{k}}(z)=y`$. The values in $\mathcal{V}$ that exactly one key hits have total probability at most $fQ2^{-\lambda_0}$ per query. If $`h_{\mathsf{k}}(z)=y\in\mathcal{V}`$, the solver draws keys until $`h_{\mathsf{k}'}(z)=y`$ again, which takes $\sum_yp_y/p_y\le fQ$ tries in expectation. If at least two keys hit $y$, then $\mathsf{k}'\ne\mathsf{k}$ with probability at least $1/2$, and $(\mathsf{k}',z)$ wins. Sum over $j$.

For (c), the link query on $z$ is logged. By Ordered it is older than $q_1$, which contains $y$, and by Unique no other entry has this value. The node queries inside $z$ are older still, by our convention. ∎

### From a tangled graph to a forest

A node may have several parents, and two nodes of one class may share their first few queries. Rewinding is simpler in a forest in which each query belongs to at most one node. The *walk* builds such a forest by choosing one *representative* of each class, breadth first.

Call slot $l$ *active for a class* if it is active at some presented node of that class in an accepted graph. Its *entry* and *child* are those of the first such node. The walk starts with the tops, in order. The first top of a class is that class's representative, and we call such a representative *top*. The walk then takes each representative $p$ in order, and each slot $l$ that is active for the class of $p$. If the slot's child $c$ is of a class not yet met, $c$ becomes the representative of that class, and we set $\mathrm{par}(c)=(p,l)$, with the slot's entry. All other edges are ignored. So a slot that is cut at $p$, but active at another node of the same class, is extracted from $p$.

The *targets* are the representatives of the classes of named leaves. A merge is *needed* if it is an ancestor of a target under $\mathrm{par}$. For $D,b\ge 1$, the *size condition* $(D,b)$ says that at most $D$ needed nodes are not top, and that each needed node has at most $b$ children under $\mathrm{par}$ that are needed or are targets.

**Lemma 4 (walk).** Assume Unique.

- (a) Every class presented in an accepted graph has one representative, $\mathrm{par}$ is a forest, and different representatives share no query.
- (b) The entry of $\mathrm{par}(c)=(p,l)$ holds the record and point that Verify derived for $c$, and has link value $`\mathrm{in}_l(p)`$. In open mode it is the $z_l$ in the statement of $p$.
- (c) The size condition holds with $b=f$ and any $D\ge 1$ that bounds the number of distinct merge nodes presented below tops in accepted graphs. That number is at most $Q$. For one named leaf, joined to a top by an active chain of $d$ merge nodes, the top included, it holds with $b=1$ and $D=\max(1,d-1)$.

*Proof.* Verify evaluates $\mathrm{lv}$ on the entry of every active slot, and in open mode on the entry of every slot. Nodes of one class have one input, so by Unique they have the same entry wherever Verify holds one. An entry contains the $q_R$ of its child. This gives (b), and shows that every active edge of an accepted graph is an edge of the walk's graph on classes. So every class is met, at its distance from the top classes, which gives (c). A parent is met before its child, so $\mathrm{par}$ is a forest. Every query contains its class, so representatives share none. ∎

### Knowledge soundness

An extractor with rewinding access outputs a history, distributed as a real one, and some strings $w$. It *fails* if leaves are named, the size condition holds, and some named statement has no witness among the strings. Verify checks no size, and $(D,b)$ is only a parameter of the analysis.

**Hypothesis (T).** The probability that leaves are named and Top returns $\bot$ is at most $\kappa$.

When the tops come with their bodies, $\kappa=0$. For a final proof whose Merkle trees and challenges come from the oracle, Lemma 4 of [aggregation with challenges derived outside the circuit](native-challenge-aggregation.md) gives $\kappa$ from its round errors.

The *event* $S$ collects what the rest of the proof takes for granted: leaves are named, the size condition holds, Top returns bodies, and Unique and Ordered hold. In keyed mode we drop Ordered from $S$ when part (a) of the general form of Theorem 1 (Section E) is used with $\phi=0$, as it is for the summary form. $S$ can be decided efficiently from $\xi$. We write $`\varepsilon_{\mathrm{lnk}}`$ for the sum of Lemma 3's bounds for the events used.

### Forks

A *fork* is a place to rewind to. Formally, a fork $\sigma$ is a prefix of a history that ends at a fresh node query, together with zeros for that query's grinding bits and values for a fixed subset of its other blocks. The subset is the fork's *kind*. To collect symbols, for example, we fork at $q_R$, fix $\rho_R$ and leave $a$ free. $\Pr[\sigma]$ is the probability that the history agrees with $\sigma$. A *continuation*, which is what we have been calling a rerun, draws the remaining blocks and the rest of the history afresh, at cost at most $T$.

A node *passes through* $\sigma$ if the query at $\sigma$ is one of its queries. Let $x(\sigma)$ be the input of that query, together with the logged entries if it belongs to a merge in open mode. On $S$, at most one representative passes through $\sigma$, by Lemma 4(a), and its statement is $x(\sigma)$, by Lemma 3(c).

The analysis can also read a height from the log. The *height* of a node query is 0 for a leaf identifier. For a merge it is 1 plus the largest height of a node inside a logged entry, or 1 if there is none. Any fork at the query determines it, and under Unique and Ordered it rises strictly along $\mathrm{par}$. In an uncut graph it is the length of the longest path down to a leaf, and after cuts it still counts the parts that were cut away.

The next lemma is how we add up costs and errors over forks. Part (a) says that a rerun from a fork of a real run looks like a real run. Part (b) says that the query bound limits the expected number of forks.

**Lemma 5 (forks).** Fix a kind for each identifier and round. (With several kinds, both parts hold for the sums over all of them, with $\omega(\mathrm{id},i)$ summed over the kinds.)

(a) For non-negative random variables $`X_{\sigma}`$, each a function of a history and fresh randomness,

```math
\sum_{\sigma}\Pr[\sigma]\,\mathbb{E}[X_{\sigma}\text{ on a continuation of }\sigma]=\mathbb{E}\sum_{\sigma\text{ agrees with }\xi}X_{\sigma}.
```

(b) For weights $\omega(\mathrm{id},i)\ge 0$ that depend on a fork's identifier and round,

```math
\sum_{\sigma}\Pr[\sigma]\,\omega\le Q\max_{\mathrm{id}}\sum_i\omega(\mathrm{id},i)2^{-g_i}.
```

In particular, the last-round forks of merges have total weight $\sum\Pr[\sigma]$ at most $Q'=Q2^{-g}$, where $g$ is the least last-round grinding length of a merge. The forks of any one round have total weight at most $Q_0=Q2^{-g_0}$, where $g_0$ is the least grinding length of all.

*Proof.* (a) The blocks of a fresh answer are independent of each other and of the past, so a continuation is distributed as $\xi$ given $\sigma$. (b) An original query causes at most one fresh node query per round, all of one identifier. Given the past, each has zero grinding bits with probability $2^{-g_i}$, and it then agrees with exactly one fork of each kind. ∎

### What we ask of a single node

The first hypothesis says that the adversary cannot keep changing the polynomial as we change the point, and that knowing the polynomial is as good as knowing a body.

**Hypothesis (U).** For every record of a merge: (i) $K+1$ valid bodies with distinct words efficiently give a solution; and (ii) an efficient map Unpk sends $(\mathrm{rec},\mathrm{pk}(o))$ to a valid body, for every valid $o$.

The second is knowledge soundness for one step, in a form that composes. An ordinary extractor gets the parent's body from the adversary, in the main run and in each rerun. Here the adversary does not output that body, so some other algorithm, such as our decoder, has to supply it. We therefore need a way to say which slots to extract, and a way to say where bodies come from.

A *marking* is an efficient deterministic function of $\xi$. Off $S$ it is empty, and on $S$ it outputs *marks* $(v,l)$, where $v$ is a representative and $l$ is a slot of $v$. It marks only merges or only leaves, with at most $b'\le b$ marks per node.

A *supplier* is a randomized algorithm $\mathrm{Sup}(\xi,v)$ that returns, for a marked node $v$, either $\bot$ or a valid body for the record of $v$. It may draw continuations of forks of $\xi$ and, recursively, of the histories so drawn. In doing so it may set the block $a$ to a value of its choice. Its *cost* $O$, which must be finite, is the expected sum, over marked $v$, of the time of one call.

The hypothesis provides an extractor $Y$, and a solver $B$ that wins when $Y$ fails. Both cost a constant times the supplier, plus a fixed overhead. For hash-based nodes (Section G) there are some *weak* cases in which we can promise only that $B$ wins with constant probability. For folds (Section F) there are none, and $\vartheta=1$.

**Hypothesis (N).** There are constants $c_Y\ge 2$ and $`c_N,c'_Y,c_L,\vartheta\ge 1`$, and numbers $`\varepsilon_M,\varepsilon_L,t_Y,t_B,t'_Y,t'_B`$, with the following property. The numbers may depend on $\mathcal{A}$, $Q$, $T$ and $b$, but nothing in this list depends on the marking or the supplier.

For every marking of merges and every supplier, there are algorithms $Y$ and $B$ and a set Weak of pairs $(\xi,v)$. The algorithms are fixed ones, with access to the marking, the supplier and continuations. $Y(\xi,v,l,o)$ returns $\bot$ or a slot witness for slot $l$ of $v$.

The *experiment* draws $\xi$, and a result $o_v$ for each marked $v$. Each $o_v$ is distributed as $\mathrm{Sup}(\xi,v)$, and their joint distribution is arbitrary. The experiment runs $Y$ with fresh randomness for every mark with $o_v\ne\bot$. Marks of one node may share work, provided that each run is distributed as a separate run. Then $B$ reads everything and runs with fresh randomness. Fail is the event that some mark has $o_v\ne\bot$ and $Y=\bot$, and Wk is the event that some $o_v\ne\bot$ has $(\xi,v)\in\mathrm{Weak}$. We require three things.

1. $`\Pr[\mathrm{Fail},\text{ not Wk},\ B\text{ outputs no solution}]\le\varepsilon_M`$.
2. On Wk, given everything but its own randomness, $B$ outputs a solution with probability at least $1/\vartheta$.
3. One call of Sup and one of $Y$, made separately for each mark, take expected time at most $b'(c_YO+t_Y)$ in total. The experiment, after the main run, takes expected time at most $c_NO+t_B$.

The same holds for markings of leaves, with $`\varepsilon_L,c'_Y,t'_Y,c_L,t'_B`$ in place of $\varepsilon_M,c_Y,t_Y,c_N,t_B$. We put $\varepsilon_N=\varepsilon_M+\varepsilon_L$.

## D. Races and readers

The proof needs two tools. A *race* limits what the adversary gains by hiding several things behind one digest, and a *reader* recovers a body from noisy symbols.

### Races

Suppose that one run has given us a value $\tau$, say the message behind a digest, and that we want a rerun with the same value. We could simply wait for it. If $\tau$ has probability $`p_{\tau}`$, the wait takes $`1/p_{\tau}`$ reruns on average, and we face it with probability $`p_{\tau}`$. That is one rerun for every value that the adversary might use, so a million equally likely values cost a million reruns. But for small $K$ this adversary would almost always hand us a $(K+1)$-collision long before the wait was over. If we stop as soon as either thing happens, the average cost is at most $K$ reruns, whatever the probabilities.

In general, take independent *trials* with one distribution. A trial shows nothing, or a pair $(\tau,\iota)$ of a value and a bit. (The bit lets a trial show a value without counting as its return. It is 1 except in one race of Section F.) Let $`p_{\tau}`$ be the probability of $(\tau,1)$. For $`p_{\tau}>0`$, $`\mathrm{Race}_K(\tau)`$ draws trials until one shows $(\tau,1)$, and then it ends with *own*, or until $K$ distinct values other than $\tau$ have been shown, and then it ends with *many*. Write $`\mathcal{N}_{\tau}`$ for its number of trials. Sums run over the $\tau$ with $`p_{\tau}>0`$.

The following is a form of Lemma 1 of [extraction from a tree of lattice folds](release-then-fold-extraction.md).

**Lemma 6 (race).**

- (a) $`\sum_{\tau}\Pr[\mathrm{own}(\tau)]\le K`$.
- (b) For a non-negative function $X$ of a trial, the expected sum of $X$ over the trials of $`\mathrm{Race}_K(\tau)`$ is $`\mathbb{E}[\mathcal{N}_{\tau}]\,\mathbb{E}[X]`$.
- (c) $`p_{\tau}\mathbb{E}[\mathcal{N}_{\tau}]=\Pr[\mathrm{own}(\tau)]`$. So $`p_{\tau}\mathbb{E}[\mathcal{N}_{\tau}]\le 1`$ and $`\sum_{\tau}p_{\tau}\mathbb{E}[\mathcal{N}_{\tau}]\le K`$.
- (d) Let the trials that show $(\tau,1)$ be divided into *challenge classes*, where class $n$ has probability $`p_{\tau,n}\le\mu`$. Then $`\sum_{\tau,n}p_{\tau,n}\Pr[\mathrm{own}(\tau)\text{ in class }n]\le K\mu`$.

*Proof.* (a) Run all the races on one sequence of trials. If the race for $\tau$ ends with *own*, then $\tau$ is among the first $K$ distinct values shown. So at most $K$ races end that way.

(b) Whether trial $j$ is made depends only on earlier trials, so the expected sum is $`\sum_j\Pr[\mathcal{N}_{\tau}\ge j]\,\mathbb{E}[X]`$. The mean of $`\mathcal{N}_{\tau}`$ is finite, since it is at most $`1/p_{\tau}`$.

(c) Let $X$ be the indicator of $(\tau,1)$. Its sum over the race is the indicator of *own*.

(d) Taking for $X$ the indicator of $(\tau,1)$ in class $n$ turns the sum into $`\sum_{\tau,n}p_{\tau,n}^2\mathbb{E}[\mathcal{N}_{\tau}]`$, which is at most $`\mu\sum_{\tau}p_{\tau}\mathbb{E}[\mathcal{N}_{\tau}]`$. ∎

### What a reader does

A *read fork* is a last-round fork of a merge that fixes $\rho_R$ and leaves $a$ free. Such a fork $\sigma$ determines $q_R$, all the $\rho_i$ and $x(\sigma)$, and hence a record $\mathrm{rec}(\sigma)$. Not every continuation shows a symbol, since the adversary may abandon the node. So fix an efficiently decidable event $U$ of the continuations of $\sigma$, of probability $P>0$. On $U$ a continuation is *useful*, and it *shows* a pair $(a,s)$.

Fix a threshold $\alpha>0$. A *reader* with parameters $`(\nu,t_{\mathrm{dec}},\delta_{\mathrm{r}},\kappa_{\mathrm{r}})`$ is an algorithm with two properties.

1. It returns $\bot$ or a valid body for $\mathrm{rec}(\sigma)$, in expected time at most $`\nu T/P+t_{\mathrm{dec}}`$.
2. If the word $u$ of some valid body has $`\pi=\Pr[U,\ s=P_u(a)]\ge\alpha P`$, then it returns $\bot$ with probability at most $`\delta_{\mathrm{r}}+\kappa_{\mathrm{r}}/(P|\mathbb{K}|)`$.

The factors $1/P$ will cancel, as in a race, because we call a reader only from a run that is itself useful.

### Reading univariate symbols

For univariate symbols, the reader is the list decoder of [Guruswami and Sudan](https://doi.org/10.1109/18.782097) ("Improved decoding of Reed–Solomon and algebraic-geometry codes", *IEEE Transactions on Information Theory* 45(6), 1999). We state it for a set of pairs, since two reruns may show different symbols at one point.

**Lemma 7 (Guruswami–Sudan, distinct pairs).** Let $Z\subseteq\mathbb{K}^2$ have at most $\nu$ elements, and let $t,\lambda$ be positive integers with $t^2\ge(k-1)\nu(1+1/\lambda)$. All polynomials of degree below $k$ whose graph contains $t$ elements of $Z$ lie in a list of at most $\lambda t/(k-1)$ members. The list is found by solving $\nu\lambda(\lambda+1)/2$ linear equations and finding the roots of one bivariate polynomial.

*Proof.* Consider the monomials $X^iY^j$ with $`i+(k-1)j<\lambda t`$. The unit squares with lower left corners $(i,j)$ cover the triangle $`\{x,y\ge 0,\ x+(k-1)y<\lambda t\}`$ and stick out of it. So there are more than $(\lambda t)^2/(2(k-1))\ge\nu\lambda(\lambda+1)/2$ monomials. A combination $F$ of them vanishes to order $\lambda$ at $(a,s)$ if $F(X+a,Y+s)$ has no monomial of degree below $\lambda$, and this takes $\lambda(\lambda+1)/2$ homogeneous equations. So some nonzero $F$ vanishes to order $\lambda$ on all of $Z$.

Let $P_u$ pass through $t$ pairs, whose first coordinates are then distinct. At each of them $X$ divides $P_u(X+a)-s$, so $(X-a)^{\lambda}$ divides $F(X,P_u(X))$. This polynomial has degree below $\lambda t$, so it is zero, and $Y-P_u(X)$ divides $F$. The degree of $F$ in $Y$ bounds the list. [Roth and Ruckenstein](https://doi.org/10.1109/18.817522) find all such factors in polynomial time ("Efficient decoding of Reed–Solomon codes beyond half the minimum distance", *IEEE Transactions on Information Theory* 46(1), 2000). ∎

When the reader has to succeed, it can expect $\alpha\nu$ true symbols among $\nu$, and the decoder needs a little over $\sqrt{k\nu}$. So $\nu$ should be a little over $k/\alpha^2$.

**Lemma 8 (univariate reader).** For $`0<\eta\le 0.84`$ and $`\alpha<1`$, (U)(ii) gives a reader with

```math
\nu=\lceil(1+\eta)k/\alpha^2\rceil,\qquad\delta_{\mathrm{r}}=e^{-\eta^2\alpha\nu/32},\qquad\kappa_{\mathrm{r}}=8\nu/\eta,
```

where $`t_{\mathrm{dec}}`$ is the time to run the decoder of Lemma 7 and test its list.

*Proof.* Put $t=\lceil(1-5\eta/16)\alpha\nu\rceil$, $\zeta=(1-5\eta/16)^2(1+\eta)-1$ and $\lambda=\lceil 1/\zeta\rceil$, so that $\lambda=15$ for $\eta=1/2$. On our range $256\zeta=\eta(25\eta^2-135\eta+96)>0$, and $t^2\ge(1+\zeta)k\nu$, so Lemma 7 applies. The reader draws continuations until $\nu$ are useful, which takes $\nu/P$ draws in expectation. It decodes the set of shown pairs, applies Unpk and Check to each member of the list, and returns the first valid body.

A useful sample has $s=P_u(a)$ with probability at least $\alpha$. For the analysis, select such samples at random, so that a useful sample is selected with probability exactly $\alpha$. By the Chernoff bound, fewer than $(1-\eta/4)\alpha\nu$ are selected with probability at most $e^{-(\eta/4)^2\alpha\nu/2}$.

The adversary may favor some points $a$, so we must also count repeats. Since $a$ is uniform given $\sigma$, a useful sample is selected and has $a=y$ with probability $m_y\le 1/(P|\mathbb{K}|)$, where $\sum m_y=\alpha$. So the number of pairs of selected samples with equal $a$ has mean at most $\frac{\nu^2}{2}\sum m_y^2\le\alpha\nu^2/(2P|\mathbb{K}|)$. By Markov's inequality it reaches $\eta\alpha\nu/16$ with probability at most $8\nu/(\eta P|\mathbb{K}|)$. Outside both events the selected samples have at least $t$ distinct points. Then $P_u$ is on the list, and (U)(ii) gives a valid body. ∎

### Reading bilinear symbols

With bilinear symbols we can replace $1/\alpha^2$ by $1/\alpha$. Along a line $a_0+t\mathbf{d}$ in $\mathbb{A}$, the symbol $P_u(a_0+t\mathbf{d})$ is a quadratic in $t$, so three true symbols determine it. On a typical line, $5/\alpha$ useful reruns usually include three true ones, and we can try all triples. The coefficient of $t^2$ is $P_u(\mathbf{d})$, which gives one linear equation in $u$. Allowing for the lines that fail, we take $1.4k$ lines, or $7k/\alpha$ useful reruns.

To tell the right triple from the wrong ones, we pass all the lines through one *base point* $a_0$. The right quadratic has the value $P_u(a_0)$ at $t=0$. A wrong one rarely does, in a large field, because the adversary cannot tell where on the line $a_0$ lies. We do not know $P_u(a_0)$ either, so we first find a short list of candidates for it by a vote. This use of lines follows the local list decoder of [Sudan, Trevisan and Vadhan](https://doi.org/10.1006/jcss.2000.1730).

**Lemma 9 (bilinear reader).** Let $\alpha\le 1/3$, and put $\Lambda=7/\alpha$ if $\alpha\le 1/100$ and $\Lambda=20/\alpha$ otherwise. Let $t_3$ be the time to interpolate one triple and store the result, and $`t_{\mathrm{lin}}`$ the time to solve $\lceil 1.4k\rceil$ linear equations in $k$ unknowns and test one word. Then (U)(ii) gives a reader with

```math
\nu=\frac{7k+1205}{\alpha}+1.4k+241+2^{17}+\frac{130\Lambda^3t_{\mathrm{lin}}}{\alpha^2|\mathbb{K}|T},\qquad\kappa_{\mathrm{r}}=\frac{8200}{\alpha},
```

```math
\delta_{\mathrm{r}}=2^{-133}+2^{-k/47}+\frac{k\Lambda^3}{|\mathbb{K}|},\qquad t_{\mathrm{dec}}=\frac{(1.4k+241)\Lambda^3t_3}{6}+\Big(\frac{18}{\alpha}+2^{-154}\Lambda^3\Big)t_{\mathrm{lin}}.
```

*Proof.* The reader has four steps.

1. Draw continuations until $n_0=2^{17}$ are useful, and estimate $P$ by $P'$, which is $n_0$ divided by the number drawn. Put $m=\lceil 5/(\alpha P')\rceil$.
2. Draw a uniform $a_0$. A *batch* in direction $\mathbf{d}\in\mathbb{A}$ makes $m$ trials, each a continuation with $a=a_0+t\mathbf{d}$ for an independent uniform $t\in\mathbb{K}$. It is dropped if more than $\Lambda$ are useful. Otherwise it *lists* the polynomials $p$ of degree at most 2 through three shown pairs $(t,s)$ with distinct $t$.
3. Run 240 *voting* batches in one uniform direction. The *candidates* are the values $p(0)$ of the $p$ that at least 96 of them list.
4. Run $\lceil 1.4k\rceil$ further batches in fresh uniform directions. For a candidate $v_0$, the first $p$ that a batch lists with $p(0)=v_0$ gives an equation in an unknown word $u'$, namely that $`P_{u'}(\mathbf{d})`$ is the coefficient of $t^2$ in $p$. If a candidate's system has exactly one solution, apply Unpk and Check. Return the first valid body.

For the error, call $P_u(a_0+t\mathbf{d})$ the *true* polynomial of a line, and call a trial true if it shows a pair on that polynomial. Put $M_0=\pi|\mathbb{K}|\ge\alpha P|\mathbb{K}|$. If $\alpha P|\mathbb{K}|\le 8200$ there is nothing to prove, so let $M_0>8200$ and $|\mathbb{K}|>24600$.

*The estimate.* The Chernoff exponents for $P'>1.05P$ and for $`P'<0.95P`$ are $n_0(\ln 1.05-1+1/1.05)>153$ and $n_0(\ln 0.95-1+1/0.95)-1>174$. So $0.95P\le P'\le 1.05P$ except with probability $2^{-220}$. These continuations are independent of the trials of all batches.

*Good lines.* Given $(a_0,\mathbf{d})$, let $\pi'$ be the probability that a trial is true, and $P''$ that it is useful. These are averages over $t$ of functions of the point, with values in $[0,1]$ and means $\pi$ and $P$. The points $a_0+t\mathbf{d}$ are uniform and pairwise independent, so the variances are at most $\pi/|\mathbb{K}|$ and $P/|\mathbb{K}|$. Call the line *bad* if $`\pi'<0.9\pi`$ or $P''>1.1P$. By Chebyshev's inequality this has probability at most $200/M_0$. By Markov's, at most $1/40$ of the directions are bad, except with probability $8000/M_0$ over $a_0$. A bad voting line adds $200/M_0$, and together these give the term $`\kappa_{\mathrm{r}}/(P|\mathbb{K}|)`$.

*One batch on a good line.* The mean number of true trials is at least $5\cdot 0.9/1.05>4.28$. Thin them at random to probability $p_0=\mu_0/m$ with $\mu_0=4.28$. Here $m\ge 15$, so $`p_0<0.29`$. From $\ln(1-p_0)\le-p_0-p_0^2/2$, each of $(1-p_0)^m$, $(1-p_0)^{m-1}$ and $(1-1/m)(1-p_0)^{m-2}$ is at most $e^{-\mu_0}$, the last because $`2-1/\mu_0-\mu_0/2+p_0<0`$. So there are fewer than three true trials with probability at most $`e^{-\mu_0}(1+\mu_0+\mu_0^2/2)<0.1999`$.

A value of $t$ has probability at most $1/(0.9M_0)$ among true trials, so the first three repeat a value with probability below $0.0005$. The mean number of useful trials is at most $5.79/\alpha+1.1$, which is below $5.81/\alpha$ or $6.16/\alpha$ in the two cases for $\Lambda$. By the Chernoff bound the batch is dropped with probability below $0.0001$. So it lists the true polynomial with probability at least $0.799$.

*The vote and the rank.* Voting batches are independent given their line, and summing the binomial tail for fewer than 96 successes in 240 at rate $0.799$ gives less than $2^{-137}$. Outside that event $v_0=P_u(a_0)$ is a candidate.

Now consider the directions of those later batches that list the true polynomial. As long as some word $u'\ne 0$ has $`P_{u'}=0`$ on all of them, fix one. A fresh $\mathbf{d}$ is a root of this nonzero quadratic form with probability at most $2/|\mathbb{K}|$. So, given $a_0$ and the past, the next batch raises the rank with probability at least $0.799\cdot 39/40-10^{-4}>0.777$. The Chernoff bound for fewer than $k$ successes in $\lceil 1.4k\rceil$ batches at this rate is below $2^{-k/47}$.

*False equations.* Take a later batch with $\mathbf{d}\ne 0$. Given $\mathbf{d}$ and the line as a set, $a_0$ is uniform on the line and independent of the $m$ points and all answers. Three shown pairs fix a quadratic function on the line that does not depend on $a_0$. Either it is the restriction of $P_u$, or it agrees with it at two points at most. So the batch lists a false $p$ with $p(0)=P_u(a_0)$ with probability at most $\Lambda^3/(3|\mathbb{K}|)$. Adding $|\mathbb{K}|^{-2}$ for $\mathbf{d}=0$ and summing over at most $1.4k+1\le 1.9k$ batches gives less than $k\Lambda^3/|\mathbb{K}|$. Outside all these events, the system for $v_0$ has the single solution $u$.

*Time.* This bound has to hold for every adversary, even one that shows no true symbols. Step 1 takes $n_0/P$ continuations in expectation, so $\mathbb{E}[1/P']=1/P$ and $\mathbb{E}[m]\le(5/\alpha+1)/P$, for each of at most $1.4k+241$ batches. A batch lists at most $\Lambda^3/6$ polynomials, so there are never more than $40\Lambda^3/96=\Lambda^3/2.4$ candidates.

Usually there are far fewer. Suppose that $P'\ge 0.95P$, that $P''\le 1.1P$ on the voting line, and that $P|\mathbb{K}|\ge 300/\alpha^2$. Call $p$ *popular* if a trial shows a pair on it with probability at least $\alpha P/8$. Two polynomials share at most two values of $t$, so $L=\lceil 18/\alpha\rceil\le 18.34/\alpha$ popular ones would give $1.1P\ge L\alpha P/8-L^2/|\mathbb{K}|>2.25P-1.13P$, which is false.

Any other $p$ has on average at most $0.7$ pairs in a batch, so it is listed with probability at most $0.7^3/6$. After its first listing it needs 95 of at most 239 later batches, which has probability at most $`\binom{239}{95}(0.7^3/6)^{95}<2^{-160}`$, and there are at most $40\Lambda^3$ first listings. Finally, our three suppositions fail with probability at most $2^{-220}+(100+300/\alpha^2)/(P|\mathbb{K}|)$. Since $(100+300/\alpha^2)/2.4\le 130/\alpha^2$, this accounts for the last term of $\nu$. ∎

When $\alpha$ is small, the term $k\Lambda^3/|\mathbb{K}|$ may call for a *second pass*. Running any reader twice gives a reader with parameters $`(2\nu,2t_{\mathrm{dec}},\delta_{\mathrm{r}}^2,(1+2\delta_{\mathrm{r}})\kappa_{\mathrm{r}})`$, since the passes are independent and $(\delta+y)^2\le\delta^2+(1+2\delta)y$ for $0\le y\le 1$.

## E. The depth theorem

The simplest extractor does very little. To reach a leaf, it reads the body of the leaf's parent, takes one step of (N) to the leaf's body, and takes another to the witness. The nodes higher up are left to the solver, whose job is to show that this rarely fails.

If the read does fail, there is another way in: read an ancestor, and *descend* from it by steps of (N). We let the extractor start up to $\phi$ levels higher. Unless a local step goes wrong, it then misses a node only if that node and its next $\phi$ ancestors are all light. Take a highest missed node. We have the bodies of all its ancestors, so all $\phi+1$ of these light nodes show true symbols. That is $\phi+1$ coincidences where the opening's sketch had one. Each has probability at most $\beta=K\alpha$, so now it is $\beta^{\phi+1}$ that must be below about $1/D$.

A larger $\alpha$ means far fewer symbols, while each level of descent costs a factor of $fc_Y$. For the scheme of Section J, with $K=1$ and all leaves under 4,096 merges, going from $\phi=0$ to $\phi=2$ lowers the univariate $\nu$ from $2^{42.6}$ to $2^{26}$, and the loss from $2^{53.8}$ to $2^{44.5}$.

### The extractor and the solver

Fix a reader for a threshold $\alpha$ with $`\beta=K\alpha<1`$, and fix the *descent depth* $\phi\ge 0$. The protocol depends on neither $\alpha$ nor $\phi$.

For a needed node $v_0$, let $`v_{m+1}`$ be the parent of $v_m$, as long as $v_m$ is not top. Let $\sigma_m$ be the read fork of $v_m$, and $\theta_m$ the sequence of $m$ slots that leads from $v_m$ down to $v_0$.

For the probabilities of the coincidences to multiply, the reader at $v_i$ should count only those reruns that keep the whole chain down to $v_0$. So we read at a *position* $(\sigma,\theta)$, which is a read fork with a sequence of $i\le\phi$ slots. Its useful event $U(\sigma,\theta)$ says that $S$ holds and that some needed $v_0$ has $v_i$ defined and not top, with $\sigma_i=\sigma$ and $\theta_i=\theta$. We then say that the history *enters* the position. This $v_0$ is unique, since $\sigma$ fixes $v_i$ and a slot has one child. By Lemma 4(b) the entry of $\mathrm{par}(v_i)$ is $(\mathrm{rec}(\sigma),a,s)$, and the continuation shows this $(a,s)$. $\mathrm{Read}(\sigma,\theta)$ is the reader for this event. It calls no other extractor.

All our marks on merges will be edges $(p,l)=\mathrm{par}(c)$ of the forest. At such an edge, with entry $z$, let $\hat{Y}$ run $Y$ and return the body in its slot witness. In keyed mode, if the witness has $z'\ne z$, it returns $\bot$ instead. So a body from $\hat{Y}$ always fits $z$.

For each $i\le\phi$ with $v_i$ defined, the *descent* $(i,v_0)$ starts from Top's body if $v_i$ is top, and from $\mathrm{Read}(\sigma_i,\theta_i)$ otherwise. It then applies $\hat{Y}$ at $v_i,\ldots,v_1$ in turn. $\mathrm{Get}(v_0)$ runs all these descents, with independent randomness, and returns the first body that it obtains for $v_0$.

Hypothesis (N) gives a $Y$ and a $B$ for each marking and supplier. We call such a pair a *use*, and we need three sorts.

- The *inner use* $(i,\theta)$, for $\theta$ of length $m$ with $1\le m\le i\le\phi$, provides the step that descents from $v_i$ take at $v_m$. For every needed $v_0$ with $v_i$ defined and $\theta_m=\theta$, it marks $v_m$ with the first slot of $\theta$, so $b'=1$. Its supplier is the descent $(i,v_0)$ stopped at $v_m$. This defines the uses for $m=i,i-1,\ldots,1$ in turn. If $b=1$, a needed node has at most one $\theta$ of each length, and we combine the uses with equal $(i,m)$.
- The *edge use* marks $\mathrm{par}(c)$ for every needed node and target $c$ that is not top. Its supplier is Get, and $A(c)$ is the result of its $\hat{Y}$ at that edge.
- The *leaf use* marks the targets. Its supplier is $A$, or Top's body at a top.

The number of uses at merges is

```math
N_{\phi}=1+\sum_{m=1}^{\phi}(\phi-m+1)f^m,\qquad\text{or}\qquad N_{\phi}=1+\phi(\phi+1)/2\ \text{ if }b=1.
```

The *extractor* performs the main run, and stops unless $S$ holds. It then runs the supplier and the $Y$ of the leaf use.

The *solver* $`B^{*}`$ likewise performs the main run and stops unless $S$ holds. It then runs Get once per needed node, the $Y$ of the edge and leaf uses, and the $B$ of every use. It also watches for nodes that change their bodies from one rerun to the next. For each needed $v$ that is not top and has $A(v)\ne\bot$, it runs $`\mathrm{Race}_K(\mathrm{pk}(A(v)))`$ at the read fork $\sigma$ of $v$. A trial is a continuation. If $U(\sigma,\emptyset)$ holds there, with node $v'$, the trial computes $A(v')$ separately, on its own history, and shows $(\mathrm{pk}(A(v')),1)$ unless $A(v')=\bot$. If the race ends with *many*, the solver applies (U)(i). Let $`p^{*}`$ be the probability that $`B^{*}`$ outputs a solution.

### The statement

Let $[\phi]$ be 0 for $\phi=0$ and 1 otherwise. The proof will bound the total cost of Get by $\Gamma$, and that of $A$ by $O_A$, where

```math
\Gamma=\sum_{i=0}^{\phi}c_Y^i\big(f^i\nu Q'T+D\,t_{\mathrm{dec}}\big)+\sum_{i=1}^{\phi}(fc_Y)^it_Y,\qquad O_A=b(c_Y\Gamma+t_Y).
```

It will bound the probability that a local step goes wrong by

```math
\mathrm{Err}=N_{\phi}\varepsilon_M+\varepsilon_L+\vartheta p^{*}+(\phi+1)D\,\delta_{\mathrm{r}}\Pr[S]+\frac{Q'\kappa_{\mathrm{r}}}{|\mathbb{K}|}\sum_{i=0}^{\phi}f^i+\varepsilon_{\mathrm{key}},
```

where $`\varepsilon_{\mathrm{key}}`$ is 0 in open mode and $(QT+O_A+2[\phi]\Gamma)/W_h$ in keyed mode.

**Theorem 1 (general form).** Assume (T), (U) and (N), and take the extractor and solver above. Put $\chi'=\beta^{\phi+1}/(1-\beta)$, and let $\chi=\beta$ for $\phi=0$ and $\chi=\chi'$ otherwise.

- (a) *Count form.* If $`D\chi<1`$, the extractor fails with probability at most $`\kappa+\varepsilon_{\mathrm{lnk}}+\mathrm{Err}/(1-D\chi)`$.
- (b) *Product form.* Let the size condition say instead that one leaf is named and all needed nodes have height at most $d$, where $d>\phi$ and $d\ge 2$. Then $b=1$ and $D=d-1$, and the bound is $`\kappa+\varepsilon_{\mathrm{lnk}}+(1+\chi')^{d-\phi-1}\mathrm{Err}`$. For $\phi=0$ the factor is $(1-\beta)^{-(d-1)}$.
- (c) *Time.* The extractor has expected time at most $`T+c'_YO_A+t'_Y`$. The solver has expected time at most $`t^{*}=T+c\,\Gamma+t_0`$, with $c=(1+[\phi])c_N+(K+c_L)bc_Y$ and $`t_0=KQ'T+N_{\phi}t_B+t'_B+(K+c_L)bt_Y`$.

The summary form is (a) and (c) in keyed mode, with $\phi=0$, $b=f$ and the reader of Lemma 8 at $\eta=1/2$ and $\alpha=1/(2KD)$. Then $\nu=6kK^2D^2$, the factor on Err is 2, and $`\kappa_{\mathrm{r}}=16\nu`$. The exponent in $`\delta_{\mathrm{r}}`$ is $3kKD/128>kKD/43$. Also $`\varepsilon_{\mathrm{lnk}}=QT/W_h`$ and $O_A\le fc_Y\Gamma+t_0$. For a single leaf, Lemma 4(c) gives $b=1$.

### The proof

*Proof.* We bound the time, then the probability that a local step goes wrong, and then the probability of missing a node.

*The cost of descents.* Let $O^{i,m}$ be the expected total cost of all descents $(i,\cdot)$ stopped at $v_m$. A position whose useful event has probability $P$ is entered with probability $\Pr[\sigma]P$, and reading it costs $`\nu T/P+t_{\mathrm{dec}}`$. A fork has at most $f^i$ sequences of length $i$. A history enters at most $D$ positions of that length, one for each $v_0$ that is not top. So Lemma 5(b) gives $`O^{i,i}\le f^i\nu Q'T+Dt_{\mathrm{dec}}`$.

By (N)3, $O^{i,m-1}\le c_YO^{i,m}+f^mt_Y$. As $c_Y\ge 2$, it follows that $O^{i,m}\le c_Y^{i-m}(O^{i,i}+f^it_Y)$ for $i\ge 1$. Hence

```math
\sum_iO^{i,0}\le\Gamma,\qquad\sum_i\sum_{m\ge 1}O^{i,m}\le[\phi]\Gamma,\qquad\sum_i\sum_{m<i}O^{i,m}\le 2[\phi]\Gamma.
```

The first sum is the cost of Get, and the second that of the suppliers of inner uses. We will need the third for the keyed hash.

*Part (c).* By (N)3, all the $A(c)$, run separately, cost at most $O_A$, and (N)3 at the leaves then gives the extractor's time. In $`B^{*}`$ the uses at merges cost $`(1+[\phi])c_N\Gamma+N_{\phi}t_B`$, and the leaf use costs $`c_LO_A+t'_B`$.

That leaves the races. Given $\sigma$, the race for a word $u$ is entered with the probability that a trial shows $(u,1)$, independently of its trials. A trial costs at most $`T+X_{\sigma}`$, where $`X_{\sigma}`$ is the cost of $A(v')$, which forks the trial's own history. By Lemma 6(b, c) and Lemma 5, the races cost at most

```math
K\sum_{\sigma}\Pr[\sigma]\big(T+\mathbb{E}[X_{\sigma}\mid\sigma]\big)\le KQ'T+KO_A.
```

*Light and heavy.* To call a symbol true, we need a short list of words that does not depend on the point $a$ of the main run. The races provide one. Work in the experiment of $`B^{*}`$, and let the extractor share work as $`B^{*}`$ does, which only lowers its time. Give each read fork its own infinite sequence of race trials, drawn in advance, and let $L(\sigma)$ be the first $K$ distinct words that it shows, or all of them if there are fewer. These are words of valid bodies for $\mathrm{rec}(\sigma)$, and if the race at $v$ ends with *own*, then $\mathrm{pk}(A(v))\in L(\sigma)$. The history, and all calls of Read, $Y$ and $B$ outside these races, are independent of the sequences.

A position is *light* if every $u\in L(\sigma)$ has $`\Pr[s=P_u(a)\mid\sigma,U(\sigma,\theta)]<\alpha`$, and *heavy* otherwise. A needed node that is not top is *true* if the $(a,s)$ on its edge in the forest has $s=P_u(a)$ for some $u$ in the list of its read fork. So, given that the history enters a light position, the node there is true with probability at most $\beta$.

*Local failures.* The event Ev says that $S$ holds and that one of four things happens.

1. Read fails at a heavy position that the history enters.
2. Fail holds in some use.
3. The $Y$ of the edge use or of a descent returns a triple with $z'\ne z$.
4. A race at a read fork ends with *many*.

Case 1 has probability at most $`\sum\Pr[\sigma]P\,(\delta_{\mathrm{r}}+\kappa_{\mathrm{r}}/(P|\mathbb{K}|))`$, summed over positions. This gives the fourth and fifth terms of Err.

Let Sol say that $`B^{*}`$ outputs a solution. In case 4 it does, since it holds $K+1$ valid bodies for $\mathrm{rec}(\sigma)$ with distinct words. Let $`\mathrm{Wk}^{*}`$ say that Wk holds in some use. This does not depend on the randomness of any $B$, so (N)2 for the first such use gives $`\Pr[\mathrm{Wk}^{*}]\le\vartheta\Pr[\mathrm{Wk}^{*},\mathrm{Sol}]`$. Outside $`\mathrm{Wk}^{*}`$, by (N)1, cases 2 and 4 have probability at most $`N_{\phi}\varepsilon_M+\varepsilon_L+\Pr[\mathrm{Sol},\text{ not }\mathrm{Wk}^{*}]`$. Together these give the first three terms of Err.

For case 3 we build $Q$ solvers against $h$, as in Lemma 3. Solver $j$ submits the entry $z$ of the $j$-th fresh link query of the main run, uses its key $\mathsf{k}$ as the answer, and finishes the run. If $z$ is the entry of a marked edge $(p,l)=\mathrm{par}(c)$, it computes $A(c)$, and runs every descent that crosses this edge as far as $c$. In $`B^{*}`$ these results are independent given $\xi$, because $A(c)$ uses the descents $(\cdot,p)$, while the others end at $c$ or below it. So solver $j$ reproduces their joint distribution. A triple with $z'\ne z$ has $`h_{\mathsf{k}'}(z')=\mathrm{in}_l=h_{\mathsf{k}}(z)`$, and wins. Different edges of the forest have different children, and hence different entries, so the solvers' expected times add up to at most $QT+O_A+2[\phi]\Gamma$.

Thus $\Pr[\mathrm{Ev}]\le\mathrm{Err}$, on average over the sequences. From here on we fix the sequences, prove the bounds with $\Pr[\mathrm{Ev}]$ in place of Err, and average at the end.

*Without local failures.* On $S$ and outside Ev, three facts hold.

- (i) If Get succeeds at the parent of a needed node $v$, then $A(v)$ is a body that fits the entry, and its race ends with *own*. So $v$ is true.
- (ii) If, for some $i\le\phi$, $v_i$ is top or $(\sigma_i,\theta_i)$ is heavy, then the descent $(i,v_0)$ succeeds. So if $\mathrm{Get}(v_0)$ fails, then $`v_0,\ldots,v_{\phi}`$ are defined, are not top, and are at light positions.
- (iii) If Get succeeds at all needed nodes, then the edge use gives a body to every target that is not top, and the leaf use gives witnesses to all targets. By Lemma 4(a), every named statement is the statement of a target.

Let $M$ be the probability that $S$ holds and that either Ev holds or Get fails at a needed node. By (iii), the extractor fails with probability at most $`\kappa+\varepsilon_{\mathrm{lnk}}+M`$.

*Peeling.* Now we multiply the coincidences, one level at a time. On $S$, let $`\mathcal{C}_i`$ count the needed $v_0$ such that $v_0,\ldots,v_i$ are not top, their positions $(\sigma_0,\theta_0),\ldots,(\sigma_i,\theta_i)$ are light, and $`v_0,\ldots,v_{i-1}`$ are true. Let $`\mathcal{Z}_i`$ count those with $v_i$ true as well, so that $`\mathcal{C}_{i+1}\le\mathcal{Z}_i`$. Off $S$ both are 0.

The point is that the chain below $v_i$ is settled before the $a$ of $v_i$ is drawn. On $U(\sigma,\theta)$ with $i\ge 1$, Lemma 3(c) says that the entry of $`\mathrm{par}(v_{i-1})`$ is the logged entry of the first slot of $\theta$. It lies in the prefix $\sigma$, and so does the answer to the $q_R$ inside it. By induction, all the lower forks, points and symbols of the chain are functions of $(\sigma,\theta)$. So $`\mathcal{C}_i`$ counts the positions that the history enters from a fixed set of light ones, and $`\mathbb{E}\mathcal{Z}_i\le\beta\,\mathbb{E}\mathcal{C}_i`$. Hence

```math
\mathbb{E}\mathcal{Z}_{\phi}\le\beta^{\phi+1}\,\mathbb{E}\mathcal{C}_0.
```

*Part (a).* The difference $`\mathcal{C}_0-\mathcal{Z}_0`$ is at most $D$, and by (i) it is 0 outside the event that defines $M$. So $`\mathbb{E}\mathcal{C}_0\le DM/(1-\beta)`$. On $S$, if Get fails somewhere and Ev does not hold, take a failing node with no failing ancestor. By (ii) and (i), $`\mathcal{Z}_{\phi}`$ counts it. So $M\le\Pr[\mathrm{Ev}]+D\chi'M$.

For $\phi=0$, the argument of the opening does slightly better. Let $M'$ be the probability that Ev holds or $`\mathcal{C}_0\ge 1`$, so that $M\le M'$ by (ii). If $`\mathcal{C}_0\ge 1`$, some node at a light position has a parent that is top or at a heavy position. Outside Ev that node is true, by (ii) and (i). So $`M'\le\Pr[\mathrm{Ev}]+\beta\,\mathbb{E}\mathcal{C}_0\le\Pr[\mathrm{Ev}]+\beta DM'`$. This case uses peeling only at $i=0$, which is why keyed mode can do without Ordered.

*Part (b).* The needed nodes form one chain, with rising heights in $1,\ldots,d$. Let $M_j$ be the probability that $S$ holds and that either Ev holds or Get fails at height at least $j$, so that $M=M_1$. Restrict the counts to $v_0$ of height $j$, which is a condition on $\sigma_0$. There is at most one such node, and by (i) it is true outside the event that defines $`M_{j+1}`$. So $`\mathbb{E}\mathcal{C}_0\le M_{j+1}/(1-\beta)`$, and as in (a), $`M_j\le(1+\chi')M_{j+1}`$. Outside Ev a failing $v_0$ has $`v_{\phi+1}`$ defined, so its height is at most $d-\phi-1$, and $`M_{d-\phi}=\Pr[\mathrm{Ev}]`$. ∎

### Choosing the threshold

A smaller $\alpha$ lowers the factor on Err, which we call $C$, but raises $\nu$ and with it the solver's time. By Lemma 1, the quantity to minimize is $C^2\nu$ if hardness is given as a level, and $C\nu$ if it is given as a work factor.

**Corollary 10 (loss).** Ignore rounding, and all but the leading term of $\nu$. The reader is univariate unless we say otherwise.

- (a) In the count form with $\phi=0$, where $C=1/(1-D\beta)$, the least value of $C^2\nu$ is $16(1+\eta)kK^2D^2$, and that of $C\nu$ is $6.75(1+\eta)kK^2D^2$. For the bilinear reader, if $\alpha\le 1/3$, they are $`47.25\,kKD`$ and $28kKD$.
- (b) In the product form with $\phi=0$, we have $`C^2\nu<e^2(1+\eta)kK^2d^2`$ at $\beta=1/d$, and $`C\nu<e^2(1+\eta)kK^2(d+1)^2/4`$ at $\beta=2/(d+1)$.
- (c) In the count form with $`\phi+1=\lceil\sqrt{2\log_2(4D)/\log_2(fc_Y)}\,\rceil`$, $\beta=(4D)^{-1/(\phi+1)}$ and $\eta=1/2$, we have $C\le 2$ and

```math
\nu\sum_{i\le\phi}(fc_Y)^i\le 4kK^2\,2^{2\sqrt{2\log_2(4D)\log_2(fc_Y)}}.
```

For fixed $fc_Y$, the bound in (c) is $kK^2D^{o(1)}$, and $`N_{\phi}`$ and $\sum f^i$ are $D^{o(1)}$ too.

*Proof.* (a) With $y=D\beta$, we maximize $y^2(1-y)^2$, $y^2(1-y)$, $y(1-y)^2$ and $y(1-y)$, at $y=1/2$, $2/3$, $1/3$ and $1/2$. (b) We have $`(1+\frac{1}{d-1})^{d-1}<e`$ and $`(1+\frac{2}{d-1})^{d-1}<e^2`$. (c) As $fc_Y\ge 4$, we have $`\phi+1\le\lceil\sqrt{\log_2(4D)}\,\rceil\le\log_2(4D)`$, so $\beta\le 1/2$ and $D\chi\le 1/2$. Also $\nu\le 2kK^2(4D)^{2/(\phi+1)}$, and the sum is at most $2(fc_Y)^{\phi}$. Both powers have logarithm at most $\sqrt{2\log_2(4D)\log_2(fc_Y)}$. ∎

If we have no bound on the graphs at all, Lemma 4(c) lets us take $D=Q$ and $b=f$, which removes the size condition. Grinding improves this. Each node that $D$ counts has at least $g$ grinding bits in its last round, all of them zero, and at most $Q$ fresh queries belong to a last round. So by the Chernoff bound $D=2Q'$ serves, except with probability $e^{-Q'/3}$.

Even that is costly. We [compute](../../code/recursion/kept-symbol-merge-node/node.py) ([output](../../code/recursion/kept-symbol-merge-node/node.out)) the bound for the node of Proposition 17 at $Q=T$ and $D=2Q'$, first with symbols on the leaves too (Corollary 11). It reaches 1/2 near $2^{40}$ work with univariate symbols and decoding by elimination, and the symbol's term alone would stop it below $2^{53}$. With bilinear symbols and repeated passes of the reader it does so near $2^{52}$, where $k\Lambda^3/|\mathbb{K}|$ approaches 1. Descent, without symbols on the leaves, raises these to $2^{58}$ at $\phi=3$ and $2^{81}$ at $\phi=1$.

So figures like those of Section J need a limit on $D$ from outside the theorem, such as the bytes that the chain can hold, since every presented node keeps its stub. This $D$ counts the needed nodes in all the accepted graphs of a run together. For all of $2^{32}$ leaves, with symbols on them, $D=2^{33}$ and eight passes of the bilinear reader, the bound reaches 1/2 at $2^{96}$.

### Variants

**A level for the keyed hash.** If $W_h$ is only a level, apply Lemma 1 to each of the $Q$ solvers against $h$. By the Cauchy–Schwarz inequality, each term $t/W_h$, where $t$ is the sum of their expected times, becomes $2\sqrt{Qt/W_h}$.

**A slow Top.** Extracting from a final proof may take far longer than a run, and a reader has no need to repeat it. Let Top be a deterministic function of the history that can be run top by top, in time $`t_{\mathrm{top}}`$ for all tops together. Take it out of the main run and out of $S$. Then Theorem 1 holds with $\kappa$ moved inside Err, and with $`\nu Q'T+t_{\mathrm{top}}`$ in place of $\nu Q'T$.

To see this, add the failure of Top to Ev. At most $f^i$ descents $(i,\cdot)$ start at one top, which bounds $O^{i,i}$. Leaves that are tops add their share of $`t_{\mathrm{top}}`$ to the leaf supplier, and $O_A$ covers that. The other steps use only that $S$ is an efficiently decidable event of $\xi$.

If leaves keep symbols too, the extractor can read a leaf's body directly and save the step from its parent.

**Corollary 11 (symbols on leaves too).** Let leaves also have the block $a$, a packing into words of $\mathbb{K}^k$, read forks, and entries $(\mathrm{rec},a,s)$, which a body fits only if $P_o(a)=s$. Assume (U) for leaves, with the same $K$, so that the readers of Section D serve them too, and assume (N) for these slot witnesses. Let $g$ be the least last-round grinding length of a merge or a leaf. Count targets that are not top as needed nodes in $D$, so that one leaf under a chain of $d$ merges has $D=d$. Then Theorem 1 holds at $\phi=0$, with $d$ in place of $d-1$ in (b), with $c=\max(c_N,c_L)+Kbc_Y$ and $`t_0=KQ'T+t_B+t'_B+Kbt_Y`$, and with extractor time $`T+c'_Y\Gamma+t'_Y`$.

*Proof.* A target that is not top now has a read fork and a position, like any needed node, so Get is defined for it. The leaf use takes Get as its supplier, and the extractor runs only this use. Lemma 5(b) bounds the weight of the last-round forks of merges and leaves together by $Q'$, so the costs $O_M$ and $O_L$ of Get at merges and at leaves add up to at most $\Gamma$. The solver's two uses cost $`c_NO_M+t_B+c_LO_L+t'_B`$. It runs a race at every needed node that is not top, targets included, and these cost $KQ'T+KO_A$ as before. Facts (i) and (ii) hold for targets too, and if Get succeeds at all targets, then outside Ev they all get witnesses. The counts of parts (a) and (b) are unchanged, except that heights start at 0. ∎

### Two baselines

Section J compares Theorem 1 with simpler methods. One is to extract many leaves by extracting each on its own.

**Corollary 12 (union bound).** Let at most $n$ leaves be named, with all needed nodes of height at most $d$, where $d>\phi$ and $d\ge 2$. On one history, run the extractor of Theorem 1(b) for each $j\le n$, with a selector that names the $j$-th named leaf, if there is one. This takes $n$ times the time, and fails with probability at most $`\kappa+\varepsilon_{\mathrm{lnk}}`$ plus $n$ terms $(1+\chi')^{d-\phi-1}\mathrm{Err}$, each with its own solver.

*Proof.* The walk and Top do not depend on the selector, so all the extractors share the events behind $\kappa$ and $`\varepsilon_{\mathrm{lnk}}`$. A union bound covers the rest. ∎

The other is nesting, which uses no symbols and always descends from the top.

**Proposition 13 (nesting).** Use open mode without symbols, and let needed nodes have height at most $d$. Let $\mathrm{Get}(c)=A(c)$ for every $c$ that is not top, and use (N) once per height. Assume (T), and suppose that (N) holds per height with errors $\varepsilon_j$ and overheads $t_j$ that sum to $\varepsilon_M$ and $t_Y$, and likewise for $t_B$. (This is so in Propositions 15 and 16, where all three are sums over forks.) Then the supplier at height $`j<d`$ costs

```math
O_j\le b(bc_Y)^{d-1-j}t_Y,
```

and the extractor fails with probability at most $`\kappa+\varepsilon_{\mathrm{lnk}}+\varepsilon_N+\vartheta p^{*}`$. Here the solver runs the $B$ of all uses, in expected time at most $`T+c_LO_0+c_N\sum_{j\ge 1}O_j+t_B+t'_B`$.

*Proof.* The suppliers are defined downward in the height, and the error is that of case 2 of Ev. Nodes of height $d$ are tops, so $O_d=0$. Put $\tilde{c}=bc_Y$. The children of nodes of height $j'$ cost at most $`\tilde{c}O_{j'}+bt_{j'}`$ and have height below $j'$. So

```math
\sum_{j\ge 0}\tilde{c}^jO_j\le\sum_{j'\ge 1}\tilde{c}^{j'-1}(\tilde{c}O_{j'}+bt_{j'}).
```

Canceling the $O_j$ with $j\ge 1$ gives the bound on $O_0$. For $O_j$, shift all heights by $j$. ∎

This bounds the cost of one technique. It does not show that every extractor without symbols must pay as much.

### Chained queries

Our queries repeat the whole input and stub so far. A Fiat–Shamir transcript usually passes a short chaining value from round to round instead, and that costs only a birthday term.

**Lemma 14 (chained queries).** Let $u_0=G(0,\mathrm{id},\mathrm{in})$, and query $G$ at $`\hat{q}_i=(i,\mathrm{id},u_{i-1},\delta_i)`$ in place of $q_i$. The answer has a further block $u_i$. Records and entries still hold the full $q_R$. If the *chain blocks* $u_0,u_1,\ldots$ have $\sigma_c$ bits, then Theorem 1 holds with $Q^2/2^{\sigma_c+1}$ added to $`\varepsilon_{\mathrm{lnk}}`$.

*Proof.* We simulate $G$ from an oracle $G'$ for the full queries. A query of type 0 is *interpreted* as $(\mathrm{id},\mathrm{in})$. A fresh $`\hat{q}_i`$ is interpreted if an earlier interpreted query of type $(i-1,\mathrm{id})$ has chain block $`u_{i-1}`$; we take the interpretation of the first such query and append $\delta_i$. An interpretation determines its predecessor, and hence $`u_{i-1}`$ and $`\hat{q}_i`$, so this map is injective. Answer link queries, and interpreted queries of type $i\ge 1$, from $G'$. Draw chain blocks and all other answers afresh. The simulation is perfect.

Let Bad say that a fresh chain block of type $i$ equals an earlier one of that type, or the chain input of an earlier query of type $i+1$. Each earlier query supplies at most one such value, so Bad has probability at most $Q^2/2^{\sigma_c+1}$. Outside Bad, the queries of every verified node are interpreted as its full queries. Bad is visible in the history, so we let the selector name nothing when it occurs, and count the test in $T$. ∎

## F. The hypotheses for folding nodes

We now derive (U) and (N) from five axioms on one fold, none of which mentions an oracle or a graph.

It helps to keep a lattice fold in mind. The prover splits its witness into short vectors $`\mathbf{w}_1,\ldots,\mathbf{w}_r`$, the *columns*, and its first message holds their commitments under a public matrix. The middle rounds, a sumcheck for example, reduce the relation to linear claims about the columns. The last challenge is $(c_1,\ldots,c_r)$, and the response is $`\sum_jc_j\mathbf{w}_j`$. Given two responses to the same messages, under challenges that differ only in $c_j$, an extractor subtracts them and divides by $`c_j-c'_j`$. This gives a *view* of column $j$. The view need not be short, but its numerator and denominator are, and they *certify* it: two different certified views of one commitment give a short kernel vector. Changing one challenge at a time is the coordinate-wise special soundness of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846), who also extract such relaxed openings, and who trace the strategy to [Baum et al.](https://eprint.iacr.org/2018/560)

### The axioms

Put $`\bar{q}_i=(\mathrm{id},x,\delta_1,\ldots,\delta_i)`$, which is $q_i$ with the statement in place of the input. Call $o$ valid *at* $`(\bar{q}_R,\rho)`$ if it is valid for the record that these define. On $S$, a marked node that passes through a round-$`i`$ fork $\sigma$ has the $`\bar{q}_i`$ given by $x(\sigma)$.

A body is $o=(m_1,\ldots,m_R,\mathrm{rsp})$, one message per round and a response, and we write $`m_{\le i}=(m_1,\ldots,m_i)`$. Integers $K_1,\ldots,K_R$, with $K_R=K$ for merges, say how many openings we tolerate for each digest.

The last challenge has independent blocks $c_1,\ldots,c_r$, one per column, and possibly further blocks. The values of each $c_j$ are divided into challenge classes of probability at most $\mu$. In the example, values in different classes should have an invertible difference.

Slot $l$ depends on a set $J(l)$ of columns. Let $n_j$ be the smaller of $b$ and the number of slots with $j\in J(l)$, and let $`w=\max_l\sum_{j\in J(l)}n_j\ge 1`$. If the sets are disjoint or $b=1$, then $w$ is the largest $|J(l)|$. A leaf has $w=r$.

- (Ax1) *Digests bind messages.* $K_i+1$ valid bodies with distinct $`m_{\le i}`$, for records with one $\mathrm{id}$ and one $\delta_i$, give a solution. This holds if Check tests $`\delta_i=H_i(m_{\le i})`$ and $(K_i+1)$-collisions of $H_i$ are solutions.
- (Ax2) *Two bodies open a column.* Let $o$ and $o'$ be valid at $`(\bar{q}_R,\rho)`$ and $`(\bar{q}_R,\rho')`$, with equal $`m_{\le R}`$. Let $\rho$ and $\rho'$ differ only in block $c_j$, where they lie in different challenge classes. Then an algorithm $`\mathrm{Open}_j`$ returns a solution, or a view $V_j$ with a certificate for $`(\bar{q}_1,m_1,j)`$. We then say that $o$ *has view* $V_j$.
- (Ax3) *Views are unique.* Two different certified views for one $`(\bar{q}_1,m_1,j)`$ give a solution.
- (Ax4) *Views give witnesses, unless a challenge was bad.* An efficient map $`\mathrm{Slot}_l(x,m_1,(V_j)_{j\in J(l)})`$ returns $\bot$ or a slot witness. For every family $V=(V_1,\ldots,V_r)$ there are sets $`\mathrm{Bad}_i(\bar{q}_i,m_{\le i},\rho_{<i},V)`$ of challenges, of density at most $\varepsilon_i$, with the following property. If $o$ is valid at $`(\bar{q}_R,\rho)`$ and has view $V_j$ for every $j$, and some $`\mathrm{Slot}_l`$ is $\bot$, then $`\rho_i\in\mathrm{Bad}_i`$ for some $i$.
- (Ax5) *Messages and challenges bind the word.* For merges, two valid bodies for one record with equal $`m_{\le R}`$ and distinct words give a solution, and (U)(ii) holds.

The demanding one is (Ax4). For a merge, the columns bound in round 1 must establish the child's whole Check, digests included, as well as the symbol claim and, in keyed mode, the evaluation of $h$.

For (Ax5), suppose that Check fixes the image of rsp under a public matrix and bounds its norm by $B_0$. Then the solution is a kernel vector of norm at most $2B_0$. The packing must be efficiently invertible on the whole range that Check admits, and not just on honest responses.

**Proposition 15 (folding nodes).** (Ax1) and (Ax5) give (U). (Ax1) to (Ax4) give (N), with $\vartheta=1$, with Weak empty, and with

```math
c_Y=1+K_Rw,\qquad c_N=1+2rK_R+rK_1+\sum_iK_i,
```

maximized over merge identifiers. The same formulas over leaf identifiers give $`c'_Y`$ and $c_L$. With maxima over the table, the overheads are $t_Y\le rKQ'T$, $`t'_Y\le rK_RQ_0T`$ and $`t_B,t'_B\le(5r+R)\max_iK_i\cdot Q_0T`$. The errors satisfy

```math
\varepsilon_M+\varepsilon_L\le Q\max_{\mathrm{id}}\Big(\sum_iK_i\varepsilon_i2^{-g_i}+2rK_R\,\mu\,2^{-g_R}\Big).
```

Only the last digest of a merge enters $K$, $\nu$ and $c_Y$, because each digest covers all the messages so far. So one wide last digest gives $K=1$, while the others stay short.

### The proof

The extractor opens each column that it needs, with a race for a second body that has the same messages. The harder part is to use (Ax4). Its bad sets depend on the messages and the views, and we see those only after the challenges are drawn. So the solver runs further races. Unless they find a solution, they show that the first message already settled the views, and that $`m_{\le i}`$ is on a list of $K_i$ values that does not depend on $\rho_i$.

*Proof.* For (U), take $K+1$ valid bodies with distinct words. Either all their $`m_{\le R}`$ differ, and (Ax1) applies, or two agree, and (Ax5) applies.

For (N), fix a marking and a supplier of cost $O$. Let $N_i$ be the total weight of the round-$`i`$ forks of merges, or of leaves if leaves are marked, and $`N_{\mathrm{last}}`$ that of their last-round forks. A *plain fork* fixes only grinding bits. A *column fork* for $j$ is a last-round fork that fixes all of $\rho_R$ but $c_j$, and leaves $a$ free.

A *probe* at a round-$`i`$ fork draws a continuation. If a marked node passes through the fork, the probe runs Sup there, and if that gives a body, the probe's *value* is its $`m_{\le i}`$. This is where we need representatives. At most one of them passes through a fork, whereas two arbitrary nodes could share $q_i$ and hide different messages, and a probe would show two values.

*The algorithms.* Let $v$ be marked in a history $\xi$, the *base run*, with $o_v\ne\bot$. We define three races, on the messages of $o_v$. If any of them ends with *many*, (Ax1) gives a solution.

- $\mathrm{Loop}(j)$ opens column $j$. Let $\gamma=1$ if $j\in J(l)$ for a marked slot $l$ of $v$, and $\gamma=0$ otherwise. Run $`\mathrm{Race}_{K_R}(m_{\le R})`$ at the column fork of $v$. A trial is a probe that runs Sup only if its own marks give the same $\gamma$, and it shows its value with $\iota=1$. On *own*, the loop *fails* if the two values of $c_j$ lie in one challenge class, and otherwise it applies $`\mathrm{Open}_j`$.
- $\mathrm{Conf}(j)$ confirms the view, and is entered if $\mathrm{Loop}(j)$ did not fail. Run $`\mathrm{Race}_{K_1}(m_1)`$ at the plain round-1 fork of $v$. A trial is a probe followed by $\mathrm{Loop}(j)$ on the trial's history and body, with $\iota=1$ if that loop does not fail. This inner loop is executed only when the value is $m_1$, since $\iota$ is not read otherwise. On *own*, compare the two views by (Ax3).
- $\mathrm{Pt}(i)$ tests the messages up to round $i$. Run $`\mathrm{Race}_{K_i}(m_{\le i})`$ at the plain round-$`i`$ fork of $v$. A trial is a probe, which shows its value with $\iota=1$.

$Y$ runs $\mathrm{Loop}(j)$ for $j\in J(l)$. It returns the result of $`\mathrm{Slot}_l`$ if they all give views, and $\bot$ otherwise. In the experiment each loop is run once per node. At every marked node with a body, $B$ runs the other loops and every Conf and Pt, and it outputs any solution that it or $Y$ has met. In each race the base run is itself distributed as a trial at that fork. So, given the fork, the race for $\tau$ is entered with probability $`p_{\tau}`$, independently of its trials.

*Time.* By Lemma 5(a), the cost of Sup in one probe per fork, weighted by $\Pr[\sigma]$, sums to at most $O$ over the forks of one round and kind. Fix $(j,\gamma)$. By Lemma 6(b, c), entering $\mathrm{Loop}(j)$ once per node costs at most $`K_RN_{\mathrm{last}}T`$, plus $K_R$ times the cost of Sup on nodes with this $\gamma$. That is the purpose of $\gamma$: it lets $Y$ pay the supplier only at nodes that need the column.

In separate runs per mark, $\mathrm{Loop}(j)$ is entered at most $\min(n_j,b')$ times per node, a number that the fork fixes through the identifier. The $n_j$ of the columns with $\gamma=1$ at one node sum to at most $b'w$. So the total is at most $`b'O+K_Rb'wO+b'rK_RN_{\mathrm{last}}T`$, which gives $c_Y$ and $t_Y$.

In the experiment, the loops for one $j$ and both values of $\gamma$ cost at most $`\Lambda'=K_RO+2K_RN_{\mathrm{last}}T`$. The probes of $\mathrm{Conf}(j)$ cost $K_1O+K_1N_1T$. For its inner loops, let $`X_{\tau}`$ be the cost of the loop if the trial's value is $\tau$, and 0 otherwise. Per fork they cost $`\sum_{\tau}p_{\tau}\mathbb{E}[\mathcal{N}_{\tau}]\,\mathbb{E}[X_{\tau}]\le\sum_{\tau}\mathbb{E}[X_{\tau}]`$, and by Lemma 5(a) this sums to at most $\Lambda'$. Last, $\mathrm{Pt}(i)$ costs $K_iO+K_iN_iT$. The total, which gives $c_N$ and $t_B$, is at most

```math
O+2r\Lambda'+rK_1(O+N_1T)+\sum_iK_i(O+N_iT).
```

*Error.* We first define views that do not depend on the base run's challenges. For every plain round-1 fork $\sigma_1$, column $j$ and value $\tau$ with $`p_{\tau}>0`$, draw in advance an independent infinite sequence of trials, and let Conf use it. Let $V'(\sigma_1,\tau,j)$ be the result of the inner loop in its first trial that shows $(\tau,1)$.

Suppose that $Y=\bot$ at a mark $(v,l)$ and that $B$ has no solution. We bound the expected number of such $v$ by a sum over forks. One possibility is that a loop of the base run fails. At a column fork $c_j$ is fresh, so each challenge class has probability at most $\mu$, and Lemma 6(d) applies. Over the $2r$ pairs $(j,\gamma)$, this contributes at most $2rK_R\mu$ per last-round query with zero grinding bits.

Otherwise all loops of the base run give views $V_j$, all races end with *own*, and $`\mathrm{Slot}_l=\bot`$. By (Ax3), $V_j=V'(\sigma_1,m_1,j)$. So by (Ax4), some $\rho_i$ lies in $`\mathrm{Bad}_i(\bar{q}_i,m_{\le i},\rho_{<i},V'(\sigma_1,m_1,\cdot))`$. (We take this set to be empty if some $V'$ is undefined or is not a view.) The plain round-$`i`$ fork $\sigma_i$ of $v$ has $\sigma_1$ as a prefix and contains $`\rho_{<i}`$. Given $\sigma_i$ and the sequences, then, the set depends only on $`\tau=m_{\le i}`$, and $\rho_i$ is uniform. $\mathrm{Pt}(i)$ ended with *own*, and its trials are independent of $\rho_i$ and the sequences. So by Lemma 6(a) this contributes at most $`\sum_{\tau}\varepsilon_i\Pr[\mathrm{own}(\tau)]\le K_i\varepsilon_i`$ per fork. Lemma 5(b) sums these bounds over the forks of merges and leaves together. ∎

## G. The hypotheses for tree-committed IOP nodes

A hash-based node compiles an interactive oracle proof (IOP). The prover commits to long strings with Merkle trees, and the verifier reads a few values from each. If the trees were built from the random oracle, an extractor could read the strings off the adversary's queries. But here a parent proves its child's Merkle paths, so the trees use a concrete hash, and we rewind.

Each rerun opens a few values of the first string. The extractor writes them into a table, fills the gaps with zeros, and tries to decode a witness. It may never see the whole string, and it does not need to. Once reruns seldom show anything new, the partial string serves the prover about as well as the real one. So unless a hash collision turns up, either the string decodes, or the prover was succeeding only by the luck that the IOP's round errors allow. That stage must come, since a table without collisions has only so much room. The argument adapts Proposition 5 of [aggregation with challenges derived outside the circuit](native-challenge-aggregation.md). Rebuilding a committed string from reruns, and bounding the chance of a missing position by its length over the number of reruns, is how [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) analyze interactive arguments from vector commitments.

### The axioms

We start from a public-coin IOP for the relation "a witness for every slot of $x$". In round $i$ the prover sends a string $\Pi_i$ of length $\ell_i$, and at the end it may send a last message $m$. The verifier reads $\Pi_i$ at a non-empty set $J_i$ of indices, which the record determines.

Each $\Pi_i$ is committed by a Merkle tree of fixed shape, with root $`\mathrm{rt}_i`$, which may also be a whole layer of subroots. A leaf of that tree hashes one value of the string, and an inner vertex hashes the hashes of all its children. Either may also hash its address, and a leaf may hash a salt. If $\ell_i=1$, then $`\mathrm{rt}_i`$ is just $\Pi_i$, a message sent whole. The stub's $\delta_i$ holds a nonce and the digest $`H_i(\mathrm{rt}_1,\ldots,\mathrm{rt}_i)`$. Collisions of the tree hash and $(K_i+1)$-collisions of $H_i$ count as solutions, with $K_R=K$ for merges.

A body consists of $m$ and a *core*. The core holds the roots and, for each index that is read, the value, the salt and the sibling hashes.

- **(Ax6)** A body that is valid at $`(\bar{q}_R,\rho)`$ has correct digests and Merkle paths, and the IOP verifier accepts it for $(x,\rho)$.
- **(Ax7)** The IOP has round-by-round knowledge soundness, with the witness in its first string. Fix a round $`j^{*}\ge 1`$ such that $`\Pi_2,\ldots,\Pi_{j^{*}}`$ have length 1. Partial transcripts are labeled *doomed* or *alive*, and a deterministic $`\mathsf{E}(x,\Pi_1,\rho_1,\ldots,\Pi_{j^{*}})`$ returns a witness or $\bot$ in time $t_E$. The empty transcript is doomed. On a doomed full transcript the verifier rejects for every $m$. A doomed prefix, extended by any $\Pi_i$, becomes alive with probability at most $\varepsilon_i$ over $\rho_i$, provided that $`i<j^{*}`$ or that $\mathsf{E}$ returns $\bot$ on the part of the transcript up to $`\Pi_{j^{*}}`$.
- **(Ax8)** For merges, $\mathrm{pk}$ is an injective and efficiently invertible function of the core. From the record and the core of any valid body, one can efficiently compute an $m$ that makes the body valid.

For $`j^{*}=1`$, (Ax7) is the usual notion, in which $\mathsf{E}$ reads the first string alone. A larger $`j^{*}`$ lets later messages help to decode it. That matters when the first string is close to too many codewords to list, and a later message shows which one the prover means. No digest covers $m$, which is why (Ax8) keeps it out of the word and asks that it can be rebuilt.

**Proposition 16 (IOP nodes).** (Ax6) and (Ax8) give (U). Let $M_1\ge 4K_1\ell_1$, and let $M_i+1\ge 8(R-1)K_i\ell_i$ for $i\ge 2$. Then (Ax6) and (Ax7) give (N) with

```math
\vartheta=8,\qquad c_Y=1+M_1,\qquad c_N=2+\sum_iM_i,
```

```math
t_Y=M_1N_1(T+t_E),\qquad t_B=t_Y+N_1T+\sum_{i\ge 2}M_iN_iT,
```

and the same formulas at leaves, all maximized over identifiers. Here $N_i$ is the total weight of round-$`i`$ forks, as in Section F. The errors satisfy

```math
\varepsilon_M+\varepsilon_L\le Q\max_{\mathrm{id}}\Big(4\sum_iK_i\varepsilon_i2^{-g_i}+e^{-M_1/8}\Big).
```

The cost factors now grow with the length of the strings, where a fold's grew with its number of columns. That makes it all the more useful not to pay them once per level.

### The proof

*Proof of (U).* Take two valid openings of one root at one index, and walk down from the root. At a vertex where the two hashes are equal, their inputs either collide or are equal. Equal inputs give equal siblings and an equal next hash, or, at the bottom, an equal value and salt. So two different openings contain a collision.

Now take $K+1$ valid bodies with distinct cores. If their tuples of roots all differ, we have a $(K+1)$-collision. Otherwise two of them have the same roots, and so differ in the opening of some index. Part (ii) is (Ax8).

*Proof of (N).* Fix a marking and a supplier. As in Section F, we use plain forks, which fix only the grinding bits. A probe at a fork $\sigma$ is a continuation, followed by a call of Sup if a marked node passes through $\sigma$. The probe is *good* if Sup gives a body, and we write $P'(\sigma)$ for the probability of this. A *sample* is a probe conditioned on being good, which we get by repeating probes.

A sample at a round-$`i`$ fork has a *tuple* $`\tau=(\mathrm{rt}_1,\ldots,\mathrm{rt}_i)`$, and it opens the *pairs* $(\tau,y)$ for $y\in J_i$. A *table* is a list of samples. We say that it has Coll if it contains more than $K_i$ tuples, or if two samples open one pair to different values. Coll gives a solution, and without it a table has at most $K_i\ell_i$ pairs.

A table gives a string $`\Pi_{\tau}`$ for each tuple. Its value at $y$ comes from the first sample with the pair $(\tau,y)$, and is a fixed value 0 if there is none, as at every $y$ for a tuple that the table lacks. A sample is *stale* for a table if, once it is added, there is no Coll and no new pair. To *decode* a sample with a round-1 table is to run $\mathsf{E}$ on $x$, the table's string for the sample's tuple, and the sample's own $`\rho_1,\mathrm{rt}_2,\rho_2,\ldots,\mathrm{rt}_{j^{*}}`$.

*The algorithms.* The extractor $Y$ starts an empty table at the round-1 fork $\sigma$ of the marked node, and adds at most $M_1$ samples. It decodes each one with the table that includes it. It stops on Coll, or when $\mathsf{E}$ returns a witness, in which case it returns the part for the marked slot. The marks of one node share the table.

The solver $B$ outputs the solution if some $Y$ stopped on Coll. It also looks for collisions in later rounds. At every marked node with a body, it draws one sample $\omega$ at $\sigma$. For each $i\ge 2$ it then draws a table $F$ of $M_i$ samples, at the round-$`i`$ fork of the marked node of $\omega$, and it wins if $F$ together with $\omega$ has Coll.

The analysis rests on two claims. The first says that a large table seldom misses anything.

*Claim 1.* Draw $M+1$ samples at a round-$`i`$ fork. The probability that they have no Coll, and that the last has a pair which the others lack, is at most $K_i\ell_i/(M+1)$.

By symmetry, this event has the same probability for every sample in place of the last. The samples for which it holds own distinct pairs, and there are at most $K_i\ell_i$ pairs.

The second says that a prover who stays within the tables, and is not decoded, has to beat the IOP. Write $\sigma'\succeq\sigma$ if $\sigma'$ has the prefix $\sigma$ and its query equals or extends that of $\sigma$. With $i$ the round of $\sigma'$, put

```math
\gamma(\sigma)=\sum_{\sigma'\succeq\sigma}K_i\varepsilon_i\Pr[\sigma'\mid\sigma].
```

*Claim 2.* Fix tables at all $\sigma'\succeq\sigma$, for a round-1 fork $\sigma$. With probability at most $\gamma(\sigma)$, a probe at $\sigma$ is good, is stale at all $R$ forks of its marked node, and decodes to $\bot$ with the table at $\sigma$.

Take a $\sigma'$ of round $i$ whose earlier queries had zero grinding bits, so that they give forks $\sigma_1=\sigma,\ldots,\sigma_i=\sigma'$. If the table at $\sigma'$ has at most $K_i$ tuples, each gives a candidate transcript $(\Pi_1,\rho_1,\ldots,\Pi_i)$, where $\Pi_j$ is the string of the table at $\sigma_j$ for the tuple's first $j$ roots. Keep the candidates whose prefix $`(\Pi_1,\rho_1,\ldots,\rho_{i-1})`$ is doomed and that, if $`i\ge j^{*}`$, have $\mathsf{E}=\bot$. They are fixed by $\sigma'$ and the tables, so the probability that one of them becomes alive is at most $K_i\varepsilon_i$.

Now take a good probe that is stale everywhere and decodes to $\bot$. Each of its tuples occurs in its table, because $J_j$ is not empty, and the tables' strings agree with every value that it opens. By (Ax6) the verifier accepts the transcript of these strings, so some round turns doomed into alive. The strings of rounds 2 to $`j^{*}`$ have length 1 and so are the probe's own roots, and $\mathsf{E}$ returns $\bot$ on this transcript. Hence its part up to that round is a candidate that we kept. This proves the claim.

*The error.* For the analysis, give every fork of round $i\ge 2$ an independent table $F$ of $M_i$ samples, which is empty if $P'=0$. Let $\upsilon(\sigma)$ be the probability that a probe at $\sigma$ is good and has Coll with $F$ at one of its later forks. There are three cases for a round-1 fork $\sigma$.

If $\upsilon(\sigma)>P'(\sigma)/8$, later collisions are common. Weak consists of the $(\xi,v)$ with such a fork. There $B$ wins with probability $\upsilon(\sigma)/P'(\sigma)>1/8$ over its own randomness, which is (N)2.

If $`P'(\sigma)<4\gamma(\sigma)`$, the prover rarely succeeds. The probability that the experiment gets a body at some such fork is at most $`4\sum_{\sigma}\Pr[\sigma]\gamma(\sigma)`$. Each $\sigma'$ extends at most one $\sigma$, so Lemma 5(b) turns this into the first term of the error.

At any other fork, take any table, and call a sample *idle* if it is stale for that table and decodes to $\bot$. An idle sample is stale at all later rounds too, or is counted in $\upsilon$, or has a new pair without Coll at a later round. The first has probability at most $1/4$, by Claim 2, and the second at most $1/8$. A good probe at $\sigma$, given its round-$`i`$ fork, is a sample at that fork, so Claim 1 bounds the third by $1/8$. A sample is therefore idle with probability at most $1/2$.

A stale sample leaves the strings of the table as they were, so a sample that is not idle for $Y$'s table stops $Y$ or adds a pair. Let $\Psi_j=3^{-n_j}$ if $Y$ has not stopped after $j$ samples and has $n_j$ pairs, and let $\Psi_j=0$ otherwise. Then $`\mathbb{E}[\Psi_{j+1}\mid\text{past}]\le(1/2+1/6)\Psi_j`$. As $n_j\le M_1/4$, the probability that $Y$ uses all $M_1$ samples without stopping is at most $(3^{1/4}\cdot 2/3)^{M_1}\le e^{-M_1/8}$. Stopping on Coll gives a solution, so summing over round-1 forks by Lemma 5(b) proves (N)1.

*The time.* Collecting $M$ samples at $\sigma'$ takes $M/P'(\sigma')$ probes in expectation, and the collection is started with probability $\Pr[\sigma']P'(\sigma')$. At round 1 this holds by definition, and at later rounds because $\omega$ is distributed as a main run in which Sup gave a body. The two factors $P'$ cancel, and by Lemma 5(a) the sum over round-$`i`$ forks is at most $M(N_iT+O)$. $\mathsf{E}$ runs at most $M_1$ times for each call of $Y$, and separate runs for each mark multiply all this by $b'$. ∎

### A concrete node

The six-round merge proof in Section 4 of [merging and cutting proofs](merging-cutting-proofs.md) meets these axioms in open mode. In this subsection we write Theorems M2 and M3 for its Theorems 2 and 3. Appendix A and checks (1) to (6) are that page's too, and the Parts and Lemma S3 are those of [its instance](merging-cutting-proofs-instance.md).

The prover lays the witness of each slot out in rows of bits, on a grid, and commits to the columns of their Reed–Solomon encodings. That is $\Pi_1$. It then sends five messages whole, and the last challenge opens $t$ columns. The constraints are weighted sums of fixed polynomials, the *gates*. The weights that depend on a slot's content reach the verifier's check through one field element, the *native value*. Theorem M3 lays any *hash-linear* test on a slot, such as an affine relation among the 16-bit *letters* of hashed strings, with coefficients taken from the content. (That page calls them symbols, and the relation is of its kind (a).) That page has an extractor of its own, for which each slot shows an evaluation $\omega$ in round 3. We drop this, and define the identifiers as follows.

- The hash $h$ is TurboSHAKE256 with 64 bytes of output, $\mathbb{K}=GF(2^{128})$, and all $K_i$ are 1. The solutions are collisions of $h$.
- The table has one merge identifier and one leaf identifier. The merge has two slots, each of which admits both. It has the gates, grid and parameters of the type "two nodes" (Appendix A and Part 1), without the port $y$, the evaluation $\omega$ and the message $P'$. The stub's $\delta_i$ holds a nonce, which is not hashed, and the whole output of $h$ after message $i$, with the transcripts encoded as in Theorem M3(ii).
- The content of slot $l$ is the entry $z_l$, and $\mathrm{nat}$ is the pair of native values. It is a flag $\bot$, on which Check rejects, if an entry holds that flag or an identifier outside the table.
- A body holds the 40 subroots, the five messages, and the opened columns with their sibling hashes. There is no last message $m$. The map $\mathrm{pk}$ cuts the body into pieces of eight letters, and reads each as an element of $\mathbb{K}$ on the basis $`\beta_0,\beta_{16},\ldots,\beta_{112}`$.
- The equations of slot $l$ are those of Check for the record in $z_l$ (Part 2), and one more, $P_o(a)=s$, in either form of symbol. For an entry with no symbol its coefficients are 0.
- The leaf identifier has the same rounds, parameters and form of body. Its gate weights are computed from $x$, for a relation $\mathcal{R}$ that Theorem M3(i) lays on the two grids. The small leaf of Part 4 is an example, with its port moved into the statement.

**Proposition 17 (a concrete node).** Both identifiers meet (Ax6), (Ax7) and (Ax8), with $R=j^{*}=6$, $\ell_1=20{,}480$, $\ell_i=1$ for $i\ge 2$, $`t_E<2^{34}`$ field operations and the errors $\varepsilon_1,\ldots,\varepsilon_6$ of Theorem M2. Their provers are complete, provided that some nonce passes each grinding. So (U) and (N) hold, in the model of Section A and in that of Corollary 11, for $\vartheta=8$, $`c_Y=c'_Y=81{,}921`$ and $c_N=c_L=82{,}117$.

*Proof.* *The slot's equations.* Check is hash-linear by Theorem M3(ii), which we apply with the entry $z_l$ as the content, and has one shape for both identifiers, since they differ only in coefficients. Every letter of a body lies in a string that Check hashes: the subroots, a message, a column, or the half of a path step's input that the opened position leaves for the sibling. So $P_o(a)=s$ is an affine relation of kind (a). A letter at place $i$ of piece $n$ has the coefficient $`\beta_{16i}a^n`$, or $`\beta_{16i}`$ times the weight of its cell in the bilinear form, and the other half of a path step has coefficient 0. The relation needs no further hash call, and it takes the place of the predicate $\varphi_c$. By the rule of Part 1, Check takes [1,493 calls](../../code/recursion/kept-symbol-merge-node/node.py), and a slot has 1,536. So by Theorem M3(i), the strings of every bit solution give a body that fits $z_l$, and every such body extends to a solution. This gives completeness.

*(Ax6) and (Ax8).* Let the IOP verifier compute $\mathrm{nat}$ from $(x,\rho)$ and make checks (1) to (6). Check makes them with the $\mathrm{nat}$ of the record, and tests digests and paths. The digest $H_i$ is $h$ of an injective encoding of the subroots and the messages so far. The body is its own core, and $\mathrm{pk}$ only regroups its bits.

*(Ax7).* Our protocol is that of Theorem M2 with weights $U'=0$, for provers that send $P'=0$ and $\omega=0$. Let $\mathcal{G}$ be the set of positions at which the message $\mathsf{g}$ fits $\Pi_1$, and $\mathcal{G}'$ the part of it that $\mathsf{g}'$ fits too. $\mathsf{E}$ computes $\mathcal{G}'$ from $\Pi_1$, the messages and $\rho_1,\ldots,\rho_5$, and returns $\bot$ if it has at most $\Theta$ points. Otherwise it solves the linear system of Lemma S3(a), with $e=0$, on $\Theta+1$ of them: the parity checks of each row give linear conditions on the denominator alone, and the numerators follow by interpolation. It derives bit rows from the fractions as the proof of Theorem M2 does, reads a witness for each slot from them, and returns $\bot$ if any step or the test of a witness fails.

Take the bad sets of that proof. The first depends on $\Pi_1$ alone. If $\rho_1$ is not bad and $|\mathcal{G}|>\Theta$, then $(\Pi_1,\rho_1,\mathsf{g})$ fix bit rows. We take the sets of rounds 2 to 5 for the first slot whose equations these rows break, and empty sets if there is no such slot or no such rows. The last set holds the challenges inside $\mathcal{G}'$ if $|\mathcal{G}'|\le\Theta$, and is empty otherwise. Call a transcript doomed if none of its challenges is bad and, when it is full, $\mathsf{E}$ returns $\bot$. The condition on $\varepsilon_i$ then holds in every round.

Let a full transcript be accepted, with no bad challenge. By check (6) the opened positions lie in $\mathcal{G}'$, so $|\mathcal{G}'|>\Theta$. Both native values are correct, so by Theorem M2 the rows break no equation. The fractions that define them agree with $\Pi_1$ on $\mathcal{G}\supseteq\mathcal{G}'$, so $\mathsf{E}$ finds them, as in Lemma S3(a), and returns a witness. Hence a doomed full transcript is rejected. The script counts the steps of $\mathsf{E}$, and Proposition 16 applies with $M_1=4\ell_1$ and $M_i=39$. ∎

Tops that come with their bodies give (T) with $\kappa=0$. Section J evaluates Theorem 1 for this node. Its leaves serve soundness only, since the six rounds do not hide a witness.

The node does not carry over to keyed mode as it stands, where the child's challenges are witnesses. One half of check (6) alone then has 3.5 million terms of degree 4 for each child. A wide row, of 1,621 elements of $\mathbb{K}$ as in Appendix A, takes 128 bit rows and holds the factors of [at most 24,288](../../code/recursion/kept-symbol-merge-node/node.py) of them. Each such row that both slots gain makes the columns longer, and adds 69,120 terms. So a layout that multiplies these terms out never fits in itself.

## H. A lower bound on reruns

Our extractor reruns the adversary at least $k$ times to read a body of $k$ symbols. Could a cleverer one do with far fewer? After all, one run shows a symbol on every edge, and a whole body at the top. We answer this in a simple model of folding.

Think of a chain of $d$ folds. Each replaces an accumulator $\mathrm{acc}$ by $\mathrm{acc}+c(w)$, where $w$ is a fresh witness and $c$ is a challenge. The extractor sees the last accumulator and wants the first. For $d=1$, two runs show $\mathrm{acc}+c(w)$ and $\mathrm{acc}+c'(w)$, which give $\mathrm{acc}$ if $c-c'$ is invertible. Nesting this takes $2^d$ runs. We now also let every fold leak $t$ bits, of the extractor's own choosing.

**The game.** Let $\mathbb{G}$ be a finite abelian group of order $2^H$. A *label* is a pair of an automorphism $c$ of $\mathbb{G}$ and a leak function $`\varphi:\mathbb{G}^2\to\{0,1\}^t`$. A *prefix* is a sequence of at most $d$ labels, where $d\ge 1$, and the prefixes form a tree. The prover draws an accumulator for the empty prefix, and a witness $w_v$ for each prefix $v$ of length below $d$, all uniform and independent. So changing either a challenge or a leak function changes all the witnesses that follow. The child of $v$ by the label $(c,\varphi)$ has the accumulator $`\mathrm{acc}_v+c(w_v)`$.

The extractor adaptively asks for children of prefixes that it has visited. Each time it sees $`\varphi(\mathrm{acc}_v,w_v)`$, and if the child has length $d$ it also sees the child's accumulator. Its *runs* are the leaves of the tree that it visits. It wins if it outputs the accumulator of the empty prefix.

**Theorem 2 (lower bound on runs).** For $`n<2^d`$, the probability of winning with at most $n$ runs is at most $2^{(t+1)(2n-1)-H}$. So winning with probability $2^{-\lambda}$ takes

```math
n\ge\min\Big(2^d,\ \frac{H-\lambda}{2t+2}\Big)
```

runs. If all $\varphi$ are homomorphisms to a group of order at most $2^t$, the probability is at most $2^{t(2n-1)-H}$.

A tree with $n$ runs can have $nd$ edges, yet the bound charges for only $2n-1$ of them. The reason is that $w_v$ acts as a one-time pad. It can hide $`\mathrm{acc}_v`$ from any one child of $v$, and so from everything below that child.

*Proof.* Fix the extractor's randomness. A *transcript* is a final visited tree with its answers. It occurs exactly if the prover's answers on its edges are the recorded ones. For a vertex $v$, let $p_v(y)$ be the probability of the recorded answers below $v$, including the accumulators shown at length $d$, given that $`\mathrm{acc}_v=y`$. Let $`\bar{p}_v`$ be its average over $y$. Different subtrees use different witnesses, so

```math
p_v(y)=\mathbb{E}_w\prod_u1[\varphi_u(y,w)\text{ is as recorded}]\;p_u(y+c_u(w)),
```

where $u$ ranges over the children of $v$.

*Spending the pads.* Call a vertex *solved* if it has length $d$ or has two solved children. A solved root needs at least $2^d$ runs, so the root is unsolved. *Keep* the root. At each kept vertex that has children, *drop* one, the solved one if there is one, and keep the others. All kept vertices are unsolved, so a kept leaf shows no accumulator and has $p=1$.

For a kept $v$, let $\epsilon_v$ count the edges that leave kept vertices at or below $v$, and let $n_v$ count the runs below $v$. Then $\epsilon_v\le 2n_v-1$ by induction, since with $m$ children

```math
\epsilon_v\le m+\sum_{u\text{ kept}}(2n_u-1)=2(n_v-n_{\text{drop}})+1.
```

Since $y+c(w)$ is uniform for every $y$, we have $`\max p_v\le\bar{p}_{\text{drop}}\prod_{u\text{ kept}}\max p_u`$. So the probability that the transcript occurs and the guess is right is at most $`2^{-H}\prod\bar{p}_u`$, with the product over all dropped $u$.

*Summing over transcripts.* To add up these products, we run the extractor against a simulator, which starts with the root kept. For a new child of a kept vertex, the simulator draws a uniform $t$-bit answer, and a uniform bit to say whether the child is kept or dropped. From a dropped child on, it plays the prover with a fresh uniform accumulator. It aborts on a kept child of length $d$. It produces a given transcript, with the choices made above, with probability $`2^{-(t+1)\epsilon}\prod\bar{p}_u`$, where $\epsilon\le 2n-1$ is the count at the root. These events are disjoint, so the products sum to at most $2^{(t+1)(2n-1)}$.

*Homomorphic leaks.* Define a subgroup $`\mathbb{G}_v`$ for each vertex. It is 0 at length $d$, and $\mathbb{G}$ at other leaves. Elsewhere it consists of the $y$ for which some $w$ has $\varphi_u(y,w)=0$ and $`y+c_u(w)\in\mathbb{G}_u`$ for all children $u$. Shifting $w$ shows that $p_v$ is constant on the cosets of $`\mathbb{G}_v`$.

At a kept $v$, take $`w=-c_{\text{drop}}^{-1}(y)`$. The remaining conditions on $y$ are $m$ kernels, each of index at most $2^t$, and the preimages of the kept $`\mathbb{G}_u`$. By induction, $`\mathbb{G}_v`$ has index at most $2^{t\epsilon_v}$. Hence $`\max p_{\text{root}}\le 2^{t(2n-1)}\bar{p}_{\text{root}}`$. The $`\bar{p}_{\text{root}}`$ are the probabilities of the transcripts, so they sum to at most 1. ∎

Let a leak be one symbol and the accumulator $k$ symbols, so that $H=kt$. Then a chain deeper than $\log_2k$ needs about $k/2$ runs or more. Theorem 1 pays about $14kKD$ with bilinear symbols, or $kK^2D^{o(1)}$ with descent, so the two match in the factor $k$. The lower bound has no factor $Q$, $K$ or $D$. At $t=0$ its homomorphic case shows that something must leak if we are to avoid $2^d$ runs, but it does not say how many bytes a scheme must keep.

The game models a fold whose valid witnesses form a coset on which the commitment is binding, so that the extractor has to find the prover's own opening. That covers homomorphic commitments with no bound on the norm of an opening, such as Pedersen's, and folds of codewords. It does not cover short lattice vectors as bodies. Nor is the chain an instance of Section A, where $t$ would have to count everything seen on an edge, digests included. And what it limits is classical rewinding as a proof technique: it gives no attack on any fold.

## I. Counterexamples and candidate nodes

### Why the conditions are there

Several conditions in the model look like details. Here is what goes wrong without them.

**Free coordinates.** Suppose that Check does not constrain coordinate 0 of the word, and that the prover chooses it uniformly after seeing $a$. Then the univariate symbol $s$ is uniform, and independent of $a$ and of the other coordinates. The prover is honest, and yet its symbols say nothing about the rest of the body. So (U) leaves no room for unbound last messages, hints, padding, redundant digits or non-canonical openings, unless $\mathrm{pk}$ skips them.

**Relaxed openings.** A lattice extractor often returns a fraction, with a short numerator and denominator as its certificate. Suppose that Check accepts such bodies. If the word holds the certificate, then scaling it gives many valid bodies. If it holds only the fraction's residue, then (U) needs a way to get the fraction back. Lemma 3 of the [Module-SIS node](module-sis-forgetting-merge.md) gives one, for small denominators.

**Slots without a child.** The identifier inside an entry decides which Check applies. A hidden flag that switched Check off, say for an unused slot, would leave that slot without a witness.

**Declared heights.** Suppose that nodes declared their height and Verify checked it against a cap. Then one merge of a proof with itself could declare the cap, and the result could never be merged again.

**The key.** If $h$ first compresses part of $z$ without the key, then a collision in that part, found in advance, wins the game of Section A. So the key must enter every call. Even then, [Reyhanitabar, Susilo and Mu](https://eprint.iacr.org/2009/051) show that iterating a compression function need not preserve the property. Our figures take $W_h=2^{256}$, the value for an ideal $h$, and we do not specify a concrete function.

### Two tests of the analysis

The next two examples use an ideal reader, which succeeds at heavy positions and fails at light ones, and they have $K=1$. As in Section E, Ev is the event that a local step goes wrong, and $M$ is the probability that Ev holds or that some needed body is not recovered.

**Without descent, the threshold must be about $1/D$.** A prover makes $D$ nodes and then chooses what to show. With relative weight 1, it shows them all under false symbols, which counts as Ev. With weight $\alpha$ each, it shows one of them alone, honestly. A node's symbol is true a fraction $\alpha/(1+\alpha)$ of the time, so all nodes are light. Then $M=1$, while $\Pr[\mathrm{Ev}]=1/(1+D\alpha)$. So at $\phi=0$ our solver can keep $M$ within a constant factor of $\Pr[\mathrm{Ev}]$ only if $\alpha=O(1/D)$, and this happens already at depth $\log_2D$.

**A reader must know which way the descent goes.** Suppose that readers ignored the sequence of slots $\theta$, and let $\phi\ge 1$. A prover builds $m$ honest chains $`v_0,\ldots,v_{\phi}`$, in which each node is a child of the next and has a named leaf in another slot. With probability $\epsilon$, which counts as Ev, it shows every $v_i$ under a false symbol, with its child in the chain cut. With probability $\epsilon\alpha/2$ each, it shows one chain, honestly and uncut.

If the two kinds of run are pooled, every node is light, and $M/\Pr[\mathrm{Ev}]=1+m\alpha/2$. At $\phi=1$, $m=2^{18}$ and $\alpha=2^{-11}$ this is 65, where Theorem 1(a) with $D=2^{20}$ has the factor $1/(1-D\chi)=1.33$. Our reader escapes because, when it reads $`v_{\phi}`$ on the way to $v_0$, it counts only the runs in which the chain is uncut.

### Other candidate nodes

Beside the node of Proposition 17, five constructions in these notes come near to the hypotheses. None is shown to give deep trees in the model of Section A.

- In the reference fold for [trees of bounded depth](release-then-fold-extraction.md), the final proof checks the digests, and no merge checks its children's. Nor may an identifier there admit itself as a child. So (Ax4) is open, and so is whether a node's columns have room for bodies of its own type.
- In [aggregation with challenges derived outside the circuit](native-challenge-aggregation.md), the merge proofs have the property (Ax7) by Theorem 11 there, given correct circuits, and send no last message. But a merge takes its children from lower levels only, and whether one has room to check its own type is open.
- The final proof over [leaves with encrypted witnesses](registered-escrow-leaves.md) commits to its witness in two strings, so it does not meet (Ax7).
- The [three-round Module-SIS node](module-sis-forgetting-merge.md) is also used by the [depth-tolerant merge](depth-tolerant-merge.md). Those pages treat (U), but they treat (N) only for the markings of their own depth theorems. Their 32-byte cut uses a fingerprint, which is neither of our two modes.
- The hash-based merge sketched in Section G of the [three-challenge IOP for bit circuits](../short-proofs/three-coin-bit-iop.md) keeps a symbol of its children's bodies, not of its own.

## J. Parameters

How much security is left after a reduction this slow? We evaluate the bounds for the node of Proposition 17, and then for a fold of an assumed shape.

### The concrete node

Take that node with its tops' bodies in hand, link values of $\lambda_0=256$ bits, $Q=T$, and grinding lengths $(10,10,10,10,10,18)$. A unit of time is one hash call, one query or one field operation. The instances are fixed, so hardness is a work factor, and we take $W=2^{255}$ for collisions of $h$, as Section 6 of [merging and cutting proofs](merging-cutting-proofs.md) does. The body has 180,432 bytes, so $k=11{,}277$. The round errors are $2^{-167.0}$, $2^{-126.4}$, $2^{-119.7}$, $2^{-119.0}$, $2^{-116.1}$ and $2^{-106.8}$, which make $\varepsilon_N=Q2^{-122.2}$.

The table gives $\log_2T$, rounded down, at which the whole bound of Theorem 1(a) reaches 1/2, and then $2^{-20}$. It has $\phi=0$ and symbols on the leaves too. [The script](../../code/recursion/kept-symbol-merge-node/node.py) includes the decoding time, and chooses $\alpha$ and the reader's parameters for each entry.

| Extracting | $D$ | Univariate | Bilinear |
| --- | --- | --- | --- |
| one leaf at depth 20 | 20 | 113.0, 96.9 | 114.4, 101.8 |
| one leaf at depth 1,000 | 1,000 | 104.6, 85.7 | 111.7, 100.1 |
| 4,096 leaves | 8,190 | 98.6, 79.6 | 109.8, 97.8 |
| $2^{20}$ leaves | $2^{21}-2$ | 82.5, none | 105.8, 89.9 |

At error 1/2 the solver's term is the largest, except in the last three univariate entries, where the 16-byte symbol is the limit. In the last of them, decoding by Gaussian elimination alone keeps the bound above $2^{-20}$ at the parameters that the script tries. Without symbols on the leaves the solver pays the factor $2^{16}$ twice, and the bilinear entries at 1/2 lose 7 to 8 bits. A bilinear point has 3.4 kB, which validators draw from the oracle for every node. The extractor takes less time than the solver. So a ledger that searches the extracted witnesses for collisions of $h$ adds less than an eighth of the solver's term.

With 62-byte digests, 8,190 slots and 64 levels, the extractor of that page proves 116 bits for the same six rounds, and [a variant with no declared sizes](uncapped-merge-ladder.md) proves 111.9 under its own assumptions. The final proof in Part 9 of [the instance](merging-cutting-proofs-instance.md) checks up to four tops of this shape, and its error there is below $2^{-6}$ at $T=2^{113}$.

### The assumed fold

For the rest of this section [a second script](../../code/recursion/kept-symbol-merge-node/bits.py) computes the figures. A merge is a fold as in Section F, with fan-in $f=2$, $R=4$ rounds and $r=16$ columns, of which each slot has its own $w=8$. A leaf has 4 rounds and 8 columns. A merge's body has 1 MB, packed densely into $k=2^{16}$ elements of a 128-bit field. Digests have either 64 bytes, with all $K_i=K=1$, or 32 bytes, with all $K_i=K=31$. So $c_Y=1+Kw$ is 9 or 249 (Proposition 15). We take $Q=T$, no grinding, and $\eta=1/2$ in Lemma 8. The time $T$ includes all honest work, and the extraction from a final proof if there is one.

We try two levels for the hard problems. The lower, $W=2^{186}$, is the classical [core-SVP cost](../../conventions.md#lattices) $2^{0.292\cdot 638}$ at block size 638, which is that of SIS in ML-DSA-65. The higher, $W=2^{251}$, is below the same cost at the block sizes of ML-DSA-87. It is also below the generic levels of collisions on 64 bytes and of 32-collisions on 32 bytes. The latter is $2^{251.6}$, for a hash with a 512-bit internal state (Section J of [aggregation with challenges derived outside the circuit](native-challenge-aggregation.md)).

### The loss and the bits

Let $C$ be the factor that multiplies Err in Theorem 1. The *loss* is

```math
\mathcal{L}=\vartheta^2C^2c\,\nu\sum_{i\le\phi}(fc_Y)^i.
```

By *bits* we mean $\log_2$ of the work $T$ at which a term of the bound reaches 1, rounded down. Three terms matter most.

- The *solver's* term is about $2T\sqrt{\mathcal{L}/W}$, by Lemma 1. It gives $(\log_2W-\log_2\mathcal{L})/2-1$ bits, which we list at $W=2^{186}$ and at $W=2^{251}$.
- The *symbol's* term is $`TC\kappa_{\mathrm{r}}\sum_{i\le\phi}f^i/|\mathbb{K}|`$, with $|\mathbb{K}|=2^{128}$.
- The *keyed hash's* term is $`C\varepsilon_{\mathrm{key}}`$. We list it with $W_h=2^{256}$ as a work factor, and then as a level. It applies only in keyed mode, but there it applies whether or not anything is cut.

The table uses the count form, with $\beta=1/(2D)$ at $\phi=0$ and otherwise the $\beta$ that minimizes the loss. The rows with $D=19$ are for one leaf at depth 20 ($b=1$). The others are for all leaves of any graphs with $D$ merges below their tops ($b=2$). The bits leave out the decoding time, and the last column gives the $\log_2T$, rounded up, above which decoding takes less time than the reruns. This matters for the solver and the keyed hash, whose entries marked † fall below it and rely on the fast interpolation described further on.

| $K$ | $D$ | Form, $\phi$ | $\log_2\nu$ | $\log_2\mathcal{L}$ | Solver | Symbol | Keyed hash | Decoding |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 19 | univariate, 0 | 27.1 | 37.4 | 73, 105 | 95 | 112, 73 | 40 |
| 1 | 19 | bilinear, 0 | 24.1 | 34.4 | 74, 107 | 108 | 113, 74 | 20 |
| 1 | $2^{12}$ | univariate, 0 | 42.6 | 53.8 | 65, 97 | 80 | 104, 68 | 59 |
| 1 | $2^{12}$ | univariate, 2 | 26.0 | 44.5 | 69, 102 | 94 | 108, 71 | 43 |
| 1 | $2^{12}$ | bilinear, 0 | 31.8 | 43.0 | 70, 102 | 100 | 109, 72 | 24 |
| 1 | $2^{20}$ | univariate, 0 | 58.6 | 69.8 | 57†, 89 | 64 | 96, 63† | 79 |
| 1 | $2^{20}$ | univariate, 2 | 31.3 | 49.8 | 67, 99 | 89 | 105, 69 | 52 |
| 1 | $2^{20}$ | bilinear, 0 | 39.8 | 51.0 | 66, 98 | 92 | 105, 69 | 33 |
| 31 | 19 | univariate, 0 | 37.0 | 56.8 | 63, 96 | 86 | 105, 69 | 50 |
| 31 | $2^{12}$ | univariate, 0 | 52.5 | 73.3 | 55†, 87 | 70 | 96, 63† | 69 |
| 31 | $2^{12}$ | univariate, 1 | 40.1 | 69.0 | 57, 89 | 81 | 98, 64 | 57 |
| 31 | $2^{12}$ | bilinear, 0 | 36.8 | 57.5 | 63, 95 | 96 | 104, 68 | 26 |

At $K=1$, each step up in $D$ costs 8 bits of the solver's term, with univariate symbols and no descent. Descent or bilinear symbols win back at least half of that. At the higher level, the symbol is a tighter limit than the solver in every univariate row. That is cheap to mend, since each further byte of the symbol adds 8 bits to its column.

For one leaf the product form, with $\beta=1/d$, is slightly better. At $K=1$ and the higher level, its solver's term gives 106 bits at depth 20 and still 100 at depth 1,000, and the symbol's gives 97 and 86. A 70 kB body adds about 2 bits to the solver's term, and symbols on the leaves (Corollary 11) add 1 to 2. In either form, grinding $g$ bits in the last round of merges adds about $g/2$ bits to the solver's term and $g$ to the symbol's.

The digests have to be wide, or else $K$ has to be large. With $K=1$ and one leaf at depth 20, this reduction proves only 44 bits from 256-bit digests, and 76 from 384-bit ones.

### Against nesting

Nesting, in open mode and without symbols (Proposition 13), has the loss

```math
Krb\,\Big(c_L(bc_Y)^{d-1}+c_N\sum_{j=1}^{d-1}(bc_Y)^{d-1-j}\Big).
```

Here it is for binary trees, and for trees of fan-in 8, whose merges have $r=64$ columns.

| Extracting | Fan-in | Depth | Loss at $K=1$ | Loss at $K=31$ |
| --- | --- | --- | --- | --- |
| one leaf | 2 | 20 | $2^{69}$ | $2^{170}$ |
| one leaf | 8 | 7 | $2^{31}$ | $2^{69}$ |
| all 4,096 leaves | 2 | 12 | $2^{56}$ | $2^{118}$ |
| all 4,096 leaves | 8 | 4 | $2^{32}$ | $2^{57}$ |

Symbols beat the first row, with $2^{37}$ and $2^{57}$. For one leaf of a binary tree, the univariate count form has the smaller loss from depth 10 at $K=1$, and from depth 6 at $K=31$. Narrower folds favor nesting: with one column per slot and $K=1$, the crossover is at depth 32.

Most of the $2^{170}$ is easy to avoid, because only a merge's last digest enters $c_Y$. Widening that one to 64 bytes makes a stub of 160 bytes, and brings the loss of nesting down to $2^{74}$, against $2^{42}$ with symbols.

Wide trees are the stronger rival. A merger can wait until it has eight proofs to merge, at the price of carrying their bodies in the meantime. That turns depth 20 into depth 7, where nesting reaches one leaf at a smaller loss than symbols do at depth 20 if $K=1$ ($2^{31}$ against $2^{37}$), though not if $K=31$ ($2^{69}$ against $2^{57}$). And on a balanced tree of fan-in 8, nesting extracts all 4,096 leaves at a smaller loss than any of our rows with $D=2^{12}$ and the same $K$. But those figures hold only for shallow shapes, while the count form holds for chains too.

The other simple method is a union bound over the leaves (Corollary 12). For 4,096 leaves at depth at most 20 and $K=1$, the solver's term gives 61 or 94 bits, against 65 or 97 for the univariate count form without descent. The symbol's term gives 85, against 80. If $W$ is a work factor, as it nearly is for fixed instances (Lemma 1), then the union bound is ahead on the solver's term too, with 69 or 102 bits against 66 or 99. Descent puts the count form just in front again, at 70 or 103.

### The remaining terms

**Decoding.** At $\eta=1/2$, Lemma 7 has multiplicity $\lambda=15$ and so $120\nu$ equations, which Gaussian elimination solves in about $(120\nu)^3$ steps. For Lemma 9 we count $(1.4k)^3$ steps per linear system and one per triple. The last column of the first table is where $`Dt_{\mathrm{dec}}=\nu QT`$. Below that point the solver's term stops shrinking with $T$. At the lower level, with $K=1$ and univariate symbols at $\phi=0$, it stays near $2^{-33}$ for $D=19$, and near $2^{-6}$ for $D=2^{12}$.

The interpolation algorithm of [Jeannerod, Neiger, Schost and Villard](https://arxiv.org/abs/1512.03503), which allows repeated points, takes about $\lambda^2\nu$ steps times the square of the list size, up to logarithmic factors. Without those factors, we estimate that it lowers the univariate thresholds to at most $2^{33}$ for $D\le 2^{12}$, and $2^{40}$ for $D=2^{20}$. For distinct points, a fixed rate and a fixed margin above the Johnson bound, [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) decode in near-linear time.

**The reader's error.** The term in $`\delta_{\mathrm{r}}`$ does not grow with $T$, so it has no column. For univariate symbols it is below $2^{-1500}$. For bilinear symbols at $K=1$ it is below $2^{-78}$, $2^{-51}$ and $2^{-19}$ at the three values of $D$, and in the last row it is below $2^{-36}$. A 20-byte symbol divides these by $2^{32}$. Or a second pass of the reader, which doubles $\nu$ and so costs the solver's term half a bit, turns $2^{-51}$ into $2^{-116}$ and $2^{-36}$ into $2^{-86}$.

**Round errors and links.** With all $\varepsilon_i=\mu=2^{-128}$, the errors of Proposition 15 give 119 to 121 bits at $K=1$, and 115 to 116 at $K=31$. They have no factor for the number of leaves. With $\lambda_0=256$, the term $`\varepsilon_{\mathrm{lnk}}`$ gives 127 bits in open mode. In keyed mode it gives 126, with Ordered, $t_h=1$ and $W_h$ as a work factor.

### Application hashes

A ledger's security proof goes on to use the witnesses, for example by showing that two of them would give a hash collision. That collision is found in the extractor's time, which is quadratic in $T$. Take a 256-bit hash, with work factor $2^{127}$.

If the selector can name the two leaves, the time is about $`2c'_Yc_Y\nu QT`$. At depth 20 the product form then proves 47 bits at $K=1$ and 37 at $K=31$, or 50 and 40 if we raise $\beta$ to $1/2$. Otherwise we extract all the leaves. At $D=2^{12}$ and $K=1$ this reduction proves 42 bits with descent, or 43 with bilinear symbols, and at $K=31$ it proves 30 or 36. The univariate figures for $K=31$ rely on fast interpolation.

### Time and bytes

[Computing a univariate symbol](../../code/recursion/kept-symbol-merge-node/symbol.c) by Horner's rule takes 0.4 ms over $GF(2^{128})$, at $k=2^{16}$. (Each time here is the best of 20 runs, on one core of a Xeon 8488C.) That field does not extend the prime field of a lattice fold, as Lemma 2(c) would like. A degree-4 extension of a 40-bit prime field gives a 20-byte symbol, and takes 0.9 ms at the same $k$. But if Check puts only a Euclidean bound on a body of byte-sized values, we cannot pack them densely. Four values to a field element, one in each of its prime-field coordinates, give $k=2^{18}$, which takes 3.5 ms and costs the solver's term 1 bit. These times do not include proving the symbol.

A merge keeps its $R$ digests, its symbol and its place in the graph. The link values of active slots are recomputed. An open cut leaves the child's identifier, input, stub, $\mathrm{nat}$ and $s$, since Verify can ask the oracle for the challenges and the point. For the same reason the link query can be asked on these fields alone: the node queries are older, so this only renames it. Without the identifier and $\mathrm{nat}$, a cut of the assumed fold leaves 208 bytes with 32-byte digests, or 336 with 64-byte ones. For the concrete node it leaves 509, $\mathrm{nat}$ included.

A keyed cut leaves 32 bytes, and the parent's relation pays for this. It has to compute all the weights that come from the child's challenges, and to hash the child's entry. Allow 16 bytes for each of 19 challenges, and 16 for the identifier and $\mathrm{nat}$. Then an entry has 544 or 672 bytes, which is 9 to 21 hash calls per child, at 32 to 64 bytes per call. A bilinear point has at least $2\sqrt{k}$ elements, here 8 kB. Validators draw one for every merge, and a keyed parent has to hash it, which takes 128 calls or more.

## K. Limits, questions and related work

### Limits

**Signers with state.** The extractor works after the fact, and it reruns all honest parties. So it does not cover an outside signer that keeps state or has a budget of signatures. No party may program the oracle either, which leaves out simulation extractability and merges that hide their inputs. We prove extraction, and do not derive a ledger's security from it.

**Secret bodies.** A symbol is a public linear function of the packed body. So a wallet cannot use this method for its own recursion over bodies that must stay secret.

**The graph stays public.** All stubs, leaf statements and leftovers stay on chain, and so does the shape of the graph. A cut leaves the stubs of the ancestors in place, and every merge adds a node, even if it adds no new leaf. So there is no bound on the bytes per remaining leaf. [Proving the root of a hash tree of statements](subset-closed-stamps.md) is another way to take merges apart.

**Verification is linear.** Validators make $R$ oracle queries per node and one per edge, and they compute $\mathrm{nat}$ or one value of $h$. Final proofs are not merged again.

**Quantum attackers.** The readers need many independent reruns from one state, which a quantum prover does not allow. [The bound for logged proof-carrying data](../quantum-proofs/logged-pcd-quantum-bound.md) extracts one leaf from quantum provers by reading a different symbol, an inner product. A way to read this page's symbol is [sketched among the smaller ideas](../../smaller-ideas.md#reading-a-symbol-from-a-quantum-prover).

### Questions

The symbol could also sit on the parent's side: a node would disclose symbols of its own columns at its first challenge, with all its messages visible to the final proof. We expect this to lose about $kd^2$ on one path, as the product form does. Theorem 8 of [the page on absorbing released proofs](release-then-absorb.md) covers both sides, for symbols linear in the point. Four more questions are open.

- With univariate symbols and no descent, can all leaves be extracted at a loss $\mathcal{L}$ of about $kd^2$ times the size of the tree? That would beat the count form's $kD^2$ when $`d^2<D`$. Would such symbols on the parent's side, in nodes that declare their subtree's size, lower the $kd^2$ to $kd$?
- Can a bilinear reader do without triples, and so improve Lemma 9? Lemma 7 of [the same page](release-then-absorb.md) and Lemma 6 of the [four-challenge merge node](four-coin-merge-node.md) do without them for linear symbols.
- Under a cap on size, could a temporary Module-LWE ciphertext in place of the symbol remove $\nu$ from the term for digest collisions?
- Is there a lower bound for Fiat–Shamir nodes that has the factor $Q$, or one in $D$ for extractors that use descent?

### Related work

Codes serve extraction in many places besides proofs of retrievability. They appear in [Barak and Goldreich](https://eprint.iacr.org/2001/105)'s work on universal arguments, in the non-malleable commitments of [Goyal, Richelson, Rosen and Vald](https://eprint.iacr.org/2014/586), in the predictable arguments of [Faonio, Nielsen and Venturi](https://eprint.iacr.org/2015/740), and in the composable SNARKs of [Ganesh et al.](https://eprint.iacr.org/2022/1618) The square in our $k/\alpha^2$ comes from the agreement that Lemma 7 needs. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) also give a second, quadratic-time decoder, which works below the Johnson bound and lowers that agreement by a factor of up to $\sqrt{2}$, for distinct points at a fixed rate, in characteristic at least $k$.

[Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486) and [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) build arguments in which a digest binds only to a short list, as ours do for $K>1$. [Reyhanitabar, Susilo and Mu](https://eprint.iacr.org/2009/506) relate the keyed hash's property to the other properties of hash functions. [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) use such keys to avoid the multi-target loss in hash-based signatures, and [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) analyze this against quantum attackers.

Bernhard, Fischlin and Warinschi show what nested rewinding costs, for [adaptive proofs of knowledge](https://eprint.iacr.org/2015/648) and for [Signed ElGamal](https://eprint.iacr.org/2015/649), and [Kiltz, Masny and Pan](https://eprint.iacr.org/2016/191) study the factor $Q$ in Fiat–Shamir signatures. Campanelli, Fiore and Pancholi ask [when recursion is secure at any depth](https://eprint.iacr.org/2025/1413), and obtain this [from proofs in the algebraic group model](https://eprint.iacr.org/2025/2086). [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) treat simulation extractability under recursion. [Paneth and Pass](https://eprint.iacr.org/2023/1394), like [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236), merge proofs under LWE, with an extractor for one leaf fixed in advance and proofs that grow with depth. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) merge in any shape, for languages that a trapdoor decides. [Boyar and Erfurth](https://eprint.iacr.org/2024/1530) and [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/1553) check trees of folds outside the circuit.

One can also try not to rewind at all. The transforms of [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) and our [lattice folds with hidden queries](hidden-queries-lattice-folds.md) do this, but their verifiers read every message. Using a different hash at each level keeps no bytes, but applies the random-oracle heuristic once per level (Theorem 2 of [aggregation with challenges derived outside the circuit](native-challenge-aggregation.md)). And we expect that keeping each node's whole hash-based accumulation proof would work at any depth, for kilobytes per node. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) analyze such proofs against quantum attackers.

## L. Lean and code

The probability calculation at the heart of Theorem 1 is proved in [Lean](../../lean/recursion/kept-symbol-merge-node/): the peeling step, and the bounds $M\le C\Pr[\mathrm{Ev}]$ in the count and product forms (`depth_bound_count`, `depth_bound_zero`, `depth_bound_prod`), with the factor 2 of the summary form (`summary_factor`). The setting is a finite abstract game, which takes as a hypothesis that a position fixes the positions and symbols below it, and which omits the last step to the leaves. Its instances are toy cases: two short chains, one with descent and one without, the example with $1/(1+D\alpha)$ of Section I in a simpler game, and a chain of any depth $D$ with $`D\alpha<1`$. On that last chain extraction fails with probability $(1+D\alpha)\Pr[\mathrm{Ev}]$, the same ratio, for $\Pr[\mathrm{Ev}]$ as small as we like.

Also proved are the counting step of Lemma 6(a), the sum in Lemma 6(c) for finitely many trials, and both bounds of Theorem 2 for deterministic extractors (`leak_guess_bound`, `leak_guess_linear`). The oracle model, the readers, the bound on $\Pr[\mathrm{Ev}]$, the running times and the propositions are argued on paper, with full proofs.

Proposition 17 rests on Theorems 2 and 3 of [merging and cutting proofs](merging-cutting-proofs.md), whose Section 7 says what Lean proves of them.

The [code](../../code/recursion/kept-symbol-merge-node/) computes the sizes of the concrete node from its parameters, without running one, evaluates the bounds of Sections E and J, and times the symbol.
