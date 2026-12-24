# The stamp rule: bounding recursion depth without showing it

To argue that a recursive proof is sound, we extract the proofs that it verified, pick one whose claim is false, and repeat. This *walk* should end at a leaf, where a false claim has nowhere left to go. But why should it end? In [the lattice-node design](../systems/lattice-node-design.md), which follows Tachyon's architecture with Module-SIS folding, anyone can rerandomize a proof, so a claim can be justified by another proof of the same claim. Anyone can also merge two proofs and then cut the second back out. Nothing in the circuits keeps a walk from going round such a loop forever.

The obvious remedy is a public counter that must be larger in a proof than in the proofs it verifies. In a private payment system that causes three new problems. The counter shows how much private work lies under a proof. A stranger can tag a proof with an unusual value, and recognize it later. And a stranger can hand over a proof whose counter is nearly exhausted, so that nothing can be built on it.

The *stamp rule* keeps the counter, as a proof's *rank*, and adds two ideas. First, many steps do not need it. They already descend from one type of proof to a simpler one, or shorten something such as a range of epochs (periods of 4,096 blocks), and so the circuits compare ranks only where nothing else falls. Second, when a proof changes hands its rank must equal a value fixed by public data. Those values are spaced widely enough for private work to fit between them.

The canonical values grow with the position of a proof's anchor in the life of its payment. With the design's main steps and a life of 128 blocks, every walk from a proof at one of these values, such as the release under a block's proof, has at most about $2^{24.63}$ nodes if that position is counted in eighths, runs of eight blocks, as the design's specification does, and at most about $2^{25.72}$ if it is counted in blocks, as [its prototype](../../code/systems/lattice-node-design/README.md) does (Theorem 1). In the prototype the rule takes at most 20 more constraints and 96 more range-checked bits in any step. We also show that honest work has room, if wallets arrange it in a certain way. The main price is that a payment's proof, once on the network, can be rerandomized or cut only as part of a move to a later block or a larger merge, or inside a block proof. Proposition 5 gives the sense in which that loss is forced.

The bound is combinatorial, so it holds whether the attacker is classical or quantum. The design uses it in an argument against classical attackers, which assumes that one level can be extracted ([Chapter 7](../../07-recursion.md) explains why) and multiplies the error of that extraction by the length of the walk. The rule is optional for the design, whose optional *ranked profile* adopts it as rule SR. The default profile assumes that walks end. Extraction of one level is not enough by itself, since with these loops one can contrive a verifier that satisfies it and still accepts false claims, by Theorem 1(c) and (d) in Part 5 of [the lattice merge proof](lattice-proof-node.md).

## 1. The rule in general

We use the model of Part 5 of that page. A proof shows a public *header* and its rank $\mathsf{st}$. Both consist of *words*, elements of a field $`\mathbb{F}_p`$. The proof is made by a *step*, a circuit that verifies some child proofs and constrains their headers and ranks $`\mathsf{st}_J`$ together with its own. A walk is a sequence of nodes in which each but the last comes with a satisfied step, and has the next as a child.

Before a proof goes to strangers it is *released*, which hides its history. A release takes two nodes. The first runs a step, and the second, in *mode B*, only verifies the first and copies its header and rank. The child of a B node is never a B node.

Now sort the headers into *strata*, which form a finite partial order. Headers that fit nowhere make up a least stratum. Give each stratum a *measure* $\mu$, which is a function of the header, a bound $m$, and a set of $c$ integers in $[0,2^{32})$. We call this a *stratification* if the parent's constraints alone put every edge from a parent to a child, apart from B's copies, in one of three classes.

- An **X edge** goes down to a lower stratum.
- An **M edge** stays in the stratum and moves the measure. A walk inside the stratum whose other edges keep $\mu$ has at most $m$ such edges.
- A **C edge** keeps the stratum and $\mu$, and compares the ranks. The parent's $\mathsf{st}$ lies in the stratum's set, and $`\mathsf{st}-\mathsf{st}_J-1`$ lies in $[0,2^{32})$.

We also require that on X and M edges no constraint's truth depends on $`\mathsf{st}_J`$. This is what lets a wallet build on a stranger's proof, whatever its rank.

For example, suppose that a proof covers epochs 0 to 99. If it was made from one that covers epochs 0 to 98 and a proof of a simpler type about epoch 99, its two edges are M and X, and no rank is read. If it was made by rerandomizing a proof for the same hundred epochs, its edge is C.

**Lemma 0 (length of a walk).** Let $p>2^{34}$. Under a stratification, a walk has at most

```math
2\sum (m+1)(c+1)
```

nodes, where the sum is over the chain of strata that it visits. In a stratum with $m=0$ that is entered only at the walk's first node, $c$ may be replaced by that node's rank plus one.

*Proof.* B nodes only copy, so set them aside, except for one that ends the walk. At least half of the nodes remain. X edges descend, so the walk visits each stratum in one stretch. There the M edges divide it into at most $m+1$ runs of C edges.

A counter in $`\mathbb{F}_p`$ can be decremented forever, so we must check that it falls as an integer. The parents of two consecutive C edges have ranks $\mathsf{st}$ and $\mathsf{st}'$ in $[0,2^{32})$, and $\mathsf{st}-\mathsf{st}'-1\equiv r \pmod p$ for some $r$ in that range. Both sides are below $2^{33}$ in absolute value, so the equation holds over $\mathbb{Z}$. The parents' ranks therefore fall strictly inside a set of size $c$, and a run has at most $c+1$ nodes. If the run starts the walk, they are also at most the first rank. ∎

The proof takes no fact from a leaf, from a sibling's step, or from a test outside the circuit below the first node. That matters, because we cannot argue upward from the leaves until we know that there are any. The lemma also appears as Theorem 46 of [the page on releasing and absorbing proofs](release-then-absorb.md).

The counter itself is known. [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) extract recursively to the *depth* of a predicate, the longest path that it allows. [Chakraborty et al.](https://eprint.iacr.org/2025/311) describe a visible counter that makes extraction end in malleable proofs, credit it to [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506), and note that it hides a derivation only among proofs at one level. They replace it by a hidden value under a new assumption, adversarial one-way functions. Steps with typed messages are those of [Chiesa, Tromer and Virza](https://eprint.iacr.org/2015/377). Fixing the counter by public data is Theorem 40 of [our page on releasing and absorbing proofs](release-then-absorb.md), which compares it on every edge but a release's copy, and bounds walks by about $2^{41}$ nodes.

## 2. The rule for the lattice-node design

From here on, an appendix cited by letter is one of [the design's](../systems/lattice-node-design.md). Appendix A specifies the types and steps, and we recall what the rule needs of them.

### Types and steps

A *stamp* is a proof of an anchor $\mathsf{anc}$, which names a block, and a set $S$ of at most 8,191 hashes. The hashes are held as the roots of a polynomial, and each *root* names a fact that is true at that anchor. A *version* of a payment, which is one proved instance of it, has a root for each spend or ordinary output, one for the fee together with the change that it is taken from, and a *bundle root* $b$ that says that the payment is signed and balanced. With two inputs, a payee and change, that makes five. A stamp with no spend in it can have anchor 0.

Stamps are built from proofs of lower types. Every proof has a rank, whatever its type, and carries a polynomial in two *columns* beside its header. We call the header and columns its *statement*. A stamp's header holds its type and anchor, and its columns hold the monic polynomial with the roots $S$, so the anchor and the set fix its statement.

| Type | What it shows | Steps that make it |
|-|-|-|
| STAMP | Every root in $S$ is true at the anchor | Flush, Join, Sig+Join, PClose, Merge, Unmerge, Lift, Unanchor |
| ACTS | The same, for up to six roots held in the header | Act1, Act2, ActOut, Lift |
| NOTE | A note exists and is unspent up to some epoch | NoteInit, Old, Bind |
| SEG | Given values, one per epoch, are absent from a range of epochs | Seg |
| TREE; PAIR | An epoch's published values, sorted into a tree of buckets; two such trees | RouteStore, TJoin; Pair |
| PCL | A parcel of those values, on its way to the buckets | Ingest, Route |
| STRETCH | One anchor leads to another | StretchExt, StretchJoin |
| PART | The sum of some of a payment's amounts. It is *open* during a pass over them, and then *closed* | Part, PMerge |
| OK | Signatures on one message, counted toward up to four threshold policies | Sig; Alg, Oj |
| KEC | The Keccak calls of one signature | Kec |

Flush moves the roots of an ACTS into a stamp. Join, Sig+Join and PClose are the *closing steps*, which add $b$, and with its join switched off Sig+Join is just Sig. Merge combines two sets by multiplying their polynomials, so that the sizes add even where roots repeat. Unmerge *cuts* a set to any subset, Lift moves to a later anchor along a STRETCH, and Unanchor takes $b$ alone to anchor 0. Payers who share a payment hide their sums with random *pair pads* that cancel, which Part and PMerge add.

Kec, Alg and Oj belong to the variant that verifies standard ML-DSA-87 signatures (Appendix D). There Alg checks one signature and outputs an OK marked *new*, and Oj, the *signer join*, adds it to the earlier signers.

Two more steps keep the header as it is. Id also keeps the columns, so a released Id rerandomizes a proof. Drop discards the columns of a TREE, SEG, NOTE, ACTS or OK, and refuses the other types.

The strata are the types, ordered by three chains:

- PCL < TREE < PAIR < SEG < NOTE < ACTS < STAMP;
- STRETCH < ACTS;
- KEC < new OK < OK < open PART < closed PART < STAMP.

### The constraints

The steps already check the types of their children, and that makes each edge between different strata an X edge. Only the edges inside a stratum need work. We write $R(e,n)$ for the range check $e\in[0,2^n)$, and a subscript $`J\in\{0,1\}`$ for a word of a child. The bit $f_J$ says that child $J$ is present, and an absent child's words read as 0.

The following steps move a measure. Several of them would allow a move of length zero, which the rule forbids.

| Step | Measure | Already checked | Added by the rule |
|-|-|-|-|
| StretchExt | A new header word $\mathsf{len}$ | | $\mathsf{len}$ is $`\mathsf{len}_0`$ plus the number of blocks added; the first block is present; $R(\mathsf{len},16)$ |
| StretchJoin | $\mathsf{len}$ | | $`\mathsf{len}=\mathsf{len}_0+\mathsf{len}_1`$; $`R(\mathsf{len}_J-1,16)`$; $R(\mathsf{len},16)$ |
| Route, when it splits a parcel | Depth of column 1 in the tree | The depth read has 5 bits, and the output is one deeper | The column read has depth $\mu(\text{child})$ |
| TJoin | Depth | The output's depth is the child's less one, and has 5 bits | |
| Seg | The epoch $e$ at which the range ends | The child's $e$ is below $2^{20}$, and the output's is 1 or 2 more | |
| Bind | The epoch $e$ reached | The child's $e$ is below $2^{20}$ | $R(e'-e-1,16)$, where $e'$ is the output's |
| Sig; Oj, on child 0 | Position of the last nonzero policy key $\mathsf{ak}$; then $\mathsf{need}$, the signatures still missing | Within a policy, $`\mathsf{need}<16`$ and the child's is one more | $\mathsf{ak}\ne0$; at a new policy the child's fourth key is 0 |
| Part, when it stays open | Position $\mathsf{pos}$ in the pass | $R(\mathsf{pos},8)$ | The first group of three positions is read |
| PMerge of two parts | The number $\mathsf{cnt}$ of amounts summed | $`\mathsf{cnt}=\mathsf{cnt}_0+\mathsf{cnt}_1`$; $R(\mathsf{cnt},8)$ | $`R(f_1(\mathsf{cnt}_J-1),16)`$ |

The remaining edges inside a stratum are C edges. The next table gives the *rank constraints*, those that read a rank, and all of them are added by the rule. The bit $\mathsf{sp}$ marks a split. The bit $g$ is 1 when the child in question is a STAMP, and 0 otherwise. (Id enforces only that $g=1$ needs a STAMP.)

| Step | Rank constraints |
|-|-|
| Id | $R(\mathsf{st},32)$, $`R(\mathsf{st}-\mathsf{st}_0-1,32)`$, $R((1-g)(\mathsf{st}-60),2)$ |
| Drop | $R(\mathsf{st}-60,2)$, $`R(\mathsf{st}-\mathsf{st}_0-1,16)`$ |
| Ingest | $R(\mathsf{st},13)$, $`R(\mathsf{st}-\mathsf{st}_0-f_0,16)`$ |
| Route | $R(\mathsf{st},13)$, $`R((1-\mathsf{sp})(\mathsf{st}-\mathsf{st}_J-f_J),16)`$ |
| PMerge | $R(\mathsf{st},6)$, $`R((1-f_1)(\mathsf{st}-\mathsf{st}_0-1),16)`$ |
| Act1, ActOut | $R(\mathsf{st},6)$, $`R(\mathsf{st}-\mathsf{st}_0-f_0,16)`$ |
| Lift | $R(\mathsf{st},32)$, $`R(\mathsf{st}-\mathsf{st}_0-1,32)`$, $`R((1-g)\,\mathsf{st},6)`$ |
| Merge, Unmerge, Unanchor, Flush, PClose, Join, Sig+Join | $R(\mathsf{st},32)$, $`R(g\,(\mathsf{st}-\mathsf{st}_J-1),32)`$ |

Ingest, and Route without a split, also check that the column read has depth $\mu(\text{child})$, so that their edges keep the measure. The steps in neither table get no new constraint. The rule replaces the plain rank of edit (e8), a 40-bit counter that the lattice merge proof compares on every edge (its Part 3), and it reads no clock.

### The values

The constraints give termination, and the choice of values keeps the rank from showing anything. A node that stays with its maker takes the least rank that its constraints allow. A proof that leaves takes a prescribed one, and the receiver tests it for equality, along with the whole header.

A proof normally travels in *slim form*, as a release under one more node. That node, the *slim Id*, is a public Id step with a compact encoding. The receiver sees the ranks of both, and tests both.

| What is sent | Release | Slim Id |
|-|-|-|
| A type below STAMP, except PCL | 62 | 63 |
| A stamp, on the network | $\mathsf{can}-1$ | $\mathsf{can}$ |
| A stamp, point to point | $\mathsf{can}-4$ | $\mathsf{can}-3$ |
| A stamp, under a final proof | $\mathsf{TOP}$ | none |

Public *evidence*, such as a TREE or a STRETCH, needs no hiding, so it may travel as an ordinary public node (mode P) at 62, with its slim Id at 63. A PCL travels at $2^{13}-1$.

A constant will do below STAMP, because the receiver goes on by an X or M edge. But strangers merge stamps again and again, so a stamp's canonical value must grow with something public. We use the anchor first and the size of the set second:

```math
\mathsf{can}=16\,\bigl(2^{13}s+|S|\bigr),\qquad |S|\ge1 .
```

The *slot* $s$ places the anchor within the life of the payment. A version has an expiry height $x$, and can be mined in the $G$ blocks that end there. We take $G=128$, and the consensus rules allow up to 144. For $\mathsf{can}$ to be defined, all roots other than bundle roots must have one expiry. Those roots hash it and a bundle root does not, so a stamp of bundle roots alone at a nonzero anchor takes the expiry that its message names. At anchor 0 we set $s=0$. Otherwise let $h$ be the anchor's height. The rule works with either of two ways to count, and requires $`1\le s\le s_{\max}`$.

| Slots count | $s$ | $`s_{\max}`$ | Used by |
|-|-|-|-|
| blocks | $h-x+G+1$ | $G$ | The prototype |
| eighths, with $h$ and $G$ multiples of 8 and $x+1$ a multiple of 64 | $\lceil (h-x+G+1)/8\rceil$ | $G/8$ | The specification (Appendix A, Section 1) |

For example, a payment of five roots in slot 1 travels at $16(8{,}192+5)=131{,}152$. Two such payments, merged, travel at 131,232. The merge, the release and the slim Id need three of the 80 values from 131,153 up to 131,232, the last of which is the slim Id's own. Cutting the merge back to one payment would have to return to 131,152, which the constraints refuse. Cutting it and lifting to slot 2 leads to 262,224, which they accept.

*Point to point* means between the parties who build one version, whose stamps hold only its roots, at most 241. These stamps sit 3 lower, so that a finished version can be released once more on its way to the network, with one value to spare for a retry. We call that extra release the *coat*.

A *final proof*, such as a block's, is made over a release at

```math
\mathsf{TOP}=(s_{\max}+1)\,2^{17}+48 ,
```

which exceeds every $\mathsf{can}$ by at least 64. Every verifier of a final proof tests this value (consensus rule K1).

### What wallets do

Honest parties keep to a *normal form*, which Appendix A, Sections 9 and 10, states as rules for wallets and relays. Its main clause is the first.

1. **A received proof below STAMP enters by an X or M edge only.** So a received ACTS is flushed or joined, and never extended or lifted. A received PCL is split or stored. Pads go on one's own parts, before those of others are merged in, and the merge that completes the sum checks that they cancel. Drop comes last.
2. **Received stamps enter last.** They are cut, lifted, merged in a balanced tree, and released under a slim Id. Merged anchors lie on one chain, and a node built over someone else's stamp is treated as someone else's.
3. **One's own stamps take at most one cut and one lift per branch.** A later lift, or a swap of the fee root, starts again from the uncut, unlifted node.
4. **A wallet never uses Unanchor,** since on its own stamp success would show the shape of its private tree. It makes the stamp $`\{b\}`$ only by a closing step with no ACTS or STAMP child. It keeps $`\{b\}`$, or the signatures, in order to renew an expired version.
5. **Each channel carries one format,** where a *channel* is a way of sending proofs, such as the network, a point-to-point link or a block. Messages name their expiry. Evidence is fetched by the party that uses it, and other received proofs are forwarded unchanged.
6. **A version that raises the fee takes a later default anchor than the one it replaces.** Otherwise its anchor would show who had kept a private node.

## 3. What the rule guarantees

### Termination

**Theorem 1 (termination).** From any proof with $\mathsf{st}\le\mathsf{TOP}$, every walk through the steps of Section 2 has at most

```math
D=2\,\bigl(\mathsf{TOP}+67+10\,(2^{20}+1)+170+33\,(2^{13}+1)\bigr)
```

nodes. [Its values](../../code/recursion/lattice-node-stamp-rule/README.md) are as follows.

| Slots count | $G=128$ | $G=144$ |
|-|-|-|
| eighths | $2^{24.63}$ | $2^{24.66}$ |
| blocks | $55{,}329{,}424\approx2^{25.72}$ | $2^{25.83}$ |

*Proof.* We check that the constraints give a stratification, and apply Lemma 0.

*Strata.* The type word is a constant of the step, or is copied (by Id, Drop and Lift). Only Alg marks an OK as new. Only Id and Drop can output a header outside the named strata, and only over a child with the same header, since the other steps check their children's types. So a walk meets such a header only if it starts there. Below STAMP we have $g=0$, so these two steps have $\mathsf{st}\in[60,63]$. Hence $c=4$, except that $c=2^{13}$ for PCL and $c=64$ for ACTS and closed PART. A step with a STAMP child outputs a STAMP (in Sig+Join, such a child forces the join). So that stratum is entered only at the first node, and there we may take $c=\mathsf{TOP}+1$.

*C edges keep the measure.* Id and Drop copy it, and PMerge with one child adds 0 to it. Ingest, and Route without a split, output the depth that they read, which is $\mu(\text{child})$. When Route has two children, both columns read have one depth.

*M edges are few.* On each M edge the parent's constraints range-check the measure, its own or the child's, and the measure is carried unchanged to the parent of the next M edge. So it moves as an integer.

- Depth rises by one down a TJoin and falls by one down a split, staying below 32. So $m=32$.
- For Seg and Bind, consecutive values of $e$ are below $2^{20}$ and fall by between 1 and $2^{16}$. So $m=2^{20}$.
- Consecutive lengths of a STRETCH are below $2^{16}$ and fall by between 1 and $2^{16}$. So $m=2^{16}$.
- At a new policy, the keys of an OK are $(\mathsf{ak},h_1,h_2,h_3)$ with $\mathsf{ak}\ne0$, and its child's are $(h_1,h_2,h_3,0)$. The position of the last nonzero key falls by one, which can happen four times. Otherwise the keys are equal and $\mathsf{need}$ rises, at most 16 times in a row. So $m=4\cdot17=68$.
- In Part, $\mathsf{pos}$ is below 256 and falls by between one and eight groups of three positions. So it falls by at least 3 each time, and $m=86$.
- In PMerge, $\mathsf{cnt}$ is below 256 and is a sum of two integers in $[1,2^{16}]$. So $m=255$.

The other strata have a constant measure and $m=0$. A walk that reaches PCL stays there, and the chain with the largest sum is this one.

| Stratum | STAMP | ACTS | NOTE | SEG | PAIR | TREE | PCL |
|-|-|-|-|-|-|-|-|
| $(m+1)(c+1)$ | $\mathsf{TOP}+2$ | 65 | $5(2^{20}+1)$ | $5(2^{20}+1)$ | 5 | 165 | $33(2^{13}+1)$ |

Twice its sum is $D$. ∎

For these steps the theorem discharges the design's termination assumption X2, and this $D$ is the one in its Theorems R and T (Appendix B). The design's other options, such as profile N, in which validators build the evidence, or the gap tree of its Appendix E, replace the steps for PCL, TREE, PAIR and SEG, and the theorem does not cover them.

### Room for honest work

The opposite worry is that the rule might refuse an honest party. A refusal that depended on private work would also reveal something about it. The rest of this section concerns refusals by the added constraints, and Theorem RF of Appendix C treats those with other causes. "Barring a collision" will mean outside the event Col of Appendix B, that a collision turns up in the design's hashes or commitments.

Fix one $G\le144$ and one way of counting slots. Then $`\mathsf{TOP}<2^{32}`$. The slot rises strictly with the allowed heights, so barring a collision, two nonzero anchors on one chain have equal slots under one expiry only if they are equal. Let the *role* $\rho$ be 1 point to point, where $|S|\le241$, and 0 on the network. Call a stamp *received* if its slim Id is at $\mathsf{can}-3\rho$ and its release is one lower. One's own stamp counts as received if it is kept in that format.

A *job* makes one stamp from $k\ge1$ inputs. They are received stamps $J$, with $1\le|S_J|\le8{,}191$, and at most one *own part*, a stamp built privately. Each input gives a nonempty part of its set, and the output set $S$ is the disjoint union of these, with $|S|\le8{,}191$. The output has an anchor $\mathsf{anc}$, and either is *final*, meaning released at $\mathsf{TOP}$, or has a role $\rho$. We use three conditions.

- **(Jb1)** Each input has anchor 0, or $\mathsf{anc}$, or an earlier anchor on the same chain with a STRETCH to $\mathsf{anc}$ at hand. And $\mathsf{anc}=0$ exactly when all inputs have anchor 0.
- **(Jb2)** Unless the output is final, its $\mathsf{can}$ is defined under an expiry $x$, and each received input with a nonzero anchor was received under that $x$.
- **(Jb3)** The own part is a tree of the party's STAMP nodes, each at its least value, which contains every STAMP child of its nodes, and ends in its share of $S$ at anchor 0 or $\mathsf{anc}$. Each node has more roots than any STAMP child of it, apart from one cut and one lift per branch. Its largest set has $n\le8{,}191$ roots, and $n\le|S|$ if $\mathsf{anc}=0$.

The job's *tail* is the work that remains, built over the slim Ids of the received inputs. It cuts each received input that gives less than its whole set, lifts each one whose anchor is neither 0 nor $\mathsf{anc}$, and merges the $k$ results in a balanced tree, with every node at its least value. It ends with a released Id and a slim Id at the output's values, or with a released Id at $\mathsf{TOP}$. The coat is the job with $k=1$, the same set and anchor on both sides, $\rho_J=1$ and $\rho=0$.

This is where the factor 16 in $\mathsf{can}$ comes from. At a fixed anchor, a path through a tail has at most one cut, thirteen levels of merges, a release and a slim Id. Those are sixteen steps, so a gain of one root pays for them all.

**Lemma J (room for a job).**

(a) If a nonempty tree of the steps of Section 2 over the slim Id of a received stamp $J$ ends in a received stamp, then either $`\mathsf{can}>\mathsf{can}_J`$, or $`\mathsf{can}=\mathsf{can}_J`$ with $\rho_J=1$ and $\rho=0$.

(b) Suppose (Jb1) to (Jb3), and that the output is not final. Barring a collision, the rank constraints of the tail hold if and only if $`\mathsf{can}>\mathsf{can}_J`$ for every received $J$, or the job is the coat. In the coat, one further node fits below the release.

(c) Under (Jb1) and (Jb3), the rank constraints of the tail to a final output hold. No step of Section 2 over a stamp at $\mathsf{TOP}$, other than B's copy, leads to a received or final stamp.

*Proof.* Apart from B, a step with a STAMP child outputs a STAMP by a C edge. From an integer $`\mathsf{st}_J<2^{32}`$ it allows exactly the greater values below $2^{32}$. So a path of $\ell\ge1$ steps can lead from $a$ to $`a'<2^{32}`$ if and only if $a'-a\ge\ell$. With every node at its least value, a node's rank is the largest $a+\ell$ over the paths into it. Hence the constraints of a tail hold if and only if every path has room.

(a) The path has at least one step, so $`\mathsf{can}-3\rho\ge\mathsf{can}_J-3\rho_J+1`$. Both values of $\mathsf{can}$ are multiples of 16, and the claim follows.

(b) Since $k\le|S|$, the merges take $\lceil\log_2k\rceil\le13$ levels, and at most 8 if $\rho=1$. Let $`\mathsf{can}>\mathsf{can}_J`$. Sizes lie in $[1,2^{13})$, so $s\ge s_J$. If $s=s_J$, the anchors are equal by (Jb1) and (Jb2), there is no lift, and $`\mathsf{can}-\mathsf{can}_J\ge16`$. The path from $J$ has at most $1+13+2=16$ steps if $\rho=0$, and $1+8+2=11\le16-3$ if $\rho=1$. If $s>s_J$, the gap is at least $16(2^{13}+1-8{,}191)=32$, and the path has at most $17\le32-3$ steps. Having $\rho_J=1$ only adds room. In the coat the room is 3, of which the release and the slim Id take 2.

On a branch of the own part, the first node has only X edges, so its rank is 0. At most $n$ steps add roots before the cut and $n$ after it. So the own part ends at $\mathsf{st}\le2n+2$, and the tail adds $\lceil\log_2k\rceil+2$. If $s=0$, the total is at most $3|S|+3\le16|S|-3$. If $s\ge1$, it is at most $`2n+17\le16{,}399<2^{17}`$.

Conversely, (a) leaves only the case $`\mathsf{can}=\mathsf{can}_J`$, $\rho_J=1$, $\rho=0$. There the room is 3, $s=s_J$ and $|S|=|S_J|$. If the job is not the coat, then $k\ge2$ and $J$ gives less than its set. A cut, a merge, a release and a slim Id take 4.

(c) We have $`\mathsf{can}_J\le16(2^{13}s_{\max}+8{,}191)=\mathsf{TOP}-64`$, and the path from $J$ has at most 16 steps. The own part fits as it did for $s\ge1$. Every received value is below $\mathsf{TOP}$, and a step over a stamp at $\mathsf{TOP}$ exceeds it. ∎

Condition (Jb3), like Appendix A, asks two things beyond the six clauses of the normal form: that sets grow, and that $n\le|S|$ at anchor 0. The second is needed. An own node at anchor 0 with $\mathsf{st}\ge14$, cut to one root, cannot be released there by this tail, since $\mathsf{can}$ is only 16. That refusal would show something of the private tree.

Below STAMP the question is simpler, because each party's count starts again from 0. It only has to stay under the value at which the proof leaves.

**Lemma N (room below STAMP).** Suppose that:

- received proofs below STAMP enter by X or M edges only, and own nodes that do not leave take their least values;
- the only C edge over an own node at a prescribed value (62 or 63, or $2^{13}-1$ for PCL) is that of the slim Id over the node at 62;
- with B nodes skipped, each maximal run of C edges consists, from the bottom, of $\ell$ steps other than Id and Drop, and then at most one Drop, one further Id, the release and the slim Id;
- $\ell\le59$ on ACTS and closed PART, $\ell\le2^{13}-1$ on PCL, where the run has no Id (and Drop refuses the type), so that a node that leaves is the last of these steps, and $\ell=0$ on the other types.

Then the rank constraints below STAMP hold at the values of Section 2, whatever the ranks of the received proofs.

*Proof.* No constraint on an X or M edge depends on $`\mathsf{st}_J`$. So the node at the bottom of a run has $\mathsf{st}=0$, unless it is itself the node that leaves, at 62 or $2^{13}-1$. Its range check allows that value, and at most the slim Id follows. Otherwise $\ell$ steps give $\mathsf{st}\le\ell$, taking the longer run where two children are compared. For ACTS and closed PART, $`\ell\le59<2^6`$. Then Drop takes 60, the further Id at most 61, the release or public node 62, and the slim Id 63, with all gaps below $2^{16}$. For PCL, the steps before the last have $`\mathsf{st}\le\ell-1<2^{13}-1`$, so the last may take $2^{13}-1$. ∎

### Two assumptions about the design's wallets

The two lemmas say which work fits. To apply them to the design's wallets, we need to know that the wallets' work has those shapes. We assume that, as NM and NJ. A *request* is what a party has been asked to prove. By the *receipt test* we mean the design's condition W1: a received proof is accepted only if it verifies and passes that design's admission test for objects, and its whole public part, rank included, equals a value fixed by the chain and the request.

**Assumption NM (work below STAMP).** In normal form, for own proofs built for a valid request and received proofs that pass the receipt test:

(i) The added constraints that read no rank hold.

(ii) Runs of C edges have the shape that Lemma N supposes. Each step on an ACTS adds a root, apart from one lift. Each step that adds pads, except the last, adds at least three, among at most 91 parties. At most one Drop and one further Id precede a release. A run on PCL has at most $2^{13}-1$ steps and no Id. Over an own node at a prescribed value, the only C edge is the slim Id's.

(iii) No received proof needs Drop, and no received closed PART needs pads.

These shapes leave a margin. An ACTS holds six roots, so $\ell\le7$, and a party has at most 90 pads, so $\ell\le30$, both against the lemma's 59. For PCL, Ingest multiplies into one column only, which holds at most 4,095 values. So we count at most 4,095 such steps and 26 levels of balanced merges, against 8,191.

Clause (i) does ask something of the receipt test. The added constraints refuse a few inputs that are acceptable without the rule, such as an empty stretch, or an OK that already has four policies when a fifth is opened. The receipt test must refuse those headers first.

**Assumption NJ (work on stamps).** Consider the procedures for wallets, provers and joint payments in Appendix A, Sections 6, 7 and 9. Leave out fee increases, renewals without a kept $`\{b\}`$, reorganizations, changes of $G$, and the retry of a release that has no slim form. In what remains, every step that outputs a STAMP lies in the own part or the tail of a job that meets (Jb1) to (Jb3). Here the release may sit on the last step in place of Id, and the coat may hold one further node. Received inputs give their whole sets. And in each job no input is received, or $k\ge2$, or the anchor rises, or the output is final, or the job is the coat.

### Hiding

Theorem H″ in Part 4 of [the lattice merge proof](lattice-proof-node.md) says, under its hypotheses, that two releases with the same statement and rank are statistically close, whatever they were made from. It survives the rule, because a child's rank is one more private input of the release. In the next lemma, modes, edits, lanes, lemmas and steps are those of Parts 3 and 4 of that page. There a release is a proof in mode A under a proof in mode B, each step is a table of constraints, and the public part holds the statement and the rank.

**Lemma NH (hiding).** Write the added constraints into the steps' tables, on wires of lane 15 and on the sources of edit V, with the proof's own rank as one more source. Remove the ranges of (e8), and keep its five copying constraints. Suppose that hypotheses (s), (t) and (c″) of Theorem H″ hold for the circuit without the rule, and that clause (t5) of Assumption (shape) holds for the tables with it: no constraint or link reads the cells of (e3) or the free cells of (e4), and only upper constraints read the wires of (e5). Then (s), (t) and (c″) hold with the rule. So Theorem H″ holds with the same bound, for steps that are true and admissible with the added constraints and wires.

*Proof.* The rule changes only upper constraints: the tables, the ties for the sources that they newly read, and the ranges that it removes. The word $\mathsf{len}$ is one of the header's 16 words.

*Mode A.* The new wires and the bits of the new range checks are functions of the headers and ranks of the step and its children, which are part of the input. They read no challenge, carry, free cell, idle lane or shift, so (t1) holds. The added constraints are true on the input, at all challenges, so (c″) holds. In Lemma S6, the new wires count in the step's block, whose cap is what *admissible* means. The bound for the bit columns takes every bit at its worst, and its Gaussian tail concerns only the idle lanes and column 0 (Section B of [the hiding release](../zero-knowledge/hiding-lattice-release.md)).

*Mode B.* The upper constraints have weight $1-\mathrm{mb}=0$, the selector is zero, and so are B's own range-checked words. The lower constraints are as before, and they copy A's rank, which is public. So B's readings, summands and masked columns are unchanged, which gives (t2) and (t3). The tables enter B's transcript only through entries of $`\lambda^*`$, A's wiring claim and the $`m_{J,t}`$. These are still values of one fixed table at shown challenges, whichever step A took and whatever its children's ranks were, which gives (t4).

Hypothesis (s) concerns the samplers alone. Steps (1) to (11) of Theorem H use the ranges of (e8) nowhere, and use the tables only through these hypotheses. ∎

Clause B of Appendix G extends Theorem H″ to the design's other changes to the fold, for true steps of shape (a) or (b) in Appendix C other than Kec. Besides (s) and (c″), it needs three facts about the tables that a program tests. These facts must hold for the tables with the rule, and the program [tests those tables too](../../code/systems/lattice-node-design/fold-check/tables.out).

### Released values

We can now return to the three problems of a plain counter: that it shows private work, carries tags and blocks progress. In the three theorems below, parties use the values of Section 2, and the channel fixes the role and the format, as normal form asks. The format is a release under its slim Id, a public node with or without one, or a final proof. A request names its expiry and its *branch id*, which identifies the consensus rules in force.

**Theorem 2 (hiding).** Barring a collision:

(i) The rank of a proof that leaves a party, and that of the node below its slim Id, are functions of its statement, the chain, the channel, and the expiry and branch id in the request.

(ii) Assume NM and NJ. In normal form, for valid requests and received proofs that pass the receipt test, the added constraints refuse nothing after receipt in the procedures that NJ covers.

*Proof.* (i) Below STAMP the value is a constant of the type and format. For a stamp it is $\mathsf{TOP}$, or else $\mathsf{can}-3\rho$ at the slim Id and one less at the release. The branch id fixes $G$, and the anchor fixes $h$. Indeed, consensus rule K5 hashes the anchor forward once per block, from a first anchor that has its own tag, so one anchor at two heights gives a collision.

(ii) NM(i) covers the constraints that read no rank. Below STAMP, the rest follow from NM and Lemma N. The constraints of an own part hold at the least values, since $`2n+2<2^{32}`$. For the tail we apply Lemma J to each case of NJ. With no received input, the condition in (b) is empty. If $k\ge2$, whole sets add, so $|S|>|S_J|$ and $s\ge s_J$. If $k=1$ and the anchor rises, then $s>s_J$. A final output falls under (c), and the coat with its further node under (b). A release on the last step only shortens every path by one. ∎

What part (ii) adds to its assumptions is room: if the work has the stated shapes, the ranks never run out. By part (i) and under the hypotheses of Lemma NH, each release of an admissible input hides as well as it does without the rule, and by part (ii), under NM and NJ, the added constraints refuse nothing after receipt in the procedures that NJ covers. The admission test now also reads the new wires. The column pads of Appendix C cover all of a step's wires, and with them the bounds on failing every try do not depend on what the wires hold. Lemmas R1 and R2 there hold for any true step and witness (for R1, other than Kec), given secret uniform pads, a model of rounding, conditions on the children and sets and, for a private step, a random hash with uniform commitment words. The rule changes none of these. So Theorem RF, on what a refusal reveals, applies under its hypotheses, with the added constraints counted in the truth of a step. Theorem P0 of Appendix B only applies Theorem H″ to each release in turn. So in these procedures it keeps its error terms, and so does Theorem J2 of Appendix F, which builds on it.

The rule does add a leak through forwarding. Releasing an unchanged NOTE, SEG or OK takes a C edge, so a received one can leave unchanged only by being forwarded. The next computer in the account to receive it can then tell where it came from.

**Theorem 3 (no tag, no block).**

(i) *Tags.* Fix the statement of a received proof below STAMP. Fix also the later steps, their other inputs, their output statements, the channels and the requests. In normal form, the verdicts of the added constraints and the least values of all later nodes do not depend on that proof's rank. Under the hypotheses of Lemma NH in both runs, and barring a collision, neither does the distribution of a later release whose step is true and admissible in both runs, up to the distance between two inputs in Theorem H″. For a stamp with a given anchor, set, expiry and branch id, a channel whose receivers run the receipt test, or rule K1 on a final proof, accepts only one rank, or one pair where it shows two, barring a collision.

(ii) *Blocking.* Take a job that meets (Jb1), all of whose inputs are received. The rank constraints of its tail hold if the output is final. Under (Jb2), and barring a collision, they also hold if $k\ge2$ and the inputs give their whole sets, or if the slot of $\mathsf{anc}$ is above those of all the inputs.

*Proof.* (i) The received proof enters by an X or M edge. So no constraint's truth depends on its rank, and neither does the parent's least value. Induction carries this to the later nodes. Their statements are fixed, so by Theorem 2(i) a release has the same public part in both runs, and Lemma NH applies. For the last sentence, these tests accept only the values of Section 2, which the given data and the channel fix, as in the proof of Theorem 2(i).

(ii) Apply Lemma J(c) and (b), where (Jb3) is empty. By (Jb1) and (Jb2), $s\ge s_J$, and whole sets add, so $|S|>|S_J|$. A higher slot gives $`\mathsf{can}>\mathsf{can}_J`$ whatever the sizes. ∎

So suppose that a block prover wants certain versions, with at most 8,191 roots in all, and holds accepted stamps that cover them. It assigns each root to one stamp, and leaves out the stamps that get none. If those that remain meet (Jb1), the rule lets it make a block proof at once. If they share an expiry as (Jb2) asks, it can also put their merge on the network, at once if at least two remain and none needs cutting, and otherwise at any anchor in a later slot for which they meet (Jb1) and (Jb2). A single stamp that needs no cut is forwarded as it is.

An attacker can still cause work and delay, by *stuffing* stamps with unwanted roots. Lifts aside, from $k$ stuffed stamps a block prover needs $k-1$ merges and up to $k$ cuts. If all their roots fit in one stamp it may merge first and cut once, since a path has no more steps in that order and the count in Lemma J(c) stands. On the network, repeated stuffing can renew the wait for the next anchor.

Part (i) speaks of releases. The bytes of a public node or a forwarded proof do depend on the ranks inside. The receipt test stops the ranks that it reads from being tags. But a forwarded proof keeps any other mark that its maker put in its bytes, such as the ranks of a public node's children, until the next release over it (see the remarks on Lemma F in Part 5 of the lattice merge proof). What reaches the chain is always made over a fresh release at $\mathsf{TOP}$. Finally, a release begins with an admission test of its witness, and that witness includes $`\mathsf{st}_J`$ wherever the step carries it, even on X and M edges. The theorem does not cover that test's verdict. For the steps and under the hypotheses of Theorem RF, the column pads keep a refusal independent of those wires up to the probabilities that it sets aside, as we saw after Theorem 2. The time spent on retries must be hidden separately.

**Theorem 4 (no state).** Barring a collision, the functions of Theorem 2(i) read no chain tip, clock, stored counter or cache. So a restored or cloned wallet gives the same ranks as the original to the same statement, on the same channel and for the same request.

*Proof.* They read the chain only for $h$, and the anchor fixes $h$ on every fork that contains it, as in the proof of Theorem 2(i). ∎

A wallet's caches (TREE, SEG and NOTE) enter by X and M edges, so their age and their maker do not affect the ranks either. Parcels, inner merges and the uncut own node do keep a private rank from one use to the next, and losing them means building them again. Renewal needs state too, because in normal form a wallet may not take $b$ back out of the stamp that it sent. One that loses both $`\{b\}`$ and the signatures cannot renew the version, and must build the payment again.

It is open to extend Theorem 2(ii) to the procedures that NJ leaves out. Fee increases need particular care, since they can show whether a wallet kept its state.

## 4. What the rule costs

The circuits hardly notice it. [The prototype](../../code/systems/lattice-node-design/README.md) has the constraints of Section 2 for the variant with the design's own signature, counts slots in blocks, and tests ranks on receipt. [Comparing its step sizes](../../code/recursion/lattice-node-stamp-rule/figures.out) with and without the rule, the rule adds 112 constraints, spread over 19 steps, and no hash calls. No step gains more than 20, where each has room for 1,436. The wide range checks draw on a separate supply of 1,408 bits, ten words of 64 bits and 48 of 16, and a step gains at most 96 of them. Normal form adds one Flush for each received ACTS, one closing node for a kept $`\{b\}`$, and three nodes for a coat.

The theorems cover the prototype only partly. Theorem 1 applies to that variant, whose [steps](../../code/systems/lattice-node-design/node) were checked by inspection to match the tables of Section 2. It does not extend to the build with standard ML-DSA-87, in which Oj carries no added constraints. Theorems 2(ii) and 3(i) concern wallets in normal form that run the receipt test NM requires. The prototype checks the ranks but not the additional conditions NM places on received headers. It also leaves unenforced the wallet and relay clauses on expiries, cuts, fee changes and caches (Appendix C, ranked profile).

The real cost is in what can be done with a stamp. One that is on the network cannot be rerandomized, cut or given another fee and then sent on at the same anchor, unless its set grows as well. Nor can its $b$ be taken out and sent on alone at anchor 0, where $\mathsf{can}$ is only 16. A merge for the network must have a single expiry, though a block proof may mix them. And $\mathsf{TOP}$ is the end of the line, so a reorganization needs the stamps that went into a block, and block provers must serve those.

Could a cleverer rule avoid this? Call a move *legal* if anyone may make it and release the result, whoever made the inputs, and suppose that legality depends only on the statements. Now let a rank be any map from the finitely many proofs to a well-order. Theorem 2 in Part 5 of [the lattice merge proof](lattice-proof-node.md) shows that the legal moves have no cycle, under either of two conditions.

- For every legal move and every valid input to it, the release gives a valid proof of higher rank with positive probability.
- For every legal move, an honestly released input is valid and the release raises its rank, except with probability $\gamma$. Each release is within statistical distance $\varepsilon$ of a distribution fixed by its statement, where $`\gamma+2\varepsilon<1/4`$.

**Proposition 5 (what is forced).** Suppose that a rank satisfies one of these two conditions, and that all merges and lifts of stamps with one expiry are legal, including merges with a stamp at anchor 0.

(i) These moves are not legal: Id; a cut that undoes a merge at the same anchor; and taking $`\{b\}`$ back to anchor 0 from a stamp into which it was merged. Of a fee swap and its reverse, at most one is legal.

(ii) So the wait for a later anchor before a cut can be released cannot be removed. A party that holds only a merge cannot in general release a part of it at the same anchor.

(iii) Suppose that a cut together with a lift is legal, that $\alpha$ anchors serve one expiry, and that a stamp holds $n$ roots. Then any bound on walks has $D\ge\alpha(\lfloor n/5\rfloor-1)$. If these moves are also legal across expiries, $\alpha$ counts the anchors of the whole chain.

(iv) No function of the statement alone decreases along every edge that the steps of Section 2 allow, including the edges of private nodes. So a quantity that bounds walks by decreasing needs some further word, such as $\mathsf{st}$.

*Proof.* (i) Each of these moves closes a cycle. Id does so alone, the next two do so with the merge that they undo, and a swap does so with its reverse. Part (ii) is the case of the cut.

(iii) Start from one version of five roots, and merge in others, one at a time, until the stamp is full. Cut back to one version while lifting to the next anchor, and repeat. Each merge adds at least one node to the walk back down this path. If expiries can mix, keep a version with a later expiry each time, and the path never has to stop.

(iv) A step can be used on the way to a release even if it is not a legal move by itself. Id keeps the statement, and so does Drop on a proof whose columns are already gone. Removing these two would not help, since a cut followed by a merge at one anchor can return to the same statement. ∎

As an example, set $n=8{,}191$ and $G=128$. If slots count eighths, one expiry covers 16 anchors, and the lower bound in (iii) is $2^{14.7}$, compared with our $2^{24.63}$. If slots count blocks, one expiry covers 128, and the bound is $2^{17.7}$, compared with $2^{25.72}$. Requiring a single expiry is a choice, and (iii) shows its benefit: a bound that does not increase as the chain lengthens. The losses in (i) are unavoidable only as long as the public data on which legality depends stay fixed. The rule takes advantage of this freedom in allowing a cut at the next anchor.

The restrictions below STAMP are a choice too. To see what they buy, consider in outline a natural alternative: one counter, compared on every edge, with a band of values for each type. Then a received proof's counter affects everything built on it. A NOTE handed over with a high value would make a later payment fail just when that payment's own prescribed value is small. Capping the values stops this, but the value under the cap shows how many steps of syncing went into the proof, and a proof just under its cap cannot be extended and handed on. Leaving the counter unread on X and M edges avoids all three.
