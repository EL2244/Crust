# A self-verifying proof from hashes: oracle proof, fold and hash format

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, lets anyone merge two proofs into one that can be merged again. Its proof system, Ragu, does this with elliptic curves. What does it take to do the same with a hash function alone?

This page specifies an 81 kB proof, built on BLAKE3, that can verify two proofs of its own kind. It is the proof system of the 81 kB variant of our [recursive design](../systems/recursive-design.md), a ledger that checks sums and signatures inside proofs that anyone can merge. The idea is to postpone the part of verification that reads the circuit, and to do it once for a whole tree of merges. We prove the parts of the system sound one at a time, for classical attackers and an ideal hash. Extracting witnesses through the recursion is an assumption, as is usual.

## 1. The idea and the results

A merge is a *recursive step*: a proof whose circuit runs the verifier on other proofs, its *children*. If a merge is to be a child in turn, the verifier must fit inside the circuit that it verifies. A verifier that reads the whole circuit is too large for that.

Our verifier needs the circuit for only two numbers. The constraints are given by matrices, and each number is a weighted sum of their entries, with weights taken from the proof's transcript. A recursive step does not compute these sums. It takes them from the prover as *hints*, finishes the verification as though they were right, and is left holding two unchecked claims about the matrices.

Now take a merge of two proofs. Each child leaves two such claims, and brings a third, its *accumulator*, which stands for all the claims beneath it. All six are about one fixed public table, which holds the matrices of every circuit that can be a child. The merge takes a random combination of the six and runs a sumcheck on it. What comes out is a single claim, that the table's multilinear extension has a certain value at a random point. We call this reduction the *fold*, and its result is the merge's own accumulator.

If any of the six claims was false, then the new one is false too, barring a rare choice of challenges. So a false claim made anywhere in a tree of merges survives all the way to the root. There a validator, who is outside any circuit and can afford to read the table, checks the root's claims directly. That settles every claim below.

Deferring the circuit in this way goes back to Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), whose approach [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) formalize as accumulation. Ragu likewise has one polynomial for all its circuits, settled at the root. The claims concern public data, so the idea needs no curve.

### What we prove

We measure soundness round by round. After each *prefix* of a transcript, some of the verifier's possible next challenges are *bad*: they could rescue a prover who is cheating. Their share of all challenges is the *density* of the bad set, and a round has $n$ bits if the density is at most $2^{-n}$. Some rounds gain bits by *grinding*, in which the verifier rejects unless certain bits of the challenge are zero, so that any prover must try many hashes.

- **One proof** (Theorem 1). For any circuit of one of our four sizes, every round has 132 bits, grinding included. An accepted transcript with true hints and no bad challenge yields a witness.
- **One fold** (Theorem 2). Each round has at most 191 bad challenges out of $2^{192}$. If an accepted fold meets none of them and its result is true, then so are all the claims that went into it.
- **One step, with an ideal hash** (Theorem 3). Model the verifier's hash calls as a random function, and the circuits as code that is fixed before the first query. After $Q$ queries, every proof accepted on those queries reads as a transcript with no bad challenge, except with probability $Q(\epsilon+2^{-243})+\frac{3}{2}Q^22^{-256}$, where $\epsilon$ bounds the densities. The same holds, separately, for folds run outside circuits.
- **A graph of proofs** (Theorem 4). Suppose that the circuits correctly express the verifier and the fold. (Lean derives this, for its own model of the verifier, for witnesses that name the true set of circuits and for children with true hints, from a check of the circuit files that runs as compiled code; see section 8.) Take a finite acyclic graph of proofs, linked as their extracted witnesses say, with no bad challenge in any proof or fold. If the root is accepted, then every witness satisfies its circuit, or the graph holds a hash collision.

The 132 bits are four more than [our profile P1](../../conventions.md#security-bounds) asks. With them, the second term of Theorem 3, for collisions of 256-bit digests, [is the larger](../../code/recursion/self-verifying-proof-format/hash_format.out) from about $2^{123.4}$ queries on, so it limits $Q$ where the bound nears 1. We have no quantum form of Theorem 3. In the format of [our standard-parts design](../systems/standard-parts-design.md) (Appendix H), with an oracle on whole messages, the quantum bound at the same round error reaches 1 at $2^{64.3}$ queries, and there the round error is the limit.

These results do not join into one bound. A circuit that verifies a proof computes the hash itself, from the code of BLAKE3, and so leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). Theorem 3 therefore says nothing about a child found inside a witness. The design assumes that a feasible extractor, with no signer's key and no new signature, finds the witnesses of the whole graph (section 7). The theorems are evidence for that assumption, but do not imply it.

### What it costs

The accumulator takes 1,320 of a mergeable proof's [80,864 bytes](../../code/recursion/self-verifying-proof-format/levels.out). A circuit of this size has room for 3,903 hash calls, and a second child adds 1,824, so two children just fit. [We count](../../code/recursion/recursive-build-census/hash_calls.out) 3,809 calls to verify and fold them, and 34 for the merge itself. The postponed work falls on the validator, who evaluates all the matrices at each check. In [our implementation](../../code/shared/recursive-proof) these have [23.6 million entries, stored as 5.9 million](../../code/recursion/recursive-build-census/order/order.out), beside fixed bit matrices with [39.7 million ones](../../code/recursion/self-verifying-proof-format/block_triples.out). On one core, a step of this size [takes about 0.3 s](../systems/build-timings.md) to prove, and the validator's check 8 to 10 ms.

The proof is this short partly because its last spot checks rest on a theorem of our own about Reed–Solomon codes, which supplies most of their 132 bits (section 4). The design's 128 kB variant [does without that theorem](../short-proofs/self-verifying-proof-coding.md).

Our subject here is soundness, and other pages treat [hiding](../zero-knowledge/proof-cycle-node-hiding.md) and completeness, both [of the prover](../systems/honest-prover-completeness.md) and [of the circuits](../zero-knowledge/proof-cycle-node-completeness.md). For the sake of hiding, most circuits contain a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a prover who knows a hash preimage of a public constant may claim anything. Nobody generates a secret for it, but whoever found a preimage could forge proofs. Every payment also rests on a *history proof*, which shows that the notes it spends were not spent in an earlier period of the chain. That proof has a format and [an analysis of its own](../short-proofs/recursive-inner-proofs.md), outside the theorems here.

## 2. Tables, circuits and the registry

A witness is a table of 64-bit words, cut into *blocks* of 256 words. A block holds one hash call, that is, one BLAKE3 compression, and obeys fixed constraints on its bits. A circuit adds *glue*: constraints on whole words, which wire the blocks together and do field arithmetic.

Letters that this section does not fix are local to their sections, as are the subscripted $r_e$ and $b_l$ of section 3.

### Fields and polynomials

A *word* is an element of $`K=\mathbb{F}_2[\mathsf{x}]/(\mathsf{x}^{64}+\mathsf{x}^4+\mathsf{x}^3+\mathsf{x}+1)`$, with bit $i$ at $\mathsf{x}^i$. Most challenges lie in $F=K[\mathsf{y}]/(\mathsf{y}^3+\mathsf{y}+1)$, whose $q=2^{192}$ elements take three words each. In both fields, adding and subtracting are XOR.

We read a vector $f$ as a polynomial in two ways. Sumcheck uses its multilinear extension

```math
\tilde{f}(r)=\sum_p\mathrm{eq}(r,p)f_p,\qquad\mathrm{eq}(r,p)=\prod_i(1+r_i+p_i),
```

where the $p_i$ are the bits of $p$, low bit first. One challenge $\rho$ can stand for a whole point $\rho^{[n]}=(\rho,\rho^2,\rho^4,\ldots,\rho^{2^{n-1}})$, because the $\mathrm{eq}(\rho^{[n]},p)$, $`p<2^n`$, are a basis of the polynomials in $\rho$ of degree below $2^n$.

Encoding uses the univariate polynomial $\hat{f}=\sum_p f_pX_p$, in the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), which suits binary fields. Put $\sigma_0=X$ and $`\sigma_{j+1}=\sigma_j^2+\sigma_j`$. Then $X_p$ is the product of the $\sigma_j$ over the set bits $j$ of $p$, and has degree $p$.

The evaluation point with number $a$ is $\omega(a)=\sum a_i\beta_i$. Here the $\beta_i$ are the Cantor basis of $K$: $\beta_0=1$, and $\beta_i$ is the root of $`\beta_i^2+\beta_i=\beta_{i-1}`$ whose bit 0 is clear. The polynomial $\sigma_j$ vanishes on the first $2^j$ points and has derivative 1. So the Lagrange basis on those points is simply $L_i(z)=\sigma_j(z)/(z+\omega(i))$.

### Shapes and tables

The prover lays its table out in rows, encodes each row by a Reed–Solomon code, and commits to the columns in a Merkle tree. Until section 6 we treat a commitment as an *oracle*, from which the verifier reads a few columns. A random combination of the rows, a *row fold*, gives a single row, which is cut into shorter rows and committed again. Each such commitment is a *level*.

A *shape* fixes these sizes, and there are four. *Pool* is the mergeable proof that wallets release, and is the only shape that hides its witness. *Seal* is the final proof in a block of the chain. *Big* merges many proofs at once, and *Mid* is a step from Big back down to Pool. We call Pool and Seal *narrow*, and Big and Mid *wide*.

| Shape | $b,R$ | Levels $`(\kappa_l,d_l,t_l,\mathsf{g}_l)`$ | $k,r,\mu$ | Words in a proof |
|---|---|---|---|--:|
| Pool | 12, 52 | (6, 13, 48, 21), (5, 13, 16, 16) | 496, 101, 16 | 9,943 |
| Seal | 11, 52 | (6, 14, 36, 21), (4, 14, 14, 20) | 496, 112, 16 | 7,315 |
| Big | 17, 106 | (7, 11, 237, 16), (4, 10, 91, 14), (4, 9, 32, 14) | 960, 97, 32 | 51,556 |
| Mid | 14, 106 | (7, 12, 63, 17), (5, 11, 21, 16) | 640, 98, 32 | 17,212 |

A table has $2^b$ blocks and $R$ rows, and the levels are numbered $l=0,\ldots,J$. Level $l$ folds $2^{\kappa_l}$ rows into one. After $`\mathsf{g}_l`$ bits of grinding, it is queried once in each of $t_l$ subtrees of height $d_l$. The last level has rows of length $k$, is tested with $r+1$ pairs of seeds, and ends in one more row fold, by a factor $\mu$. Put $`m_l=b+8-\sum_{i\le l}\kappa_i`$. The code of level $l$ has dimension $k_l=k2^{m_l-m_J}$, on the first $n_l=t_l2^{d_l}$ points. [A script](../../code/recursion/self-verifying-proof-format/levels.py) adds up the words of a proof from the messages of sections 3, 4 and 6.

Word $`j<256`$ of block $`u<2^b`$ is $W[u,j]$. The top $\kappa_0$ bits of $j$ give its *row*. The other bits of $j$, with $u$ above them, give its *position* in that row. Rows from $R$ on are zero, and so are positions from $k_0$ on. Pool, for example, has 52 rows of 15,872 words, each encoded on 393,216 points. Their fold is cut into 32 rows of 496 elements, each encoded on 131,072 points.

A Pool table also has two masks. The blocks $`u<64`$, which are the positions below 256, form the *mask zone*, and there is one more row $G\in F^{k_0}$. The other shapes have neither. We write $`u_{*}`$ for the first block outside the zone, and $z_u$ for the vector of the bits of block $u$, whose entry $(i,j)$ is bit $i$ of word $j$. On the zone, $z_u$ is read as zero.

### The relation

A *circuit* is a shape and 32 matrices $M_s$ over $F$, of which 21 are used. Each has $2^{b+2}$ rows, and a column for each word $(u,j)$. The constraints inside a block are a triple $(\mathsf{A},\mathsf{B},\mathsf{C})$ of $2^{14}\times 2^{14}$ bit matrices. One triple is fixed for all narrow circuits, and another for all wide ones.

A statement is eight words $x\in K^8$, with $x_0=1$. Put $w_s=M_sW$, and multiply vectors entry by entry. The table $W$ *satisfies* the circuit at $x$ if it meets three kinds of constraint:

- (bits) $\mathsf{A}z_u\cdot\mathsf{B}z_u=\mathsf{C}z_u$ for all $u$;
- (glue) $w_0w_1=w_2$, $w_3=0$ and $`\sum_{i<8}w_{16+i}w_{24+i}=w_8`$, which give products, linear equations and sums of eight products;
- (public) $`W[u_{*},168+i]=x_i`$ for $`i<8`$.

### Inside a block

The intermediate values of the compression fill most of a block. Its inputs and outputs are these words:

| Words | Contents |
|---|---|
| 166 | counter |
| 167 | length (bits 0–7), flags (32–39), control bits (56–63) |
| 168–175 | message |
| 176–179 | chaining value, *cv* |
| 180–183 | a digest, *cur* |
| 184–187 | lower 32 bytes of the output |
| 188–192, narrow | a 64-bit adder, with carry in and out |
| 190–193, wide | upper 32 bytes of the output |

BLAKE3 is made of XORs, rotations and additions modulo $2^{32}$. Call an XOR of bits of the block a *linear form*. XORs and rotations map linear forms to linear forms, so they cost nothing, and only the additions need constraints. An addition of 32-bit values $s$ and $y$, with carry $c_i$ into bit $i$, needs one product per bit:

```math
(s_i+c_i)(y_i+c_i)=c_i+c_{i+1}.
```

The two triples differ in what they commit. A *wide* block commits the carries $`c_1,\ldots,c_{32}`$, takes $c_0=0$, and has the sum as the linear form $s+y+c$. It adds three values $a,a',m$ by two additions, in that order.

A *narrow* block starts from the sum $o$, given as a linear form in committed bits, and defines the carries by $c=s+y+o$. It has the constraint above for $`i<31`$, and one more that says $c_0=0$. To add three values $a,a',m$, it first commits $v$ with $(a+m)(a'+m)=v+m$, bit by bit. It then adds $s=a+a'+m$ and $y=2v$, that is, their XOR and $v$ shifted up one place.

In both, linear constraints equate the output words with their linear forms. There are no constant terms, since BLAKE3's constants IV are multiplied by control bit 56.

The other control bits serve cur. Cut cv and the message into six pieces of 16 bytes, and cur into two. For $`h<6`$, a constraint says that bit $57+h$, times the XOR of piece $h$ with piece $h\bmod 2$ of cur, is zero. So that bit *selects* piece $h$. In a Merkle path, this is how a bit of the index puts the current digest on the left or on the right. In a narrow block, setting bit 63 makes cur the upper 32 bytes of the output. Appendix B gives the place of every bit.

**Lemma 1 (blocks).** Let (bits) hold for a block outside the zone. If bit 56 is set, the block's outputs are those of the BLAKE3 compression on its inputs. In any case each selected piece equals its piece of cur. In a narrow block, the XOR of words 188 to 190, together with the carry out, is the integer sum of words 188 and 189 and the carry in. Every wire of the computation is a linear form.

*Proof.* On bits, $(s+c)(y+c)+c$ is the majority $\mathrm{maj}(s,y,c)$, which is the next carry. Go through the additions in order. If $s$ and $y$ are right, then $c_0=0$ and the constraints make every carry right, so $s+y+c$ is the sum. This uses no property of the linear form $o$. Likewise $v=\mathrm{maj}(a,a',m)$, and the integer sum of three values is their XOR plus twice their majority. The 64-bit adder, for which see Protocol 5.3 of [Diamond and Posen](https://eprint.iacr.org/2023/1784), works in the same way. ∎

So every constraint has degree at most two in committed bits and words. No wire is computed between the commitment and the check, which will matter in section 6.

### Sixteen circuits

The design has a fixed *registry* of sixteen circuits, and twelve of them verify proofs of this same family. A circuit has an *id*, and a *slot* for each child. A slot is the set of ids allowed there. A circuit's *rank* enters its hash keys and bounds the ranks of its children, and its number $\iota$ of *id bits* says how much of the registry its accumulator covers. The ids in a slot share one shape and one $\iota$.

| Circuit and id | Job | Shape, rank, $\iota$ | Slots |
|---|---|---|---|
| `hs` 1, `hv` 3 | start a cache of facts about history | Pool, 0, 3 | none |
| `up` 2 | update one cache from another | Pool, 0, 3 | twice $`\{1,2,3,4\}`$ |
| `bd` 4 | tie cached facts to a note's key | Pool, 0, 3 | $`\{1,2,3,4\}`$ |
| `null` 8 | check the first signatures | Pool, 0, 5 | none |
| `sgx` 9 | check one more signature | Pool, 0, 5 | $`\{8,9\}`$ |
| `pay` 5 | spend, with a history proof | Pool, 1, 5 | none |
| `val` 10 | spend, with a cache | Pool, 1, 5 | $`\{1,2,3,4\}`$ |
| `rl` 11 | attach signatures to spends | Pool, 2, 5 | $P'$ |
| `mg` 6 | merge two proofs | Pool, 2, 5 | twice $P'$ |
| `mv` 7 | reorder or drop payments | Pool, 2, 5 | $P$ |
| `wr` 16 | merge many Pool proofs | Big, 2, 5 | 64 times $P$ |
| `wc` 17 | merge Big proofs, and drop payments | Big, 2, 5 | 8 times $`\{16,17\}`$ |
| `dn` 18 | step down to Mid | Mid, 2, 5 | $`\{16,17\}`$ |
| `imp` 19 | step down to Pool | Pool, 2, 5 | $`\{18\}`$ |
| `seal` 65 | make the final proof | Seal, 3, 5 | $`\{7,11\}`$ |

Here $`P=\{5,6,7,10,11,19\}`$ and $`P'=P\cup\{8,9\}`$. Ids 1 to 4 fit in three bits, and ids 12 to 15 are left for variants of the design. The id of `seal`, which is never a child, is $2^{\iota+1}+1$, beyond what an accumulator covers. A supplement states [what each circuit proves](self-verifying-proof-relations.md).

The *registry key*, written key, names all of this. It is a BLAKE2b digest of the wide triple and, for every circuit, of its id, rank, number of slots, $\iota$, and a BLAKE3 digest of its shape and matrices, its triple included. No circuit contains the key, which depends on them all. A circuit takes it as part of its witness.

### The master table

The fixed table of section 1 is the *master table* $\mathsf{M}[\varrho,u,j,s,\mathrm{id}]$. Its indices have 19, 17, 8, 5 and 5 bits, in this order, 54 in all. For $`0<\mathrm{id}<32`$, it holds the entry of that circuit's $M_s$ at row $\varrho$ and column $(u,j)$. At $\mathrm{id}=0$, the values $s=0,1,2$ hold the narrow $\mathsf{A},\mathsf{B},\mathsf{C}$ and $s=3,4,5$ hold the wide ones, with column $(i,j)$ at $u=i$. Everything else is zero.

We put $`\mathsf{M}_5=\mathsf{M}`$. The circuits with $\iota=3$ need only a corner of it, the restriction $`\mathsf{M}_3`$ to indices of 14, 12, 8, 5 and 3 bits, 42 in all.

A *matrix claim* $(\mathsf{w},v)$ is a table of weights and a value, and is *true* if $\langle\mathsf{w},\mathsf{M}\rangle=v$. An *accumulator* for $\iota$ is a point $\mathsf{p}$, of 54 or 42 elements of $F$, and a value $v$. The *decider* accepts it if $`\tilde{\mathsf{M}}_{\iota}(\mathsf{p})=v`$.

### Objects

What passes from one prover to the next is an *object* (id, rank, out, acc, proof). Its *output* out is a digest of what it proves, and acc is its accumulator. With the keyed hash of section 6, its *header* and its statement are

```math
\mathrm{hd}=H_{\mathrm{agg}}(\mathrm{id},\mathrm{rank},\mathrm{key},\mathrm{out},\mathrm{acc}),\qquad x=(1,\mathrm{hd},\mathrm{id},\mathrm{rank},0).
```

We write $V^{\circ}$ for the verifier of sections 3, 4 and 6. It reads no matrix, takes two hints $v_1,v_2$, and outputs two matrix claims. This is the part that runs inside circuits. $\mathrm{Check}^{\circ}$ accepts an object if its id is in the registry, $V^{\circ}$ accepts it with true claims and the decider accepts acc. Validators run Check, which also tests the rank.

The ledger computes id and out from its payments, so only acc and the proof are sent. They take 80,864 bytes for `rl` and `mv`, and 59,840 for `seal`.

## 3. The front: from constraints to one linear claim

Without its masks, a proof follows the outline of Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329). The proof's first half, the *front*, reduces all the constraints to one linear claim about one row. It has three stages. A *zero check* combines the constraints with random weights and removes their products by sumcheck, leaving a claim that is linear in the table's bits and words. A *ring switch* turns the part about bits into a claim about words, which are what the code encodes. Then the rows are folded. Narrow and wide shapes differ only in the zero check. The steps marked Pool serve hiding, and can be skipped at a first reading.

### Defects and moves

We follow the round-by-round analysis of sumcheck by [Canetti et al.](https://eprint.iacr.org/2018/1004), as in section 2 of [the inner protocols of our tower design](../short-proofs/tower-inner-protocols.md), a fixed stack of proofs. Fix any table. A *claim* $(v,\Phi)$ says that a function $\Phi$ of the table has the value $v$. Its *defect* $v+\Phi(W,G)$ is zero just when it is true. A constraint is a claim with $v=0$.

After each prefix the open claims have a vector $E$ of defects, and we show that a nonzero $E$ stays nonzero. For example, merge two claims with the weights 1 and $\alpha$. The new defect is $E_0+\alpha E_1$, and unless both claims were true, it vanishes for at most one challenge $\alpha$.

In general, a round is *faithful of degree* $d$ if two things hold. The new defects are, up to nonzero factors, the values at the round's challenges of polynomials of total degree at most $d$, fixed before those challenges. And if all these polynomials are zero and the round's checks pass, then $E=0$. For $E\ne 0$, call the zeros of the first nonzero polynomial bad. They have density at most $d/q$, and at any other challenge $E$ stays nonzero or a check fails (Lemma 1 there).

Every round is made of five faithful *moves*. Moves on disjoint parts of $E$ can share a round, and pay only the largest degree.

- **(M) Merge** defects, with linearly independent polynomials in the challenges as weights. Defects that are merged on the side, by the challenges of other moves, are said to *ride*.
- **(I) Interpolate.** Here $`\Phi=\mathcal{L}(\mathsf{h}^{*})`$, for a linear map $\mathcal{L}$ and a polynomial $`\mathsf{h}^{*}`$ that the table determines. The prover's message fixes a polynomial $\mathsf{h}$ with $\mathcal{L}(\mathsf{h})=v$. At a challenge $y$, the new claim is $`(\mathsf{h}(y),\mathsf{h}^{*}(y))`$.
- **(O) Open.** Here $\Phi$ is a public function of simpler quantities. The prover sends values for them, which become the new claims. That they give $v$ is either checked or used to define one of them.
- **(R) Rewrite** the defects by a map with trivial kernel.
- **(Z) Pads.** Read an element as what was sent plus a *pad* from the table.

We write $c$ for the running value of the main claim. "Draw $y$ [$`d`$]" means that the verifier draws a uniform $y\in F$, in a round of degree $d$. Two kinds of sumcheck round recur. Both are (I), for a quadratic $\mathsf{h}=h_0+h_1Y+h_2Y^2$ whose unsent coefficient follows from $c$.

- A *sum round* has $\mathcal{L}=\mathsf{h}(0)+\mathsf{h}(1)$. Send $h_0,h_2$, draw $y$, and set $c=h_0+y(c+h_2)+y^2h_2$.
- An *eq round* at $r$, for a sum weighted by $\mathrm{eq}(r,\cdot)$, has $\mathcal{L}=(1+r)\mathsf{h}(0)+r\mathsf{h}(1)$. Send $h_1,h_2$, draw $y$, and add $(r+y)h_1+(r+y^2)h_2$ to $c$.

A term of the claim that is free of the round's variable passes an eq round unchanged, and a sum round multiplies it by $y$.

In Pool, each element sent from N2 to L2 below, and in the sum rounds of L4, has a pad $G[p]$ added, with $p=97,\ldots,127,191,\ldots,236$ in order of sending. The verifier computes with what is sent, so $c$ picks up a term $\langle\mathsf{G},G\rangle$ with public weights $\mathsf{G}$. A pad enters $\mathsf{G}$ with the factor that its element has in $c$, and sum rounds scale $\mathsf{G}$.

### The commitment

**C0.** The prover sends the oracle $U_0$. Its column number $`x<n_0`$ holds the values $`\hat{W}_j(\omega(x))`$ of the $R$ rows, followed in Pool by the three words of $\hat{G}(\omega(x))$. Pool stores a column as $`(s,\ U_0(x)+Ts)`$, with a salt $s\in K^8$. The matrix $T$ has entries $`T_{i,i'}=a_{i+i'}`$, and $a\in K^{62}$ is sent with the oracle.

### The narrow zero check

The three families of product constraints run side by side as three *lanes*, each of the form $ab+c=0$: the bit constraints, the glue's products, and its sums of eight products. Two tricks serve the bit lane. Its defects are bits, so 64 of them can be packed into a word by the fixed weights $\mathsf{x}^n$, with no challenge. And six more index bits become a single variable $Z$, settled in one round instead of six. This *univariate skip*, like the eq round, follows [Gruen](https://eprint.iacr.org/2024/108).

Bit constraint $(i,j)$ has index $256i+j$. Fix the constants $r_e=\mathsf{x}^{2^e}/(1+\mathsf{x}^{2^e})$ for $`e<6`$, and $`\varpi_i=1/\mathrm{eq}(r_{3..5},i)`$. The lanes are tables on $`y\in\{0,1\}^{b+8}`$:

- Lane 0 has $`a_0(Z,y)=\sum_{i<64}L_i(Z)(\mathsf{A}z_u)_{i,j}`$ at $y=(j,u)$, and $b_0,c_0$ likewise from $\mathsf{B},\mathsf{C}$.
- Lane 1 has $(a_1,b_1,c_1)=(w_0,w_1,w_2)$ at glue constraint $`y_{6..}`$.
- Lane 2 has $`(a_2,b_2,c_2)=(\varpi_iw_{16+i},\ w_{24+i},\ [i=0]\varpi_0w_8)`$ at $`i=y_{3..5}`$ and glue constraint $`y_{6..}`$.

The rounds test that $\sum_y\mathrm{eq}(r,y)\sum_l\eta^l(a_lb_l+c_l)$ vanishes at the first 64 points $Z$, that is, that it is a multiple of $\sigma_6(Z)$.

- **N0.** Draw $\rho$ [$`3\cdot 2^{b+2}`$]. Put $`r_{6..}=\rho^{[b+2]}`$ and $\eta=\rho^{2^{b+2}}$.
- **N1.** Send the quotient's coefficients $`R_0,\ldots,R_{62}`$, in Pool with pads $G[128+i]$. Draw $z$ [126], and reject if $\sigma_6(z)=0$. Set $c=\sigma_6(z)\sum R_iz^i$.
- **N2.** Run eq rounds at $`r_0,\ldots,r_{b+7}`$, drawing the $y_e$ [2].
- **N3** (Pool). Send $h_1,h_2$. Draw $\lambda_1$ [2], and add $\lambda_1h_1+\lambda_1^2h_2$ to $c$.
- **N4.** Send the factors $`a'_l,b'_l`$ of the lanes $l=0,1,2$. Draw $\alpha$ [8], and add $`\sum\eta^la'_lb'_l+\alpha a'_0+\alpha^2b'_0+\alpha^3a'_1+\alpha^4b'_1+\alpha^6a'_2+\alpha^7b'_2`$ to $c$. In Pool, the factor of each pad is $\lambda_1$ times its element's power of $\alpha$.

The first term of N4 cancels the products, so what remains is linear. For the next stage put $\eta'=1$, $`\mathsf{r}(256i+j)=L_i(z)\,\mathrm{eq}(y_{0..7},j)`$, and $`\mathsf{b}(u)=\mathrm{eq}(y_{8..},u)`$ outside the zone and zero on it. These last two are the weights of a bit constraint and of a block.

### The wide zero check

The wide zero check takes four blocks at a time. By an embedding of the kind that [Cascudo and Giunta](https://eprint.iacr.org/2021/694) use, it packs one bit from each into a byte, so that one product in $\mathrm{GF}(2^8)$ holds all four ANDs. It skips eight index bits instead of six, and draws some weights from $K$. One 64-bit challenge would be too weak, so the defects get two checksums, which force a cheater to be lucky three times. The glue lanes 1 and 2 are as above, and run separately.

The packing uses constants $`\phi_{\mathsf{n}},\psi_{\mathsf{n}}\in\mathrm{GF}(2^8)\subset K`$, $`\mathsf{n}<4`$, listed in Appendix B. [A script](../../code/recursion/self-verifying-proof-format/block_triples.py) checks that $`\sum\phi_{\mathsf{n}}=1`$ and $`\mathrm{Tr}(\psi_{\mathsf{n}}\phi_{\mathsf{n}'}\phi_{\mathsf{n}''})=[\mathsf{n}=\mathsf{n}'=\mathsf{n}'']`$, for the trace from $\mathrm{GF}(2^8)$ to bits.

Split the bits of $u$ into $`\mathsf{e}=(u_0,u_{11..})`$, $`\mathsf{n}=u_{2,3}`$ and $`\delta=(u_1,u_{4..10})<256`$. A bit constraint has a *gate* index $g$, and is empty if $`g_{7..9}\ge 6`$. Its row in $\mathsf{M}$ is $`(g_{6..13},g_{0..5})`$. Put

```math
a_0(Z,\mathsf{e},g)=\sum_{\delta,\mathsf{n}}L_{\delta}(Z)\phi_{\mathsf{n}}(\mathsf{A}z_u)_g,
```

with $b_0,c_0$ likewise. Put also $\chi=a_0b_0+c_0$ and $`\mathsf{z}=(g_6,u_0,g_{10..13},u_{11..})`$.

- **W0.** Draw $\theta,\rho\in F$ and $\varkappa_0,\ldots,\varkappa_7\in K$. Define $r,\eta$ as in N0, $\theta_i=\theta^{2^i}$ and $`f_n=\mathrm{eq}(\theta_{0..2},n)\,\mathrm{eq}(\varkappa_n^{[b-5]},\mathsf{z})`$. The weights are $`\Omega=\mathsf{x}^{g_{0..5}}\mathrm{eq}(\theta_{5..12},\delta)(f_n+f_6+\mathsf{x}^{5-n}f_7)`$ where $`n=g_{7..9}<6`$, and 0 elsewhere.
- **W1.** On lanes 1 and 2, run eq rounds at $`r_3,\ldots,r_{b+7}`$, drawing the $y_e$ [2]. Their running value starts at 0 and ends at $c'$. Put $`y_{0..2}=y_{3..5}`$.
- **W2.** Send $`\mathsf{v}_0,\ldots,\mathsf{v}_6`$, and define $`\mathsf{v}_7=\sum_{j<7}\mathsf{v}_j^{2^{7-j}}`$. These stand for the eight terms of the trace. Draw $\gamma$ [7], and put $`\Omega_{\gamma}=\sum_{j<8}\gamma^j\Omega^{2^j}\sum_{\mathsf{n}}\psi_{\mathsf{n}}\mathrm{eq}(\theta_{3,4},\mathsf{n})^{2^j}`$.
- **W3.** Send the coefficients $h_p$, $p\le 765$, except for $`h_{255}=\sum\gamma^j\mathsf{v}_j`$. Draw $z$ [765], and reject if $\sigma_8(z)=0$. Set $c=\hat{h}(z)$.
- **W4.** For each of $`u_{11},\ldots,u_{b-1},u_0,g_{13},\ldots,g_0`$, run a cubic sum round: send $h_0,h_2,h_3$, draw $y'$ [3], and set $c=h_0+y'(c+h_2+h_3)+y^{\prime 2}h_2+y^{\prime 3}h_3$.
- **W5.** Send $`a'_0,b'_0,c'_0,a'_1,b'_1,a'_2,b'_2`$. Check that $`(a'_0b'_0+c'_0)\sum_{\delta}L_{\delta}(z)\tilde{\Omega}_{\gamma}(\delta,y')=c`$. Draw $\alpha$ [9], and put $\eta'=\alpha^9$. Set $c$ to $`c'_0+\eta'(c'+\eta a'_1b'_1+\eta^2a'_2b'_2)`$ plus the six terms in $\alpha$ of N4.

The weights for the next stage are $\mathsf{r}(g)=\mathrm{eq}(y',g)$ and $`\mathsf{b}(u)=\mathrm{eq}(y',\mathsf{e})\phi_{\mathsf{n}}L_{\delta}(z)`$, where each bit meets its own challenge from W4.

### From bits and words to one row

After either zero check, add $`\alpha^8\tilde{x}(y_{0..2})`$ to $c$, for the public constraints. The claim is now

```math
c=\Big\langle N,\sum_u\mathsf{b}(u)z_u\Big\rangle+\langle\Gamma+\Gamma',W\rangle+\langle\mathsf{G},G\rangle.
```

The weights $\Gamma'$ are $`\alpha^8\mathrm{eq}(y_{0..2},i)`$ at the public words $`(u_{*},168+i)`$. The matrices enter only through

```math
N=\mathsf{r}^T(\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C}),\qquad\Gamma=\mathrm{eq}(y_{6..},\cdot)^T\sum_s\mathsf{s}_sM_s,
```

and each of these will cost one hint. With $`\varepsilon_i=\mathrm{eq}(y_{3..5},i)`$, the coefficients are $`(\mathsf{s}_0,\ldots,\mathsf{s}_3)=(\alpha^3,\alpha^4,\eta\eta',\alpha^5)`$, $`\mathsf{s}_8=\eta^2\eta'\varepsilon_0\varpi_0`$, $`\mathsf{s}_{16+i}=\alpha^6\varepsilon_i\varpi_i`$ and $`\mathsf{s}_{24+i}=\alpha^7\varepsilon_i`$. Here and below, weights are zero outside their stated ranges.

It remains to turn bits into words. The prover sends a weighted sum for each of the 64 bit positions. Weighting sum $i$ by $\mathsf{x}^i$ gives one claim about words, in which errors could cancel. But squaring changes the weights and leaves bits alone, so repeated squaring gives 64 such claims, and these fix all 64 sums. Ring switching is due to [Diamond and Posen](https://eprint.iacr.org/2024/504). This form of it, by squarings, is from Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which they also describe.

- **L1.** Run eight sum rounds on $j$, drawing $\ell$ [2]. Put $`\mathsf{t}(u,j)=\mathsf{b}(u)\,\mathrm{eq}(\ell,j)`$.
- **L2** (Pool). Send $h_1$. Draw $\lambda_2$ [1], and add $\lambda_2h_1$ to $c$. This mixes in masks from the zone: put $`\mathsf{t}(u,j)=\lambda_2\mathrm{eq}(y_{8..10},u-16)\,\mathrm{eq}(\ell,j)`$ for $`16\le u<24`$, and let $\Gamma''$ be $\lambda_2$ at the word $(24,168)$.
- **L3.** Send $`s'_i`$ for $`i<64`$, honestly the sum $`\sum\mathsf{t}(u,j)W[u,j]_i`$ of the words' bits $i$. Draw $\varsigma,\varsigma'$ [$`2^{31}`$], and let $\varsigma_n$ be $\varsigma$ for $`n<32`$ and $\varsigma'$ otherwise. Add $`v_1+\sum_{n<64}\varsigma_n^{2^n}\sum_i\mathsf{x}^i{s'_i}^{\,2^n}`$ to $c$, where the hint $v_1$ cancels the term in $N$. The claim is now $c=\langle\mathsf{W},W\rangle+\langle\mathsf{G},G\rangle$, with $\mathsf{W}=\sum_n(\varsigma_n\mathsf{t})^{2^n}+(\Gamma+\Gamma')\prod\ell_e+\Gamma''$ and powers taken entry by entry.
- **L4.** Run $\kappa_0$ sum rounds on the row index, drawing $\vartheta_0$ [2]. From now on $f$ and $\mathsf{W}$ are the row folds of the table and of its weights, by $\mathrm{eq}(\vartheta_0,\cdot)$. Pool then folds in $G$ too: send $h_0,h_2$ without pads, draw $\lambda_3$ [2], and set $c=h_0+\lambda_3c+\lambda_3^2h_2$, $f:=f+\lambda_3G$ and $\mathsf{W}:=\lambda_3\mathsf{W}+\mathsf{G}$.

The front ends in the claim $c=\langle\mathsf{W},f\rangle$.

### The two matrix claims

Section 4 goes on to bind the position bits by further sum rounds. Let $\mathsf{o}$ be its first $m_0$ challenges on those bits. At the very end $V^{\circ}$ evaluates $\tilde{\mathsf{W}}$ at $\mathsf{o}$, taking the hint $v_2$ for $\tilde{\Gamma}(\vartheta_0,\mathsf{o})$. These are the claims that it leaves:

- *Claim 1* is $`v_1=\sum s'_i\,\mathrm{eq}(\ell,j)N(i,j)`$. Its weights on $\mathsf{M}$ are $\mathsf{r}\otimes s'\otimes\mathrm{eq}(\ell)\otimes(\alpha,\alpha^2,1)$, at id 0 and the three values of $s$ that hold the shape's triple.
- *Claim 2* is $v_2=\tilde{\Gamma}(\vartheta_0,\mathsf{o})$. Its weights are $`\mathrm{eq}(y_{6..})\otimes\mathrm{eq}(\vartheta_0,\mathsf{o})\otimes\mathsf{s}`$, at the object's id.

For any circuit, `seal` included, we call claim 2 true if it holds on the circuit's own matrices. For ids below 32, that is the same as truth on $\mathsf{M}$.

**Lemma 2 (front).** Let $v_1$ be true, and fix a table $(W,G)$ whose $W$ does not satisfy the circuit at $x$. Then each round of degree $d$ has a bad set of density at most $d/q$, and W0 has one of density at most $(2^{3(b-5)}+2^{13})/q$. If no challenge is bad, then a check fails or the front ends with $c\ne\langle\mathsf{W},f\rangle$.

*Proof.* $E$ starts with the defects of all the constraints. Pads are handled by (Z), and we name the moves of each round.

*Narrow.* The $r_e$ are chosen so that $`\mathrm{eq}(r_{0..5},n)`$ is a constant times $\mathsf{x}^n$, and summing 64 bit defects with these weights is (R). The same sum leaves lane 1 as it is, and turns lane 2 into its sum of eight products. N0 is then (M), once for each $`i<64`$, with the weights $\eta^l\mathrm{eq}(\rho^{[b+2]},\cdot)$. They are independent because different lanes use disjoint ranges of degrees. The merged defects are the values $`\mathsf{h}^{*}(\omega(i))`$ of $`\mathsf{h}^{*}=\sum_y\mathrm{eq}(r,y)\sum\eta^l(a_lb_l+c_l)`$.

N1 is (I), where $\mathcal{L}$ gives the values at these 64 points and $\mathsf{h}=\sigma_6\sum R_iZ^i$. N2 is (I), while $w_3$ and the public constraints ride. N3 is (I) with $\mathcal{L}=\mathsf{h}(0)$ and $`\mathsf{h}^{*}=\sum\eta^l((\tilde{a}_l+Yp_l)(\tilde{b}_l+Yp'_l)+\tilde{c}_l)`$, where $`p_l,p'_l`$ are the pads of N4. N4 is (O) for the six factors, which leaves a claim on $`\sum\eta^l\tilde{c}_l`$. With the two riders that makes nine claims, and (M) gives each its own power of $\alpha$, from 0 to 8.

*Wide.* For lanes 1 and 2, W0 and W1 are like N0 and N2. Suppose that a bit constraint fails. Pack the bit defects along $`g_{0..5}`$ into words $E_n(\mathsf{z},\mathsf{n},\delta)$, $`n<6`$, and add the checksums $E_6=\sum E_n$ and $E_7=\sum\mathsf{x}^{5-n}E_n$. Wherever some $E_n\ne 0$, at least three of the eight words are nonzero. The only doubtful case is that exactly two of the six are nonzero and $E_6=0$, and then those two are equal, so $E_7\ne 0$.

The three corresponding values $`\tilde{E}_n(\varkappa_n^{[b-5]},\mathsf{n},\delta)`$ are independent, and each is zero with probability below $2^{b-5}/2^{64}$. Unless all three vanish, the sum $\Phi$ of the bit defects with weights $`\Omega\,\mathrm{eq}(\theta_{3,4},\mathsf{n})`$ is the extension of a nonzero table on $(n,\mathsf{n},\delta)$, evaluated at $\theta^{[13]}$. This gives the density for W0.

At $Z=\omega(\delta)$, a bit defect is $`\mathrm{Tr}(\psi_{\mathsf{n}}\chi)=\sum_j(\psi_{\mathsf{n}}\chi)^{2^{7-j}}`$. So $\Phi^{128}=\sum\Phi_j^{2^{7-j}}$, where $\Phi_j$ is the coefficient of $\gamma^j$ in $`\sum\Omega_{\gamma}\chi`$ (Lemma 3 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md)). Thus W2 is (O) for the $\Phi_j$, and then (M). W3 is (I) for the sum over the first 256 points. That sum is the coefficient of $`X_{255}`$, because $X_p$ vanishes on those points for $p\ge 256$, and $\sigma_8$ has derivative 1. W4 is (I), and W5 is (O) and (M).

*Both.* Expanding the definitions gives the displayed claim. L1, L2 and L4 are (I). In L2, $\mathcal{L}=\mathsf{h}(0)$, and in Pool's last round $\mathcal{L}$ is the middle coefficient of $\langle Y\mathsf{W}+\mathsf{G},f+YG\rangle$.

L3 is (O) for the $`s'_i`$, with defects $\Delta_i$. Squaring fixes bits, so the claim $`(\sum\mathsf{x}^i{s'_i}^{\,2^n},\langle\mathsf{t}^{2^n},W\rangle)`$ has defect $\sum\mathsf{x}^i\Delta_i^{2^n}$. These 64 defects vanish together only if $\Delta=0$ (Lemma 2 there). The merge that follows has degree $2^{31}$ in the pair $`(\varsigma,\varsigma^{\prime\,2^{32}})`$, which is uniform. ∎

## 4. The openings

The verifier now holds a linear claim on the folded row $f$. It can also spot-check $f$, because encoding is linear: folding an honest column of the oracle gives $\hat{f}$ at that point. But $f$ is too long to send. So, as in Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), the prover cuts $f$ into shorter rows and commits to them. Each spot check of the old oracle is one more linear claim on $f$, which the verifier merges with the claim that it holds. Sumcheck then folds the new rows, and leaves the same problem on a row 16 or 32 times shorter.

The last level uses our [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). The verifier picks random polynomials $z_i$ of low degree, and the prover sends in the clear the combination $g$ of the rows with these multipliers. For almost all $z_i$, it takes very little agreement between $g$ and the oracle to determine the rows: in Pool, 862 points out of 131,072. Each query is then worth 7.25 bits, and sixteen queries with 16 bits of grinding make 132. [The usual analyses](../../06-short-proofs.md) need agreement beyond the *Johnson bound* of $\sqrt{kn_J}$ points, above which only a few codewords can match an oracle. That is about 8,000 points in Pool, where a query would be worth about 4 bits.

### The protocol

In *test* $l$, the verifier draws $`\mathsf{g}_l`$ grinding bits, which must be zero, then $t_l$ points, then $\gamma\in F$. For $`j<t_l`$, the point $\omega_j$ has a uniform number among the $2^{d_l}$ that start at $j2^{d_l}$. Let $V_j$ be the column $U_l(\omega_j)$ folded by $\mathrm{eq}(\vartheta_l,\cdot)$, and at level 0 of Pool add $\lambda_3$ times the column's $G$ part. From here on, a sum round rejects the challenge 0.

The step $`\mathbf{O}_l`$ takes level $`l<J`$ to the next. With $`\kappa=\kappa_{l+1}`$:

1. The prover sends the oracle $`U_{l+1}`$, which encodes the rows $`f_i=(f[i+2^{\kappa}p])_p`$, $`i<2^{\kappa}`$.
2. If $`l+1<J`$, draw $\zeta$ and send $\hat{f}(\zeta)$. As in STIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390), this value singles out one of the tables near the new oracle. The idea goes back to DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336).
3. If $l+1=J$, read the oracle as $w=3\cdot 2^{\kappa}$ rows over $K$, with word $e$ of $f_i$ as row $3i+e$. Draw *seeds* $\xi_p,\alpha_p\in K$ for $p\le r$, which define $z_i=\sum_p\xi_p\alpha_p^iX_p$ for $`i<w`$. Send $g\in K^{k+r}$, honestly the sum of $z_i$ times the polynomial of row $i$.
4. Run test $l$. Add to $c$ the value sent at $\zeta$, if any, and then the $V_j$, with factors $\gamma,\gamma^2,\ldots$. Add the vectors $`(X_p(\zeta))_p`$ and $`(X_p(\omega_j))_p`$ to $\mathsf{W}$ with the same factors.
5. Run $\kappa$ sum rounds, drawing $`\vartheta_{l+1}`$.

Three more steps finish the proof. P1 folds the last row until it is short enough to send, and a second polynomial $g_2$ ties it to the oracle. P2 spot-checks $g$ and $g_2$. By then the claim involves only values that the verifier has seen and the weights $\mathsf{W}$, and P3 reduces it so that $\tilde{\mathsf{W}}$ is needed at a single point. That is why one hint $v_2$ is enough.

**P1.** Run $\log_2\mu$ sum rounds, drawing $\theta'$, and reject the challenge 1 as well. Send the resulting row fold $h\in F^{k/\mu}$. Draw $\zeta$, and reject if its third word is 0, so that $1,\zeta,\zeta^2$ are a basis of $F$ over $K$. For a point $\omega$ whose folded column is $V$, put $`Y=\sigma_{\log_2\mu}(\omega)`$ and define $e_0,e_1,e_2\in K$ by

```math
V\prod_e\Big(\frac{1}{1+\theta'_e}+\sigma_e(\omega)\Big)=e_0+e_1\zeta+e_2\zeta^2.
```

Send $g_2\in K^{k^{+}}$, where $k^{+}=k+3\mu-1$. Honestly $`\hat{g}_2(\omega)=e_0+e_1Y+e_2Y^2`$ at every point. Check that

```math
\prod_e(1+\theta'_e)\sum_{p''}g_2[p''\mu+\mu-1]X_{p''}(\zeta)=\hat{h}(\zeta).
```

**P2.** Run test $J$. At each $\omega_j$, compute $e_0,e_1,e_2$ and $Y_j$ as above, and add $\gamma^{j+1}\mathsf{y}(e_0+e_1Y_j+e_2Y_j^2)$ to $c$. The claim is now

```math
c=\langle\mathsf{W},h\rangle+\sum_j\gamma^{j+1}\Big(\hat{g}+\mathsf{y}\hat{g}_2+\sum_iz_iU_{J,i}\Big)(\omega_j).
```

**P3.** Let $m'$ be 11 in Big and 10 otherwise, and split an index $`p<2^{m'}`$ as $p=p'+\mu p''$ with $`p'<\mu`$. Extend $h,\mathsf{W},g,g_2,\xi$ and $U_J$ by zeros, but not the powers $\alpha_p^i$. Run sum rounds on $`i<2^{\lceil\log_2 w\rceil}`$, drawing $\vartheta'$, and then on $p''$, drawing $\vartheta''$. Put $`\Pi=\prod\vartheta'_e`$ and $C_p=\xi_p\sum_i\mathrm{eq}(\vartheta',i)\alpha_p^i$, and

```math
T_j=\sum_{p''}\mathrm{eq}(\vartheta'',p'')X_{p''}(Y_j),\qquad T'_j=\sum_p\mathrm{eq}(\vartheta'',p'')X_{p'}(\omega_j)\big(\Pi(g+\mathsf{y}g_2)_p+C_p\tilde{U}_J(\omega_j)(\vartheta')\big).
```

Accept if and only if $`c=\Pi\,\tilde{h}(\vartheta'')\tilde{\mathsf{W}}(\vartheta'')+\sum_j\gamma^{j+1}T_jT'_j`$.

### Two facts about Reed–Solomon codes

Say that a row or a table *fits* an oracle on a set of points if its encoding agrees with the oracle there. A cheater's oracle need not be an encoding at all, and several tables may each fit part of it. The first fact says that few tables fit on many points, and that folding rarely creates a new fit. The latter is *correlated agreement*, in the line of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) Our count of the bad challenges follows Lemma 5.3 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), in a slightly looser form, and [Jo](https://eprint.iacr.org/2026/891) shows that a count for one row carries over to any number of rows.

**Upper levels** (Lemmas 2 and 5 of [our analysis of folded openings](../short-proofs/folded-tower-openings.md)). At a level $`l<J`$, write $n,k$ for $n_l,k_l$. Choose a threshold $\mathsf{a}$ with $\mathsf{a}^2>n(k-1)$, and positive integers $\mathsf{m},\delta_1,\delta_2$ with $\mathsf{ma}>(k-1)\delta_1$, $\delta_2\ge\max(\delta_1,\mathsf{m}-1)$ and

```math
\sum_{i\le\delta_1}(\mathsf{ma}-(k-1)i)(\delta_2+1-i)>n\sum_{i<\mathsf{m}}(\mathsf{m}-i)(\delta_2+1-i).
```

Then at most $\mathcal{J}=\lfloor n(\mathsf{a}-k+1)/(\mathsf{a}^2-n(k-1))\rfloor$ tables fit $U_l$ on $\mathsf{a}$ points, and we call them the list $\Lambda_l$. Since $\mathsf{a}\ge k$, they are all *in format*: their rows lie over $K$, are zero or are equal wherever the oracle's must be. Each round of the row fold has a bad set of at most

```math
N_l=2\delta_1\delta_2+\delta_1(1+4(k-1)\delta_2)\frac{n-k+1}{\mathsf{a}-k+1}+\delta_1(1+n-\mathsf{a})
```

challenges. Outside these, a row that fits the folded oracle on a set of $\mathsf{a}$ or more points is the fold of a table in format that fits $U_l$ on that same set.

This covers level 0 of Pool as well. The matrix $T$ precedes all challenges, so $U_0$ is a fixed function. The lemmas need only that a fold has the form $f'+yf''$, so we read $G$ as $2^{\kappa_0}$ equal rows, the coefficient of a last row variable with challenge $\lambda_3$.

**The last level** (Theorems 1(b) and 3 of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md)). Write $n$ for $n_J$, and choose a threshold $A\ge k+3r$. The bad seeds have density at most

```math
\epsilon_1=\Big(\frac{w}{2^{64}}\Big)^{r+1}\binom{n}{k+2r+1}\Big/\binom{A-r-1}{k+r}.
```

For other seeds, suppose that $`\hat{g}=\sum z_iU_{J,i}`$ on a set $S$ of $A$ or more points. Then the oracle's rows are fractions with one small denominator: $`DU_{J,i}=P_i`$ on $S$, for polynomials over $K$ with $D\ne 0$, $\deg D\le r$ and $`\deg P_i<k+r`$. The fractions $P_i/D$ are unique. Let $f$ be the table of their polynomial parts, reduced to degree below $k$ as $`(P_i\operatorname{div}D)\bmod\sigma_{\log_2\mu}^{k/\mu}`$. It can also be read as one row of level $J-1$. If $h$ is not the fold of $f$, then for all but $k/\mu+r-1$ values of $\zeta$, a $g_2$ that passes the check of P1 has $`\hat{g}_2=e_0+e_1Y+e_2Y^2`$ at fewer than $k^{+}+r$ points of $S$.

### Soundness of one proof

**Theorem 1 (one oracle proof).** Fix a circuit of one of the four shapes, and a statement $x$. Each prefix has a bad set of density at most $2^{-132}$. An extractor maps each transcript that $V^{\circ}$ accepts, with true claims 1 and 2 and no bad challenge, to a table in $\Lambda_0$ that satisfies the circuit at $x$. The extractor solves linear systems and interpolates.

*Proof.* No challenge depends on a hint, so we may define $c$ with the true $v_1$. Call a row $f$ of level $l$ *valid* if the checks so far hold, $c=\langle\mathsf{W},f\rangle$ after that level's row fold, and $f$ fits the folded $U_l$ on $`\mathsf{a}_l`$ points. We show that acceptance gives a valid row of level $J-1$, that a valid row gives one at the level before, and that at level 0 it gives a witness.

*Level 0.* Take the bad sets of Lemma 2 for each member of $\Lambda_0$, and those of the row fold. Then a valid row is the fold of a member whose last claim is true, and that member satisfies the circuit.

*A middle level,* which only Big has. For all but $`\binom{\mathcal{J}_1}{2}(k_0-1)`$ values of $\zeta$, at most one member of $\Lambda_1$ has the value sent. If this member, read as one row, fits the folded $U_0$ on fewer than $`\mathsf{a}_0`$ points, call test 0 bad when all its queries land among them. By the inequality of means, one query per subtree is as good as uniform queries, so the density is at most $`((\mathsf{a}_0-1)/n_0)^{t_0}`$.

If the checks hold, each invalid member now fails an equation: the old claim, the value at $\zeta$, or a query. Moves (M) and (I) keep its claim false, at a cost per member of $t_0+1$ bad values of $\gamma$, and 2 in each sum round. Add the bad sets of level 1's row fold. Then a valid row of level 1 is the fold of a valid row of level 0.

*The last level.* Let $S$ be the set where $`\hat{g}=\sum z_iU_{J,i}`$. If $|S|\ge A$, the table $f$ is fixed before test $J-1$, and we treat it as the one member in the argument above. If it is invalid and the checks hold, then after P1's sum rounds the claim is false for the fold of $f$. So either $c\ne\langle\mathsf{W},h\rangle$, or $h$ is not that fold. In the second case, and also if $`|S|<A`$, fewer than $\max(A,k^{+}+r)$ points agree with both $g$ and $g_2$. Call test $J$ bad when all its queries land among them.

The two errors at a point lie in $K$, so one cannot cancel $\mathsf{y}$ times the other. In each of these cases, then, the defect of P2 is a nonzero polynomial in $\gamma$ of degree at most $t_J$. P3 is (I) on products of two public tables, and with the true $v_2$ its check compares $c$ with the true final value. So acceptance means that $f$ exists and is valid, and we go back level by level.

A test with nonzero grinding bits is rejected, so its density gains a factor $`2^{-\mathsf{g}_l}`$. Appendix A evaluates every round. ∎

These densities are round-by-round knowledge errors for $V^{\circ}$ with true claims, in the sense of Definition 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). A prefix is doomed if no challenge is bad and, from test $J-1$ on, $f$ is missing or invalid. The extractor reads nothing after $g$.

### The numbers

[A script](../../code/recursion/self-verifying-proof-format/levels.py) computes the bits of each round. At an upper level, $`\mathsf{a}_l`$ is the largest threshold that leaves the test 132 bits, and the integers $\mathsf{m},\delta_1,\delta_2$ are found by search. A round of a row fold counts the bad values of its sum round too. The last column replaces $N_l$ by the closed-form bound in Theorem 5.12 of Dao, Kominers and Thaler, and shows that these levels keep 132 bits without the search.

| Shape, level | $`n_l,k_l,\mathsf{a}_l`$ | $\mathcal{J}$ | $\mathsf{m},\delta_1,\delta_2$ | Bits of a row fold's round | In closed form |
|---|---|--:|---|--:|--:|
| Pool, 0 | 393216, 15872, 79159 | 979 | 248, 1234, 390538 | 144.6 | 143.5 |
| Seal, 0 | 589824, 7936, 69590 | 223 | 32, 279, 12052 | 152.1 | 150.4 |
| Big, 0 | 485376, 245760, 345732 | 197 | 243, 341, 38064 | 147.2 | 143.9 |
| Big, 1 | 93184, 15360, 37932 | 275 | 166, 409, 46755 | 150.1 | 148.8 |
| Mid, 0 | 258048, 20480, 72812 | 793 | 313, 1112, 288641 | 145.2 | 144.1 |

The last levels are sized for the polynomial-multiplier test, and most of their bits rest on it.

| Shape | $n_J$ | $A$ | Bits of the seeds | Bits of test $J$ | Test $J$ by unique decoding |
|---|--:|--:|--:|--:|--:|
| Pool | 131072 | 862 | 143.7 | 132.00 | 31 |
| Seal | 229376 | 895 | 167.5 | 132.04 | 33 |
| Big | 16384 | 1252 | 181.3 | 132.75 | 43 |
| Mid | 43008 | 935 | 168.9 | 132.02 | 36 |

Published proximity bounds give a much weaker guarantee for the same protocol, since it combines its rows in a single response under 64-bit seeds. Lemma 6 of [the analysis of folded openings](../short-proofs/folded-tower-openings.md) lets such a bound stand in for our test. *Unique decoding* asks for agreement on more than half the points, so a query is worth about one bit. There the bound of Ben-Sasson et al. gives the last column, which is $`\mathsf{g}_J+t_J\log_2\big(2n_J/(n_J+k+r)\big)`$ rounded down. Adding a count for agreement down to the Johnson bound, either Lemma 5.3 of Dao, Kominers and Thaler or part 1 of [our short proof](../short-proofs/johnson-correlated-agreement.md), [gives](../../code/short-proofs/folded-tower-openings/seed_pairs.out) 38 to 43 bits from one pair of seeds, and 44 to 47 from several. With an extractor that list-decodes, Appendix F of [the graded tower](../short-proofs/graded-tower-seal.md) reaches 52 to 54.

### The extractor's time

The extractor never has to find a list $\Lambda_l$. Each row that it recovers shows which columns of that level's oracle are good, and it interpolates the table from those. Extraction by correcting erasures in place of errors is the approach of WARP, by [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753).

**Proposition 1 (time of the extractor).** Let $w_l$ count the words of a column $U_l(x)$. So $w_0=R$, or $R+3$ in Pool, and otherwise $w_l=3\cdot 2^{\kappa_l}$, with $w_J=w$. The extractor of Theorem 1 can be taken to be deterministic, and to read only the oracles, the challenges, $a$ and $g$. On every input it takes at most

```math
n_J\big(3(k+r)+w(r+3)\big)+2w(k+2r+1)^3+\sum_{l<J}\big(n_l(5k_l+12w_l)+2w_lk_l^2\big)
```

products and quotients in $K$, and a constant times as many additions. This is below $2^{36.9}$, $2^{36}$, $2^{43.7}$ and $2^{37.8}$ for Pool, Seal, Big and Mid.

*Proof.* Take an accepted transcript with true claims and no bad challenge. On other inputs, stop when a step fails. The $X_p$ and $\sigma_j$ have coefficients in $`\mathbb{F}_2`$, so changes of basis and reduction modulo $`\sigma_{\log_2\mu}^{k/\mu}`$ take only additions. The first $N$ values $X_p$ at a point take fewer than $2N$ products.

(1) Evaluate $\hat{g}$ and $`\sum z_iU_{J,i}`$ at all points to find $S$. This is the first term, the coefficients of the $z_i$ included. By the proof of Theorem 1, $|S|\ge A\ge k+3r$.

(2) For each $`i<w`$, solve $`D'U_{J,i}=P'`$ on the first $k+2r$ points of $S$, with $\deg D'\le r$ and $`\deg P'<k+r`$. There are $k+2r+1$ unknowns, so elimination gives a nonzero solution. It has $D'\ne 0$, or else $P'$ would have more zeros than its degree. Now $DP'+D'P_i$ has degree below $k+2r$ and vanishes at these points, so $P'/D'=P_i/D$. The quotients $P'\operatorname{div}D'$, reduced modulo $`\sigma_{\log_2\mu}^{k/\mu}`$, give the valid row $f$ of level $J-1$. Building the matrices, elimination and division are within the second term.

(3) Given a valid row $f$ of level $l$, evaluate the three words of $\hat{f}$ at all $n_l$ points, for $5k_l$ products per point. Unmask and fold each column, for $8+3$ products per word, and fewer than $n_lw_l$ in all for the weights. The two agree on at least $`\mathsf{a}_l\ge k_l`$ points, so $f$ is the fold of a table in format that fits $U_l$ on all of them. The points lie in $K$, so Newton interpolation of each of the $w_l$ words, on the first $k_l$ of these points, finds that table. It lies in $\Lambda_l$ and its fold meets the claim. By the proof of Theorem 1, it is a valid row of level $l-1$ or, at $l=0$, satisfies the circuit. ∎

## 5. The fold

A recursive step with $n\ge 1$ slots holds $3n$ matrix claims $`(\mathsf{w}_i,v_i)`$, numbered from 0. Each child in turn gives its accumulator, and then its claims 1 and 2. An accumulator $(\mathsf{p},v)$ counts as the matrix claim with weights $\mathrm{eq}(\mathsf{p},\cdot)$, on its own index ranges.

The fold is a sumcheck over the $m$ index bits of $`\mathsf{M}_{\iota}`$, for the step's own $\iota$, so $m$ is 54 or 42. Its last point is published, and in Pool must not reveal the children. So a Pool prover first fixes secret pads $\pi_1,\ldots,\pi_m\in F$, which shift the challenges. In the other shapes the pads are 0.

- **F0.** Draw $\mu'$ [$`3n-1`$]. Put $`c=\sum\mu^{\prime\,i}v_i`$ and $`\mathsf{w}=\sum\mu^{\prime\,i}\mathsf{w}_i`$. The claim is now $`c=\langle\mathsf{w},\mathsf{M}_{\iota}\rangle`$.
- **F1.** Run $m$ sum rounds [2], in the order of the bits of $`\mathsf{M}_{\iota}`$. Round $e$ is run at $`\mathsf{p}_e`$, its challenge plus $\pi_e$. Here 0 is allowed.
- **F2.** Send $v$, and check that $`\tilde{\mathsf{w}}(\mathsf{p})\,v=c`$. The new accumulator is $(\mathsf{p},v)$.

A circuit can afford F2 because each $`\mathsf{w}_i`$ is a tensor product of short tables, with $s$ and id taken together. So $`\tilde{\mathsf{w}}_i(\mathsf{p})`$ is a product of their extensions, times $`1+\mathsf{p}_e`$ for each index bit $e$ beyond the claim's ranges. A circuit without slots has nothing to fold. Its accumulator is the point 0 and the value $\mathsf{M}[0]$, though soundness does not depend on that.

**Theorem 2 (fold).** Fix the claims and the pads, with $n\le 64$. Each prefix has a bad set, of density at most $(3n-1)/q\le 191/q$ at F0 and $2/q$ afterward. If no challenge is bad, F2 passes and the decider accepts $(\mathsf{p},v)$, then all $3n$ claims are true. That is, the decider accepts each child's accumulator, and the child's hints $v_1,v_2$ are the right values for its id.

*Proof.* We first check that all the claims are about the one table $`\mathsf{M}_{\iota}`$. The ids in each slot are below $2^{\iota}$ and have $\iota'\le\iota$ id bits, and $`\mathsf{M}_{\iota}`$ is wide enough for every shape of these ids. So each $`\mathsf{w}_i`$ lives on a *subcube* of its indices. Weights extended by zero pair with $`\mathsf{M}_{\iota}`$ just as the short weights pair with its restriction. For an accumulator that restriction is $`\mathsf{M}_{\iota'}`$, and for claims 1 and 2 it is the child's matrices, on the ranges of its shape.

Now follow the defects on this fixed table, as in section 3. F0 is the move (M). Each round of F1 is (I), since adding a fixed pad only permutes $F$. So if some claim is false and no challenge is bad, the rounds end with $`c\ne\tilde{\mathsf{w}}(\mathsf{p})\tilde{\mathsf{M}}_{\iota}(\mathsf{p})`$. Then the true value $`\tilde{\mathsf{M}}_{\iota}(\mathsf{p})`$ fails F2, even if $\tilde{\mathsf{w}}(\mathsf{p})=0$, and any other value fails the decider. ∎

It matters that the claims and pads come first. A prover who chose a hint after seeing $\mu'$ could cancel the other defects with it, and one who chose a pad after its challenge could pick the point.

The fold is also what holds a prover to the right circuits. Suppose that someone deletes a constraint, proves a statement that no table satisfies in the true circuit, and passes $V^{\circ}$ under the true registry key. By Theorem 1, unless a challenge was bad, one of that proof's claims is false. By Theorem 2, with the same proviso, so is every accumulator above it. The validator's decider finds this out, because it reads its own copy of $\mathsf{M}$, with both triples and all fifteen circuits that can be children. The registry key only ensures that the circuits are fixed before the challenges.

Theorem 2 is about a single table. Section 3 of [our circuits for ML-DSA](../signing/stock-signer-row-lemmas.md) has a fold for two.

### As an accumulation scheme

The fold is an accumulation scheme in the sense of [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) (Definitions 4.1 and 6.1 and Theorem 6.2, with matrix claims as the inner predicate). The predicate is that $V^{\circ}$ accepts a statement and a proof with true claims. The index is $\mathsf{M}$, and the accumulation proof consists of the hints, pads and messages. The scheme is atomic rather than split in the sense of [Bünz et al.](https://eprint.iacr.org/2020/1618), since an accumulator has no witness part. Its decider calls no hash.

We write $`V_{\mathrm{acc}}`$ for the accumulation verifier. For each child it tests the id and the rank, computes the header and runs $V^{\circ}$. It then runs F0 to F2. In this syntax a child's accumulator is a separate input, and only the header ties it to the child's proof. Theorem 3(b) shows that $`V_{\mathrm{acc}}`$ is sound with an ideal hash, although the design runs it only inside circuits.

The games of Bünz, Chiesa, Mishra and Spooner (their section 4.1) ask for more in two ways. Their attacker may choose the index after querying the oracle, while ours is fixed before the first query (section 6). And their completeness covers any numbers of true proofs and accumulators, while $`V_{\mathrm{acc}}`$ takes one child for each slot, with an id that the slot allows and the accumulator that its header holds.

Several other systems accumulate claims about a circuit's matrices. The closest is that of [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538), who also do it by sumcheck and leave the result to a decider. Darlin, by [Haböck, Garoffolo and Di Benedetto](https://eprint.iacr.org/2021/930), keeps one claim across several circuits, and [Kadianakis, Zapico, Hafezi and Bünz](https://eprint.iacr.org/2025/144) accumulate evaluations of sparse matrices for steps whose circuits differ.

Accumulation from hashes alone has another route, which postpones checks on the committed witness rather than on the circuit. [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) spot-check encoded vectors under Merkle roots, for a bounded number of steps. [Arc](https://eprint.iacr.org/2024/1731), by the same authors, and [WARP](https://eprint.iacr.org/2025/753) remove the bound. Arc's accumulator holds whole codewords, which pass from prover to prover. Ours has at most 55 elements of $F$, and the price is that every step makes a whole proof and verifies its children's.

## 6. The hash format and one step

So far the verifier has had oracles and uniform challenges. We now replace these by Merkle trees and hashes of the transcript, as in the BCS transformation of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). Our format differs from theirs in many small ways, such as long hash inputs, wide Merkle roots, grinding, and openings in the middle of the run that are not hashed into the transcript. So we prove it sound directly, one compression at a time.

### The format

A *call* is one BLAKE3 compression. It maps a chaining value cv, a message block, a counter, a length and flags to 64 bytes, whose first half is its *digest*.

We write $`H_{\mathsf{k}}`$ for BLAKE3's keyed hash of a string of words. It cuts the string into message blocks of 8 words, and groups these into *chunks* of 16. A chunk is a chain of calls, with the chunk's number as their counter. The first has cv $=\mathsf{k}$ and the flag START, each later one has the previous digest as its cv, and the last has the flag END. A binary tree of *parent calls*, with cv $=\mathsf{k}$, joins the chunks. The last call of all has the flag ROOT, and *output block* $i$ is that call repeated with counter $i$.

**Hash keys.** The keys $`\mathsf{k}_m`$, for Merkle trees, and $`\mathsf{k}_t`$, for the transcript, are 64 bytes of BLAKE3's derive_key on one word and the registry key. For a proof, that word is $2^{54}+2^{40}+2^{32}\mathrm{tag}+2^{12}\mathrm{rank}$, where Pool, Big, Seal and Mid have the tags 1, 2, 3 and 4. For a fold, it is $6\cdot 2^{54}+2^{40}+2^{32}\mathrm{id}+2^{12}\mathrm{rank}$. Appendix B defines the constant keys agg, fp and fc, and the offsets $\mathrm{cl}(i)$.

**The transcript.** A *state* starts as the registry key. *Hash step* $n$ replaces it by $`H_{\mathsf{k}_t+\mathrm{cl}(n)}`$ of the state and at most 124 words, which fit in one chunk. A longer message is split over several hash steps. The first hash step takes $x$, and the second takes the first Merkle root, with $a$ in Pool. Each later root is a hash step of its own.

**Challenges.** A challenge is words 0 to 2 of the state, and rounds that need more read on in the output. The challenge $\varsigma'$ of L3, and $\rho$ in W0, are the start of output block 1. The words $\varkappa_0,\ldots,\varkappa_7$ are the first halves of output blocks 2 and 3. The seeds $\xi_0,\alpha_0,\xi_1,\ldots$ are read from the state and then from the whole output blocks 1, 2 and so on.

A test reads its challenges in the same way as the seeds, and the message before it ends in a nonce word. The grinding bits come first, low bit first, and then the index bits of the points. The challenge $\gamma$ starts at the next whole word. In the proof, the nonce is followed by each point's column and its siblings in the tree, from the bottom up. These openings are not hashed into the state.

**Merkle trees.** At level $l$, a leaf is $`H_{\mathsf{k}_m+\mathrm{cl}(0)}(\text{column},\ 2^{40}l+\text{index})`$. A node of height $`i<d_l`$ is $`H_{\mathsf{k}_m+\mathrm{cl}(i)}(\text{left},\text{right})`$. The root is $`H_{\mathsf{k}_m+\mathrm{cl}(31)}`$ of all $t_l$ pairs of nodes of height $d_l-1$.

**The fold** has a transcript of its own, with one hash step for each sum round. Its first message holds, for each child, the last state of the child's transcript, the word $`\mathrm{id}+256\,\mathrm{rank}`$ and the hint $v_1$. Then come all the hints $v_2$. In Pool the message ends in a commitment to the pads, consisting of $t'\in K^{11}$ and $k',d\in K^4$. With a salt $s''\in K^8$,

```math
d=H_{\mathrm{fc}}(y',s''),\qquad y'_i+k'_i+\sum_{i'}t'_{i+i'}s''_{i'}=H_{\mathrm{fp}}(\pi)_i.
```

### The model

BLAKE3's compression is built on a block cipher, which permutes $2^{512}$ states under each message block. Our verifier uses few of them. The *slice* is the set of keyed calls with a counter below 32 and a length of 1 to 8 whole words, and it holds a share $\nu\le 2^{-244}$ of the states. The verifier's calls stay inside it: [the highest counters](../../code/recursion/self-verifying-proof-format/hash_format.out) are 28, for the seeds of Seal, and 14, for the chunks of Big's first root. Every challenge has a range whose size is a power of two, so uniform output makes it exactly uniform.

Following section 9 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md), we let a uniform function $\mathcal{O}$ answer on the slice, so that all 64 bytes are uniform. An inverse query gets the least preimage in the slice, if there is one. All parties together make $Q$ queries, and we write $p=2^{-256}$. That BLAKE3 behaves like this under public keys is [an assumption of ours](../systems/hash-modes.md).

Circuits, key derivation and all other hashing are fixed code, and cost no queries. Headers and circuits make calls in the slice too, and we cannot set these apart by their inputs, because a call in the middle of a chunk shows no key. So here, unlike in the tower's inner protocols, $\mathcal{O}$ replaces the cipher according to what a call is used for. We take the hash keys in use, for ranks 0 to 3, to be distinct. There are 2,432 of them, and [a script](../../code/recursion/self-verifying-proof-format/hash_keys.py) confirms it for the registry key of our circuits.

### Reading a transcript from the queries

Theorem 1 needs each challenge to be drawn after its prefix is fixed. A cheater would like the reverse. It might send an arbitrary string as its Merkle root, learn the challenges, and only then look for a tree with that root. But then some later query must hit a 256-bit value that is already on record. Our proof lists every field of a query that could be matched late in this way, and counts them.

A call does not say where in the format it belongs, so we work that out as the queries arrive. Each call is an *entry* of the record, except that a ROOT call with all its counters is one entry, drawn at its first query. An entry is *placed* by these rules, provided that its length and flags fit the format, and its counter too unless it is a ROOT call.

- A parent call or a START call exposes its hash key, and is placed immediately if that key is in use. Calls that begin a hash step $n>1$ are the exception. Such a call is placed after an older placed end of hash step $n-1$ whose digest equals the call's state, and whose key is $`\mathsf{k}_t+\mathrm{cl}(n-1)`$ with the call's own $`\mathsf{k}_t`$.
- Any other call is placed after an older placed *inner* entry, one that is neither a chunk's end nor a parent call, whose digest is its cv.

An entry that is not placed when it is drawn never will be. The placed entries fall into *classes*. All inner entries form one, and each hash key has three more: its ROOT entries, its other chunk ends, and its other parent calls.

A *window* is a field of a placed entry that should hold the digest of an entry in a given class. The windows are the Merkle root in a hash step, and both halves of a Merkle node, of each message block of a Merkle root, and of a parent call. For folds there are four more kinds: the header in hash step 1; each child's last state, for every rank of the slot's shape; $d$; and, if $d$ matches an older entry, the value $y'+k'+t's''$ that should be $`H_{\mathrm{fp}}(\pi)`$. A window belongs to the call that completes it. A block of a Merkle root does not show its level, so its halves are windows for the nodes of height $d_l-1$ of every level $l$.

To read the prefix that ends in a placed hash step, follow its chain back, and follow each window to the entry that matches it. A missing column reads as zero, and so does a leaf whose length, level or index does not fit its place. For a fold, a missing header, child or pad gives no prefix.

**Theorem 3 (one step).** Each of the following holds at every moment, except with probability

```math
Q(\epsilon+\nu+2p)+\mathsf{u}\,Q^2p/2.
```

(a) Let $\epsilon=2^{-132}$ and $\mathsf{u}=3$, or $\mathsf{u}=2$ if the Merkle trees of Big are left out. Take any proof that $V^{\circ}$ accepts on recorded queries, for any $x$ that names a rank up to 3 and the id of a circuit of that proof's shape. It reads as an accepted transcript with no bad challenge. So if its claims are true, it gives a satisfying table.

(b) Let $\epsilon=191/q$ and $\mathsf{u}=2$. Let $\mathcal{O}$ hash the headers and pads too, and ignore the Merkle trees. Then no run that $`V_{\mathrm{acc}}`$ accepts on recorded queries has a challenge that is bad for Theorem 2.

*Proof.* We follow Theorem 5 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md), counting the windows anew. Answering inverse queries from the record costs $Q\nu$.

When a new placed entry $x'$ is drawn, let each older entry *bar* some values for its digest. An unplaced entry bars its cv, or its state if it starts a hash step. A placed entry bars its digest if it is in the class of $x'$, and bars its windows for that class. No entry has more than two windows for one class. Only a parent call without ROOT can have windows for its own class, and only in an input of more than four chunks, as in the Merkle roots of Big. So an entry bars at most $\mathsf{u}$ values.

A *hit* is a digest that is barred, or that fills a window of $x'$ itself. Query number $j$ hits with probability at most $(\mathsf{u}(j-1)+2)p$, and these sum to at most $2Qp+\mathsf{u}Q^2p/2$. Until the first hit, four things hold.

(1) The digests in a class are distinct, so places and matches are unique.

(2) A new entry matches no older window. So a prefix is fixed before its entry is drawn, and never changes.

(3) The challenges are disjoint parts of that entry's output, so they are bad with probability at most $\epsilon$. They overlap the digest, but that does no harm in a union bound. The bad set is well defined, because the hash key and hash step 1 name the shape, the circuit and the slots.

(4) In a chain of the verifier's calls, each is younger than the one before it. Otherwise that one, when drawn, hit the cv or state of an unplaced entry, or else the digest that had placed its successor. So all the verifier's calls are placed, and by (1) the prefixes show the words and columns that it saw.

This proves (a). In (b), a child's chain gives its challenges, its $`s'_i`$, its id and, through its header, its accumulator. With the hints these fix all the claims, and $d$ fixes the pads, as Theorem 2 requires. ∎

In this model, the bound of (a) [reaches 1/2](../../code/recursion/self-verifying-proof-format/hash_format.out) just above $Q=2^{127}$. The extractor reads all the queries, those of honest provers included. Apart from these lookups, its work is that of Proposition 1.

Theorems 1 to 3 ask little of the registry: that each slot's claims lie inside $`\mathsf{M}_{\iota}`$, that a circuit have at most 64 slots, and that the hash keys be distinct. So they also serve other registries on these shapes, such as [the one for signing and proving in either order](../signing/signer-proof-payments.md).

Theorem 3 also needs the registry to be fixed before the first query. It holds with the same bound for a list of registries fixed in this way, among which the attacker chooses at any time, if the hash keys made from $`\mathsf{k}_m`$ and $`\mathsf{k}_t`$ are distinct across the list and differ from agg, fp and fc. Such a key names its registry, which fixes the windows and bad sets of the entries placed under it. Entries under agg, fp and fc, which all registries share, have windows only for classes of their own key. So no entry bars more values than before. The theorem does not cover circuits that are chosen after queries to $\mathcal{O}$.

The count of barred values goes back to the analysis of tree hashing by [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210), and [Gunsing](https://eprint.iacr.org/2022/283) analyzes BLAKE3's unkeyed mode on whole messages. [Chiesa and Orrù](https://eprint.iacr.org/2025/536), for Fiat–Shamir from a sponge, and [Coratger, Khovratovich, Mennink and Wagner](https://eprint.iacr.org/2026/089), for Merkle trees, also argue one call at a time. Appendices G and H of [our standard-parts design](../systems/standard-parts-design.md), a ledger on ML-DSA and ML-KEM, give this page's protocol in another format, and extract one proof under quantum queries too, with an oracle on whole messages.

### Why the theorem stops at a circuit

Every circuit holds the code of BLAKE3. Seven of them, `sgx`, `up`, `bd`, `mg`, `mv`, `rl` and `wc`, can even verify a child under the very hash keys of their own proof, and `wr`, `dn` and `imp` lie on a cycle of ids with them. Theorem 3 stays true, since its bad sets do not depend on $\mathcal{O}$. But it cannot be applied twice in a row, for three reasons.

(1) A child inside an extracted table is accepted by the code, and not by $\mathcal{O}$. So (a) says nothing about that child, and (b) says nothing about the table's fold, even at the root.

(2) A proof made with $\mathcal{O}$ does not verify inside a circuit. So in the ideal world even honest provers cannot recurse.

(3) To go from a table to its children, Lemma 3 below needs the headers to be hashed by the code. Part (b) needs them hashed by $\mathcal{O}$, and then no honest object exists.

This gap can be real. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in protocols whose circuits compute the challenge hash on wires that are never committed, and [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to instances that a program generates. Here C0 commits every word that a constraint reads before any challenge, up to a list of at most 979 tables, and the registry key hashes the circuits themselves. We have no proof that this is enough, and the first paper leaves the security of its own countermeasures open. Section 3 of [our account of what is hashed before each challenge](recursive-build-census.md) makes the comparison in detail.

Some of our circuits also verify history proofs, or the similar *service proofs* made by a *sync service*, a helper that lacks the note's key. Those [inner proofs](../short-proofs/recursive-inner-proofs.md) do have uncommitted layers.

## 7. Recursive steps and graphs of proofs

What remains of the argument for recursion needs no model of the hash. Suppose that the circuits are correct. If a step's table satisfies its circuit, its accumulator is true and its fold met no bad challenge, then its children are accepted objects, barring a collision. We make this precise, and then state what is assumed.

### What a circuit says

All sixteen circuits share a *frame*. The prover supplies a registry key $\mathrm{key}'$ and an output out. For each slot it supplies an object, that object's hints, and a *selector* $s_j$ for each id that the slot allows. The constraints are meant to say four things.

- **(B1) The header.** $`x=(1,H_{\mathrm{agg}}(\mathrm{id},\mathrm{rank},\mathrm{key}',\mathrm{out},\mathrm{acc}),\mathrm{id},\mathrm{rank},0)`$, where id and rank are the circuit's constants.
- **(B2) The children.** In each slot $`s_j\sum_{i<j}s_i=0`$ and $\sum s_j=1$. So every selector after the first nonzero one vanishes, and that one is 1. The child's id, and its id bits, are sums of constants weighted by the selectors. Its rank is at most the circuit's, and strictly less in `val` and `seal`. And $V^{\circ}$ accepts it under $\mathrm{key}'$, which is also the key in its header.
- **(B3) The fold.** If there are slots, F0 to F2 pass and end in acc. They run on the claims from (B2) and the pads under $d$, and are hashed under $\mathrm{key}'$.
- **(B4) The application.** The circuit's own [application relation](self-verifying-proof-relations.md) holds between the children's outputs and a digest $d'$. Either out $=d'$ or, in Pool, the witness holds an $s$ with $\mathsf{F}(s)=\tau$.

The second case of (B4) is the *trapdoor branch*, which the simulator takes in section 8 of [the analysis of hiding](../zero-knowledge/proof-cycle-node-hiding.md). Here $\mathsf{F}(s)$ is the 64-byte output of $H_s$ on 33 fixed bytes, and $\tau$ is SHAKE256 of a constant of the network (Appendix B).

**Hypothesis (F) (correct circuits).** A table that satisfies the circuit of an id holds, at places fixed by that id, words that meet (B1) to (B4) with the real hash.

In [our implementation](../../code/shared/recursive-proof), one program both runs $V^{\circ}$ outside circuits and lays out these constraints. It builds them from hash calls (Lemma 1), products, sums of eight products and linear equations, with three equations over $K$ packed into one by the weights $1,\mathsf{y},\mathsf{y}^2$. Ranks are compared by the adder, or on 16 bits in a wide circuit. The prover also supplies four kinds of advice, each of which the constraints determine:

- a quotient, whose divisor is forced to be nonzero, or which is the $y'$ in a constraint $y'y=1+y$, where $y=0$ is impossible;
- the bits of a value, by $s^2=s$ for each and by their weighted sum;
- the coordinates $e_0,e_1,e_2$ of P1, because $1,\zeta,\zeta^2$ are a basis;
- for a wide child, the $2^{63}$-th roots of $(\vartheta_0,\mathsf{o})$, which are squared back.

### Going down the graph

A *header collision* is a pair of different inputs to $`H_{\mathrm{agg}}`$ that give the same header.

**Lemma 3 (descent).** Assume (F). Let the decider accept an object's acc, and let $W$ satisfy the object's circuit at its statement $x$. Then the object has the rank of its id. Either the inputs of the object's header and those of the header in $W$ form a header collision, or $W$ holds the object's registry key, out and acc. In the second case, if no challenge of the fold in $W$ is bad for the claims and pads in $W$, then each child in $W$ passes $\mathrm{Check}^{\circ}$.

*Proof.* The first part is (B1). By (B3) the fold ends in acc, so Theorem 2 makes each child's claims and accumulator true. By (B2), $V^{\circ}$ accepts the child. ∎

The lemma starts from a table, wherever that came from. So it also serves [a different block proof](../short-proofs/commit-first-block-proof.md) for the circuit of `seal`.

We would like to repeat the lemma down a tree, but the tree can be enormous. If 128 steps of `mg` each take the previous proof as both children, they unfold to $2^{129}-1$ nodes. So we count each object once, and work with a graph.

A *good graph* is finite and acyclic, with one root above all its other nodes. Its nodes are distinct objects, and each comes with oracles $U_l$ such that:

- **(G1)** the columns opened in its proof are those of the $U_l$, and no challenge is bad for Theorem 1;
- **(G2)** if the extractor's table satisfies the circuit, then no challenge of the fold in that table is bad;
- **(G3)** in that case, the node's children are the objects in the table's slots.

Honest provers make good graphs. For honest oracles each list $\Lambda_l$ has one member, $D=1$ in section 4, and the bad sets can be taken empty.

**Theorem 4 (graph).** Assume (F), and let the root of a good graph pass $\mathrm{Check}^{\circ}$. Then there is a header collision among its objects and tables, or else all of the following hold. Each object passes $\mathrm{Check}^{\circ}$ and has the rank of its id. Its table satisfies its circuit. The header, id and rank in each slot are the public words of the child's table. And unless some table holds a preimage of $\tau$, each output meets its application relation on the children's outputs, as [the supplement](self-verifying-proof-relations.md) reads that relation, with its exceptions for hash collisions.

*Proof.* List the nodes with parents first. If a node passes $\mathrm{Check}^{\circ}$, then (G1) and Theorem 1 show that its table satisfies the circuit. By (G2), (G3) and Lemma 3, its children pass $\mathrm{Check}^{\circ}$. (B4) gives the rest. ∎

Section 3 of the supplement goes back up the graph, from these tables to witnesses of the spend and signature relations for every payment under the root. It does so barring hash collisions and preimages, and apart from each spend's history, which rests on the inner proofs. A step may drop, repeat or rearrange what its children proved. So a safe ledger also needs rules outside the proofs: validators rebuild the output from the payments, and check their order, their expiry and the set of spent notes.

### Loops and the trapdoor

Theorem 4 takes the graph to be finite and acyclic, and the ranks do not ensure that. They never rise from parent to child, so a path has at most four stretches of constant rank. But within ranks 2 and 0 the ids lie on cycles, and `mv` may even return its child's output unchanged. Could a proof be its own child, and vouch for itself? That is the loop that [Chakraborty et al.](https://eprint.iacr.org/2025/311) point out. The fold gives some protection, because each step moves to a fresh random point.

**Lemma 4 (fresh points, and the trapdoor).** (a) Add to the bad set of F1's first round the value $`\mathsf{p}'_1+\pi_1`$, for each child's point $\mathsf{p}'$. Then the bound $191/q$ still holds, and where Lemma 3 concludes that the children pass, none has its parent's accumulator. (b) If $\tau$ is uniform and independent of $\mathsf{F}$, then it has a preimage with probability at most $2^{-256}$.

*Proof.* (a) That round now has at most $2+n$ bad challenges, with $n\le 64$, and the prefix fixes them. Any other challenge gives $`\mathsf{p}_1\ne\mathsf{p}'_1`$. (b) $\mathsf{F}$ takes at most $2^{256}$ of the $2^{512}$ values. ∎

So barring a header collision or a bad challenge in its fold, no proof is its own child, whether or not the graph is finite. An honest fold meets one of the added values with probability at most $n/q$. A longer loop would close a cycle of hash calls, from a header through that proof's transcript and its parent's fold to the parent's header, and so on around. We do not bound the probability of that, and a graph without loops could still be too large to extract.

The trapdoor branch frees only the output. (B2) and (B3) still apply, so it ends no path in the graph. But it is tied to no particular output, so one preimage would free the output of every Pool proof. If SHAKE256 acts as a random function, then someone who tries $N$ values of the network's constant gets a $\tau$ that has a preimage with probability at most $N2^{-256}$.

### The assumption

The design assumes that the conclusion of Theorem 4 can be reached by an extractor.

**Assumption (extraction).** With the real BLAKE3, a feasible machine outputs, for all accepted objects, finite acyclic graphs of satisfying tables, linked as in Theorem 4. The machine has the provers' views and the signatures that were given to them, but it has no signer's key and obtains no new signature. There is also a log of hash calls on which the [history and service proofs](../short-proofs/recursive-inner-proofs.md) can be extracted.

This is a knowledge assumption, and it comes with no numerical bound. It mentions signatures because provers here can ask for them, the setting that [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study. They show that, given one-way functions, such extraction cannot hold in the standard model for every signing oracle. So the assumption is about [our hash-based signer](../signing/recursive-hash-signer.md), and excludes devices whose replies hold proofs. It is also about classical provers, whose views can be recorded, and we state no form for quantum ones. [Assumption (E) of the end-to-end argument](../systems/recursive-design-end-to-end.md) spells out both conditions.

The assumption asks for a feasible machine because the mere existence of tables says nothing. Collisions exist, and a step's pads have far more bits than its header, so for a generic hash some choice of pads gives any header at all.

Our theorems narrow down what has to be believed. Given (F), Theorem 4 shows that the graphs follow from a feasible way to find good ones. That means finding oracles for proofs that occur only inside tables, with no bad challenge, no loop and a feasible number of nodes. Theorem 3(a) is the ideal case of (G1) at the root, and Theorem 3(b) is the ideal case of a sound accumulation scheme. Each holds in its own game, and neither bounds the probability that even one step down fails.

The proof of Theorem 3 does show where oracles could come from, namely from a record of real calls that behaves as ideal ones would.

**Corollary 1 (records).** Assume (F). Take an ordered list of real calls with no hit, for the windows of both parts of Theorem 3, and with no placed hash step whose challenge is bad. Let it hold the calls that Check makes on an accepted object, and the calls of (B1) to (B3) on the words of each table extracted from there down. If no object lies below itself, then the accepted object has a good graph, with fewer nodes than the list has calls.

*Proof.* Facts (1), (2) and (4) in the proof of Theorem 3 use no probability, so they hold for the list, and give the oracles and (G1) to (G3). By (1), an accepted object can be read off its last hash step, which bounds the number of objects. ∎

Theorem 3 does not say how often such a list is available, since its records hold answers of $\mathcal{O}$. For its Theorem 5(c), [the design's specification](../systems/recursive-design-specification.md) states the assumption itself in terms of a log of real calls. That *log form*, called `Loc` in section 8, gives the graphs, provided that its extractor cannot sign and that decoding is feasible, as in Proposition 1.

### Related work on recursion

Fractal, by [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076), replaces the random oracle by a hash as a heuristic, and recurses on the result. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that one cannot simply keep the oracle: in the random-oracle model there are no succinct arguments for circuits that query it.

Theorem 5.2 of [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) builds recursion from a SNARK for circuits with an accumulation scheme, and our Theorem 4 is the descent of their section 5.4. Their depth $d$ is constant, because the extractor grows as $n^{c^d}$ (Remark 5.3 there). [Chakraborty et al.](https://eprint.iacr.org/2025/311) reach any depth from fast extraction and a primitive that keeps graphs acyclic and small (Definition 14 there). [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study how security depends on depth in general.

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses almost nothing if circuits may call the oracle and the extractor never rewinds. In their sections 2.3 and 2.4, in a setting without folds, they suggest conjecturing that attacks on a real scheme do no better than on a non-succinct one whose circuits have oracle gates. We define such [twins of this system](proof-cycle-twins.md) on a separate page, and treat loops and size for them. Its section 8 also treats extraction beside simulated proofs, which the theorems here do not cover.

## 8. Tests and Lean

The theorems are about the protocol as written, and section 7 also assumes (F). This section describes the programs that test the constants, the circuits and the arguments, and says what Lean checks.

### The triples and the circuits

[A script](../../code/recursion/self-verifying-proof-format/block_triples.py) builds both triples from section 2 and Appendix B. On 64 random inputs it solves the constraints one bit at a time, which fixes every stored word, and the outputs are BLAKE3's. When a control bit is set, the correct value of cur passes; flipping any bit it must match breaks a constraint. Its six matrices have the same fingerprints as [those in Lean's library](../../lean/recursion/self-verifying-proof-format), for which Lemma 1 is proved.

Section 2 of [the page on committed wires](recursive-build-census.md) tests the sixteen circuit files against the hash format. Their glue reads only words from 166 on, outside the mask zone. For the Pool, Big and Mid children and the folds, though not for the inner proofs, the hash steps, trees and headers have the lengths, keys and order of section 6, and every word that a constraint combines with a challenge is hashed or fixed by constraints. It also flips bits throughout an object of each circuit, and Check refuses them all.

To learn what the glue says, [a solver](../../code/recursion/self-verifying-proof-format/solver.out) reads each file and makes only the deductions that the constraints force, starting from random children, hints, pads and messages. On all sixteen circuits this fixes every input of every hash call in (B1) to (B3), and every public word, to the value that the prover computes. Random children are not valid proofs, so some constraints fail, and [just the expected ones do](../../code/recursion/self-verifying-proof-format/cheaters.out): the Merkle roots, the grinding bits, and one for each check of W5, P1, P3 and F2. The solver does not model adders, so ranks and selectors are tested apart, on the seven narrow circuits with one slot: the ids of a slot pass, while other selectors and higher ranks fail. When we remove the 13,103 rows of `seal` one at a time, the solver notices all but two. Both test carries that a constant already fixes, and one also holds a product for the selector. These tests check identities only at random points. Of (B4), they cover the inputs of the trapdoor's call.

### Cheating provers and a second verifier

[One experiment](../../code/recursion/self-verifying-proof-format/cheaters.out) shows the fold at work. We cut a check from three circuits, keep the true registry key, and run the test ledger with hints and folds on the weakened master table. With true hints, the 43 proofs of those circuits fail at P3. The steps above them satisfy their own true circuits, and fail only at the decider. A parent that takes a false hint and folds on the true table fails at F2.

Lean's definitions of $V^{\circ}$ and the decider, below, also run as a program, which shares no code with ours. [It recomputes the registry key](../../code/recursion/self-verifying-proof-format/second_verifier.out), accepts an object of each circuit, and refuses a flipped bit in every seventh word of a Pool, a Seal and a Mid object. On the 85 objects of the experiment above, its verdicts on proofs and accumulators are those of our verifier.

### Toys

[A fold over GF(16)](../../code/recursion/self-verifying-proof-format/fold_cheater.py), with one child and three index bits, is small enough to try every message. On three random tables, the best cheater wins with probability $1-(1-2/16)^4$, using both bad challenges that Theorem 2 allows in each of the four rounds. The search treats all nonzero defects alike, since scaling a polynomial keeps its roots. The cheater always wins if the pads or $v_1$ come late, if two claims share a power of $\mu'$, or if a factor $`1+\mathsf{p}_e`$ is left out where the table is nonzero.

[A small copy of the hash format](../../code/recursion/self-verifying-proof-format/hostile_oracle.py) tests the proof of Theorem 3, with an oracle that returns any unbarred value that the cheater asks for. Facts (1), (2) and (4) held in every game, with at most three bars per entry. Dropping one kind of bar broke them in 11 of 12 cases, the exception being an entry's own window. [A third toy](../../code/recursion/self-verifying-proof-format/merge_weight.py) confirms over GF(8) that the checksums of W0 turn any nonzero input into at least three nonzero words, and that both are needed.

### Lean

Lean checks the coding results that section 4 imports, for [the polynomial-multiplier test](../../lean/short-proofs/reed-solomon-polynomial-multipliers) (`basic_powers_form`, `clear_check_defect`) and for [folded openings](../../lean/short-proofs/folded-tower-openings) (`johnson_count`, and `fold_budget` with one bound for all folds). It also checks [our sizes](../../lean/systems/trusting-proximity-bound): the integers of the five upper levels (`recursive_upper`), and the steps from $`\mathbf{O}_{J-1}`$ to P3 as an interactive protocol with true hints, leaving out grinding and the rejection of 0 (`recursive_ends_tower`).

The rest is in [the recursive design's library](../../lean/shared/recursive-ledger), and [another page](../systems/recursive-machine-checks.md) explains it. It concerns Lean's own definition of $V^{\circ}$, whose match with this text is tested, as above, and not proved.

In that library, the circuit files appear as variables. Each theorem about them has as a hypothesis that a mechanical check evaluates to true. Such a check is a Boolean function of the files, the registry key and untrusted advice. `Gt.ok` checks the registry key, the shapes, the triples and the frame, and `recAll`, `mixS` and `mixAll` add checks on the applications, the inner proofs and the ledger's parameters. The checks are evaluated as compiled code. Applying a theorem to particular files then means trusting Lean's compiler and the program that reads the files, as well as the kernel. `recAll`, [run in this way](../../lean/systems/recursive-machine-checks/tools), [returns true](../../code/shared/recursive-proof/checks.out) on the circuit files of [our implementation](../../code/shared/recursive-proof). [`mixAll`, which includes `mixS`, also returns true](../../code/systems/recursive-machine-checks/instance.out) for a ledger with one rule set.

- **One step.** `Gt.good` has the joint conclusion of Theorems 1 to 3, for one ideal cipher that also hashes the headers. Its bound is cruder, about $`Q2^{-131}+2581\,Q^22^{-256}`$ for sixteen circuits, and its extractor is not timed. Lemma 4(a) is `new_rare`, for a random function on whole messages.
- **The circuits.** `Gt.reads` and `Gt.frames` prove Lemma 1 and, leaving aside the applications, (F), with two conditions. The acceptance of the children in (B2), and the fold in (B3), are proved only for tables with the registry key in their header. And a child's acceptance is proved only if its claims are true, which is the case that Lemma 3 uses. Commitments precede challenges. In a proof this holds on any log of calls where no digest occurs in its own input or in an earlier one (`Gt.first`). In a fold it holds on any collision-free log in which the registry key is never a digest (`first_fold`).
- **The graph.** For a root of `seal`, `rl` or `mv`, `gateH` and `nodeH` give the tables of Theorem 4 as a list. It has at most two more members than there are hash calls (`Gt.size`). The hypothesis `Loc`, in full `Gt.Loc`, supplies a collision-free log of real calls on which the conclusions of Theorems 1 and 2 hold at each node, and on which the descent ends.
- **The ledger.** `rec_all` takes such a list for each accepted block, and a log on which history and service proofs extract. It shows that each table meets its relation (`goodH`), that the steps form a derivation (`derivedHeader`), and that each output is true (`RecursiveSoundness.truth`). It concludes that the ledger is safe, short of forged signatures, lost keys and malicious signers, or there is a collision or a preimage, though not every such case comes with a program that finds it. `rec_chainP` starts from `Loc` instead of the lists.

`Loc` is the log form of the extraction assumption, and nearly restates the list of tables. What these theorems add is that satisfied circuits verify their children and imply the ledger's rules. `Gt.good` cannot supply `Loc`, because an ideal cipher almost never returns BLAKE3's real values (`loc_rare`).

The two ledger theorems treat one test network, since their check fixes one of its hash constants. They take one line of blocks from an empty genesis, constant issuance, the design's own transparent pool (which holds the public coins), and signing devices that follow their rules. To say whose funds are safe, they take a list of honest parties' notes and devices. They cover no reorganization, and no upgrade under the same registry key. Trusting Lean's compiler, their hypotheses [hold together](../../code/systems/recursive-machine-checks/instance.out) on a chain that uses all sixteen circuits, with tables from honest provers, 13 listed notes and no listed run of a device. The checks are for the keyed format of section 6, and do not carry over to the design's variant [on plain, unkeyed hash calls](../systems/hash-modes.md).

Lean also treats *twin circuits*, which are ours with the outputs of the proof's hashes taken as free words. A non-succinct verifier must check those words against a random function. Assuming that a mechanical check accepts the twin circuits, as it does in a compiled run on the twins of our files, and that the calls listed in each table are true and logged, Lean proves extraction at any depth (section 10 of [the page on twins](proof-cycle-twins.md)). No theorem carries this over to our circuits, which compute the hash themselves.

## Appendix A. Rounds

The last four columns give the bits of each round, with the size of the list and the grinding included, rounded down. They come from [the script](../../code/recursion/self-verifying-proof-format/levels.py) of section 4. Words are those sent in one round, without the opened columns and their siblings. Where a cell has several numbers, they are for the shapes that have that round, in order.

| Round | How many | Words | Degree | Pool | Seal | Big | Mid |
|---|---|---|---|--:|--:|--:|--:|
| N0 | 1 | 66, 4 | $3\cdot 2^{b+2}$ | 166.4 | 169.6 | | |
| N1 | 1 | 189 | 126 | 175.0 | 177.2 | | |
| N2 | 20, 19 | 6 | 2 | 181.0 | 183.1 | | |
| N3 | 1 | 6 | 2 | 181.0 | | | |
| N4 | 1 | 18 | 8 | 179.0 | 181.1 | | |
| W0 | 1 | 4 | see Lemma 2 | | | 148.3 | 155.3 |
| W1 | 22, 19 | 6 | 2 | | | 183.3 | 181.3 |
| W2 | 1 | 21 | 7 | | | 181.5 | 179.5 |
| W3 | 1 | 2295 | 765 | | | 174.7 | 172.7 |
| W4 | 21, 18 | 9 | 3 | | | 182.7 | 180.7 |
| W5 | 1 | 21 | 9 | | | 181.2 | 179.1 |
| L1 | 8 | 6 | 2 | 181.0 | 183.1 | 183.3 | 181.3 |
| L2 | 1 | 3 | 1 | 182.0 | | | |
| L3 | 1 | 192 | $2^{31}$ | 151.0 | 153.1 | 153.3 | 151.3 |
| L4, a row fold | 7, 6, 7, 7 | 6 | 2 | 144.6 | 152.1 | 147.2 | 145.2 |
| Big's first $\zeta$ | 1 | 4 | | | | 158.8 | |
| Big's test 0 | 1 | 4 | | | | 132.00 | |
| Big's row fold at level 1 | 4 | 6 | 2 | | | 150.1 | |
| Seeds | 1 | 4 | | 143.7 | 167.5 | 181.3 | 168.9 |
| Test $J-1$ | 1 | 598, 609, 1058, 739 | $`t_{J-1}`$ | 132.00 | 132.00 | 132.00 | 132.00 |
| All later sum rounds | 22, 20, 21, 22 | 6 | 2 | 191 | 191 | 191 | 191 |
| $\zeta$ of P1 | 1 | 93, 93, 90, 60 | $k/\mu+r-1$ | 184.9 | 184.8 | 185.0 | 185.1 |
| Test $J$ | 1 | 544, 544, 1056, 736 | $t_J$ | 132.00 | 132.04 | 132.75 | 132.02 |

In all, the four shapes have 67, 61, 94 and 83 rounds. The tests are the weakest, and every other round has at least 143 bits. Each nonce lies in the call that gives its challenges, so one try at grinding is one call. A proof takes roughly $2^{21}$, $2^{21.5}$, $2^{16.5}$ and $2^{17.5}$ tries on average.

In a fold, the message before F0 has $11n$ words, and 19 more in Pool. For $n=1,2,8,64$, that round has 191, 189.6, 187.4 and 184.4 bits. Each of the 54 or 42 rounds of F1 sends 6 words and has 191 bits. With the bad values that Lemma 4(a) adds, the first of them has 185.9 bits at $n=64$.

## Appendix B. Places and constants

[The script that builds the triples](../../code/recursion/self-verifying-proof-format/block_triples.py) follows this appendix. *Half* $n$ of a block is the 32 bits of word $\lfloor n/2\rfloor$ that start at bit $32(n\bmod 2)$. In both triples, a linear bit constraint lies in $\mathsf{C}$.

**Narrow blocks.** Each use of BLAKE3's function G computes six values: $v$, a sum of three and a sum of two, and then the same again. Number all 336 values in BLAKE3's order. Value $n$ is stored at half $n$, or at half $n-\lfloor(n-312)/6\rfloor$ if $n\ge 312$. The exception is the last sum in each of the last four uses of G. That is state word $8+i$, for $`i<4`$, and it is not stored, since it is the XOR of output half $i$ and value $316+6i$.

Bit constraints are indexed like the bits of a block. Those of value $n$ lie at half $n$, and for a sum, $c_0=0$ is at bit 31. The constraints at words 168–179 select, those at 180–183 give the output, and those at 187–190 give its upper half.

The constraints at words 184–186 are the adder. Its inputs are words 188 and 189, word 190 holds the carry into each bit, and word 192 holds the AND of the inputs. Word 191 has the carry out at bit 0 and the carry in at bit 1, and is otherwise zero. Bits 1 to 63 of the constraints at word 185 fix that carry in and those zeros.

**Wide blocks.** Addition $`j<6`$ of column $`i<4`$ in half-round $`n<14`$ has the gates $(n,j,i,\text{bit})$, from high bits to low. Its carries are stored at half $4(6n+j)+i$, with 94 in place of $6n+j=83$. The gates $14\cdot 2^{10}+64i+\text{bit}$ select word $`i<12`$ of cv and the message. The gates $15\cdot 2^{10}+32i+\text{bit}$ give output half $`i<16`$.

The constants of the wide zero check are these words, in hexadecimal:

| $\mathsf{n}$ | $`\phi_{\mathsf{n}}`$ | $`\psi_{\mathsf{n}}`$ |
|---|---|---|
| 0 | a181e7d66f5ff795 | b78381df676d4d1b |
| 1 | b973d466f5c9d0ca | fd6b7ae67ee16d1b |
| 2 | 5eed70a1716ac784 | b91a0f2e9713ec10 |
| 3 | 461f4311ebfce0da | b91a0f2e9713ec11 |

**Hash keys** come from derive_key:

| Value | Context | Input |
|---|---|---|
| $`\mathsf{k}_m,\mathsf{k}_t`$ | `pq shielded test proof keys` | as in section 6 |
| $\mathrm{cl}(i)$ | `pq shielded test proof class` | the word $i$ |
| agg, fp, fc, td | `pq shielded test` followed directly by the name | empty |

**The trapdoor.** The 33 bytes that $\mathsf{F}$ hashes are td and 0xff. The constant $\tau$ is SHAKE256 of the length byte 0x02, the label `td`, and one chaining value. That value is the START compression, under IV, of the ledger hash's first message block for the tag 1032. The block holds the tag, the network, and the digest of the fixed parameters in Appendix A, §16 of [the specification](../systems/recursive-design-specification.md). Both $\tau$ and the slots' sets of ids are constants in the constraints.

**The registry key** is BLAKE2b with the personalization `pqreg`, on the words listed in section 4 of [the supplement](self-verifying-proof-relations.md).

The scripts for this page, with their outputs, are in [its code folder](../../code/recursion/self-verifying-proof-format).
