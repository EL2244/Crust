# Release, then absorb: the three costs of merging other people's proofs

In [Tachyon](../../01-tachyon.md), the work of proving a transaction can be shared among several parties. A signing device, the wallet's computer, *sync services* (which help to prove that a note is still unspent) and aggregators each prove a part, and the proof system merges the parts two at a time. Whoever merges two proofs need not know the secrets behind either. What does such a stranger need, and how much of it can hashes and lattices supply?

A Schnorr signature shows the pattern. Its holder knows a secret $w$ with $y=\varphi(w)$, for a linear map $\varphi$. To sign $m$, the holder commits to a random mask $\mu$ as $a=\varphi(\mu)$, hashes to get a challenge $c=G(a,y,m)$, and publishes $z=\mu+cw$. What is left to check is the claim $\varphi(z)=T$, where $T=a+cy$. This claim has the same shape as the one that we started with, but its witness $z$ is public. We say that the holder has *released* it. Now anyone can *absorb* it, for example by taking a random linear combination of a thousand such claims and publishing one $z$ for them all.

The claim itself merges easily. But the absorber still owes the final verifier three things.

- The **link** ties the released value to the commitments: $T$ really is $a+cy$.
- The **provenance** of the challenge shows that it came after the commitments: $c$ really is $G(a,y,m)$.
- The **weights** are the coefficients of the check. They are trivial for Schnorr. For a circuit they depend on each prover's own challenges, and must be rebuilt for every prover.

A recursive merge also owes a **base rule**, which says where the recursion stops. The list is a way of sorting the costs, and we do not prove it complete.

![A Schnorr holder releases commitments, a challenge and a masked value. The absorber owes a link, a provenance and a claim with a public witness. The link and the claim differ between curves, lattices and hashes, while provenance is the same for all three.](figures/release-then-absorb-1.svg)

Taking the costs one at a time, we find the following.

**The link can be exact over Module-SIS.** In one interactive merge, an extractor recovers a witness that meets the very norm bound that was claimed for it, so bounds need not grow with depth (Theorem 3). [A recursive prototype](../../code/systems/lattice-node-design) merges two proofs of roughly 500 kB in about 50 ms, or 100 ms if it also checks both on receipt. Its challenges are derived with Poseidon in the circuit; its recursion depends on the random-oracle heuristic.

**Depth need not cost exponentially.** Suppose that, unlike in that prototype, the verifier derives the challenges itself, and each merge leaves its messages on chain, among them one random linear function of its witness. Under further conditions, a classical extractor then loses only a polynomial factor in the depth (Theorem 8). We prove the main condition for a lattice merge of public witnesses. For one path of such merges, with depth 64 and 64-byte digests, the reduction guarantees 84 bits, where we estimate 39 for the usual argument. The count covers the merges alone: a wallet proof that fits under them as a leaf is an open problem.

**Weights trade advice against work.** By sending some partial sums, a prover can save the checker most of the effort of rebuilding the weights. We determine the exact trade-off when there is a single linear checker, the table is generic and the claims rarely lie in a fixed hyperplane (Theorem 34). Within a merge whose verifier derives the challenges itself, and under conditions on the merge and on the shape of the weights, the partial sums do not have to be committed to, and none of them is retained (Theorem 35). With a random table of 1.47 million entries, 576 bytes of partial sums reduce the absorber's time on the weights and their sumcheck from 401 to 80 µs per proof, in batches of 1,024.

**Provenance is the hard one.** Every practical post-quantum merge here that needs no trusted setup either keeps some bytes of each proof on chain or computes the challenge hash inside a circuit. The other routes that we explore are ruled out in a model, or need trust, state, another message or impractical sizes.

These are tools more than systems: nothing built from them here beats our hash baseline end to end. The main text and Appendix A give the ideas, and Appendix B states each numbered result with its full hypotheses. Where another page proves the same result, Appendix B links that proof. Appendix C has the baselines and related work, and Appendix D lists what Lean checks.

## The frame

Releasing is less special than it looks. Suppose that the *holder* of a secret sends one message, with no shared keys and no clock. If anyone can complete the rest of the proof, and the result depends on that message, then the message is already a non-interactive proof (Theorem K1). So we treat every holder as releasing a proof and then leaving.

Circuits can be released just as Schnorr keys can. Take the constraints $Aw\circ Bw=Cw$, where $\circ$ is the entrywise product. The holder commits to two lines, $k(X)=m+Xw$ and $E(X)=t_0+Xt_1$, and publishes their values $k$ and $E$ at the challenge $c$. The check is

```math
Ak\circ Bk-c\,Ck=E.
```

As a polynomial in $c$, the left side has the leading coefficient $Aw\circ Bw-Cw$. So it is a line exactly when $w$ satisfies the constraints. The mask $m$ makes $k$ uniform on the secret wires. On the constant and the public inputs it is zero, and is checked to be. The result is a relaxed instance of Nova, the folding scheme of [Kothapalli, Setty and Tzialla](https://eprint.iacr.org/2021/370), whose witness is public.

### What absorbers do

An absorber can join two claims, *cut* a claim out of a merge and leave only its digest, mask a claim with fresh randomness, or close everything in a *final proof*, which cannot be merged again. Its basic move is the *fold*: given committed vectors $W_j$, called *columns*, and challenges $c_j$, it replaces them with the single vector $z=\sum c_jW_j$.

Merges form a tree, whose *leaves* are releases and whose inner *nodes* are merges. A merge drops the bulk of each child, its *body*. An *open* merge keeps its own messages, the *history*, for the final verifier to check. A *closed* merge has them checked by its parent's circuit, so that nothing piles up.

The input that is hashed to get a challenge is an *oracle point*. A prover's *own* challenge is hashed from its messages alone, and a *shared* one from those of several provers. An *outside challenge* is one that the final verifier derives directly, outside any circuit.

One kind of holder will matter often. The *device* holds the seed and approves payments, driven by an untrusted computer, the *host*. We call a holder *seed-only* if its reply is a function of its seed and the request. It remembers nothing, so the host can *reset* it and ask again at will.

### What curves give

Pedersen commitments have four properties at once. They add. They are *total*, meaning that every preimage is a valid opening, so nobody has to prove that an opening is well formed. They are unique strings of 32 bytes. And they hide perfectly. Together these make the link one group equation, let the weights be deferred, and give hiding, public sums and a short final proof. Even so, they leave provenance to a hash.

No post-quantum commitment that anyone can compute has all four. Take one that is total, adds over polynomially many known generators $e_i$, and has unique strings of fixed length. The map from integer vectors $x$ to the commitment to $\sum x_ie_i$ is then constant exactly on the cosets of a lattice. That is an instance of the abelian hidden subgroup problem, which quantum computers solve, so binding or hiding fails (Theorem K5). Results of this kind are known: [Armknecht, Gagliardoni, Katzenbeisser and Peter](https://eprint.iacr.org/2014/029) prove one for encryption that is an exact homomorphism of abelian groups, and [Alamati, Montgomery and Patranabis](https://eprint.iacr.org/2019/608) for one-way functions that are such homomorphisms.

Lattices escape by giving up totality. An *Ajtai commitment* is $AW \bmod q$ for a public random matrix $A$. It adds, but it takes kilobytes and binds only short vectors $W$. Much of the work on the link goes into paying for that word "short".

### Four yardsticks

We compare against four prototypes of our own, which Appendix C describes. ([Chapter 11](../../11-designs.md) compares whole designs.)

| Prototype | What it absorbs | Size of an input | Time on one core | On chain, per input |
| --- | --- | --- | --- | --- |
| *Hash baseline* | Hash-based proofs of a spend with two inputs and two outputs | 59 kB | 9 ms per proof | A share of a 60 kB final proof |
| *Lattice recursion* | Two Module-SIS proofs of payments at a time | 286 kB | 81 ms per payment | A share of an 84 kB final proof |
| *Hash recursion* | Two hash-based proofs at a time | 115 kB | 0.30 s per merge | A share of a final proof |
| *Cross-prover batcher* | Hash-based proofs of one Merkle path, 1,024 at a time | 43 kB | 0.8–1.3 ms per proof | 128 bytes, and 0.06–0.73 kB of batch proof |

The hash baseline is [the prototype](../../code/shared/cell-prototype) of [the cell design](../systems/cell-design.md), which builds each transaction from identical cells and checks nullifiers in the clear. Its wallet proves a spend in 0.07 s. Both it and [hash recursion](../short-proofs/blake3-leaf-proof.md) compute challenges inside circuits, so their soundness is heuristic. Hash recursion also has a smaller, slower form, at 85 kB and 0.46 s. Lattice recursion is the prototype of [the lattice-node design](../systems/lattice-node-design.md), a descendant of the padded node below, and its circuit computes its challenges too.

[The cross-prover batcher](cross-prover-batching.md) uses outside challenges, which lets us prove something about it. Its statement is small: 52 hash calls, against over 800 in the hash baseline, and no check of *spend authority*, that the owner approved the spend. It takes 1.3 ms with SHAKE256, and 0.8 ms with the 12-round permutation of TurboSHAKE, by [Bertoni et al.](https://eprint.iacr.org/2023/342) For the protocol as specified, a reduction guarantees 52 to 57 bits for the proof system alone. That rises to 107 if finding many inputs with one digest is as hard as for a random function (Assumption (multicollision level) in Appendix B). When the 256-bit hashes inside the statement are counted too, the reduction guarantees 45 to 52.

Here and below, proofs cover classical attackers in the random-oracle model unless we say otherwise. A count of [bits](../../conventions.md#security-bounds) is what a reduction guarantees in that model. Most of our reductions rerun the attacker many times, which costs them about half of the bits of the underlying problem.

## Link: exact over Module-SIS

The trouble with a lattice fold shows when we try to extract from it. The extractor reruns the prover with one challenge changed from $c_j$ to $`c'_j`$, and gets

```math
W_j=\frac{z-z'}{c_j-c'_j}.
```

This is a fraction with a short numerator and a short denominator. Modulo $q$ its entries can be huge. But the child's claim was about a short vector, so the merge has to test shortness, and the test has to work for any vector at all.

### A shortness test for any vector

Multiply each entry by its own random polynomial with $D$ binary coefficients, add the results, and ask that every coefficient of the sum be at most $\eta$ in size. Look at one entry $s$, and fix all the other polynomials. If two choices of its polynomial both pass, then they differ by $\pm 1$ in some coefficient, where the two sums differ by $\pm s$. So $|s|\le 2\eta$. A larger entry passes for at most one choice in $2^D$.

A fresh polynomial for every entry is far too many challenge bits. So we arrange the entries in a $\mu$-dimensional array, draw one polynomial for each index along each axis, and weight an entry by the unreduced product of its $\mu$ polynomials. Let those of layer $l$ have $D_l$ terms. Lemma 1 says that a vector with an entry above $2^{\mu}\eta$ passes with probability at most $`p_{\mu}`$, at any modulus, where

```math
p_0=0,\qquad p_l=2^{-D_l}+\tfrac{1}{2}(3/2)^{D_l}p_{l-1}.
```

Two layers of 213 and 134 terms give about $2^{-133.6}$, and the sum, a polynomial of degree 345, has 346 coefficients.

The test leaves some slack between the bound checked and the bound proved: a factor of $2^{\mu}$, or 4 for those two layers. [Geng and Plançon](https://eprint.iacr.org/2026/2146) prove the same slack for a different test, built on tensor trains. The nodes of this section use a variant of our test in which the terms of the weights are spaced out, and which also handles entries that are long polynomials (Lemma 2). Its slack is $2^{69}$ in the open node and $2^{77}$ in the plain node, both of which we introduce below.

### From a loose bound to an exact one

So much slack sounds useless, but a large modulus makes it harmless. Take the Ajtai modulus to be the proof system's own 255-bit prime $p$. An extracted fraction then names one vector over $`\mathbb{F}_p`$, and ordinary field arithmetic can prove that the sum of its squared entries is a claimed number $\nu$, modulo $p$. The test shows that no entry exceeds $2^{114}$, which at our lengths is small enough that this sum cannot wrap around. So the squared norm is $\nu$ over the integers, exactly.

Theorem 3 turns this into a compiler, in the decompose-and-fold pattern of [Boneh and Chen](https://eprint.iacr.org/2024/257). It starts from an interactive reduction that uses ideal oracles for vectors over $`\mathbb{F}_p`$, ends in linear claims, and is sound against unbounded provers. It gives an open merge on Module-SIS commitments of one fixed size, with instances in the clear, which we call the *open node*. The output meets the same norm bound as the inputs. Given a computed bound on the share of challenge differences that are not invertible, the added error is near $2^{-132}$, plus the advantage of a Module-SIS solver that runs in expected time. An honest prover needs caps on the norms of its columns and may have to redraw the fold, which raises the error to $2^{-128.6}$ at 256 draws.

### Closing the recursion

The *plain node*, the *hiding node* and the *padded node* close a variant of this node by checking both children's transcripts in the circuit, each construction extending the one before. Each proves one *step* of an application. A step takes up to two children, and outputs a public *header* and a *set* of values, such as nullifiers, held as the roots of a polynomial.

What we can prove is one interactive step, for a circuit that correctly encodes the checks. For the plain node this is Theorem 5 of [the closed merge over Module-SIS](module-sis-closed-merge.md). For the hiding node it is Theorem C′ of [the lattice merge proof](lattice-proof-node.md). Fiat–Shamir and the recursion are heuristic, because the circuit computes the challenge hash.

### Hiding without programming the hash

A released proof should be [unlinkable to the proofs that it came from](../../goals.md#r18). The usual simulator picks the challenges first and programs the oracle to match. That is not possible here, because a circuit computes the hash. Two ideas get around it.

The first is to *shift the challenges*. The prover starts with a statistically hiding commitment to random pads $\sigma_i$, and takes challenge $i$ to be $H(\text{past})+\sigma_i$. The commitment binds the pads before the hash values are known, so interactive soundness survives. And if nothing else that is hashed depends on the pads or on the commitment's randomness, then the challenges are nearly uniform for every function $H$ (Lemma 4).

The second is to *test the inputs first*. A prover that redraws the fold until it is short leaks something through the challenge that it ends on. Lemma 10 uses a tail inequality of [Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842) to bound the probability of a long fold by a few spectral quantities, computed separately for each child and for the step with its set. The prover checks these in advance, refuses inputs that fail, and then never redraws.

A release now takes two nodes. The first runs the real step, with masked columns and shifted challenges, and the second, also masked, verifies the first. Theorem 5 of this page says that, for almost all commitment keys and for every hash in the circuit, the output is within statistical distance $2^{-121.9}$ of a distribution that depends only on its public part. That distribution may include failure. So two inputs with one public part give nearly the same release. The inputs may be forged, and this matters for secrets that the public part fixes, such as a preimage of a hash in the header. With advice on the commitment key, a simulator can try to forge an input for the public part and release that through the identity step, if the set passes the test and that step may output this public part. Lemma Sim of [the lattice-node design](../systems/lattice-node-design.md) does this for that design's fold. How often its tries succeed is measured, not proved.

The theorem takes a true step and valid inputs that pass the test and that the prover refuses on no other ground, so a refusal can still leak a bit about a private input. It assumes true randomness, exact samplers, no timing leak, completeness and a list of what each message reads. The proof is that of Theorem 6 of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md).

The padded node takes up the refusals. It adds random pads that flatten the spectra of Lemma 10, and Lemma (a pad is found) shows that a padded try passes the test at least half of the time, whatever the step's wires hold, if the other columns stay within caps and the prover draws its pads and computes the test as the lemma assumes. The retries still show in the prover's time, and a pad that others can see may tag a proof. The node also has a Poseidon sponge, and room for 40 kinds of step. One interactive step of it is again sound, given a correct circuit (Theorem C″ of the lattice merge proof).

### What it costs

[Our prototype](../../code/systems/lattice-node-design) runs the fold of [the lattice-node design](../systems/lattice-node-design.md), an edited form of the padded node. [The times](../../code/systems/lattice-node-design/times/tables.out) are for a single AVX-512 IFMA core, after the children have been received; the set is not counted in the sizes.

| Job | Time | Size |
| --- | --- | --- |
| Merge two proofs | About 50 ms | About 500 kB |
| Release | 0.10–0.12 s | 497 kB, or 286 kB after one more step of 46 ms |
| Final proof | 0.33–0.35 s | 83–85 kB |
| A payment from new notes, in four nodes | 0.20 s | 286 kB |

Hash recursion proves BLAKE3 calls and merges two proofs in 0.30 s and 115 kB. [A hash-based re-proof](../zero-knowledge/unlinkable-reproofs.md) is roughly a fifth the size of a release before that last step, and hides among the valid proofs of one statement. Compared with the hash baseline's wallet, the payment needs roughly triple the time and about five times the upload. [Tachyon's proofs](../../code/shared/tachyon-sizes) are much smaller, with 6.2 kB for a wallet's proof, which an aggregator can merge, and 17.7 kB for a block's merged proof, a fifth of this final proof. An aggregator's proof can be merged again only before it is compressed, when it takes 145 MB.

Because the prototype expands its randomness from a seed, its hiding is computational. The hiding node comes with a toy ledger of nine steps, with no spend authority, whose rules admit a double spend and let a sync service recognize the release that uses its proof. The hiding node and the padded node both carry a public *step counter*, which must rise from child to parent so that the recursion has a base, and which shows the depth unless a rule fixes it (Theorems 40 and 46).

## Link: two merges with outside challenges

If the verifier derives the challenges, no circuit has to compute them, and a proof in the random-oracle model can cover the whole tree. Appendix B opens with a *forking theorem* for this setting, which turns three conditions on a single node into an extractor for a tree of capped depth. Each challenge now leaves something on chain, so we want very few.

### Two challenges, if we accept fractions

Extraction gives fractions, so why not let witnesses be fractions, provided that they are not too complicated? One test then bounds the denominator and the size together. Over the integers, draw a Gaussian $\psi$ and ask that $\psi W$ be a small integer. The fraction $W=1/D$ passes only when $D$ divides $\psi$. A large integer $W$ passes only when $\psi$ is small. Until $\psi=0$ becomes the likeliest way to pass, the probability is roughly inverse to the denominator times the size, where any size below that of an honest witness counts as 1. We call this product the *height*.

Now let $R=\mathbb{Z}[X]/(X^d+1)$, with $d$ a power of two. For $W$ over the fraction field of $R$, the height at scale $b$ is the norm of the denominator ideal times the size at each complex embedding $\sigma$:

```math
H_b(W)=N(\mathrm{den}\,W)\prod_{\sigma}\left(1+|\sigma W|^2/b^2\right)^{1/2}.
```

Fix $W$ and an offset $y_0$, take any $B$ and $d\ge 256$, and draw a Gaussian row $\psi\in R^n$ of width $`s=\sqrt{d}\,B^{1/d}/2`$. Lemma 15 says that $y_0+\psi W$ is integral and of norm at most $\eta$ with probability at most

```math
\frac{(1+2^{-22})^n\,e^{\pi\eta^2/(sb)^2}}{\min(H_b(W),B)}.
```

The ring makes the test cheap, because the width grows only as the $d$-th root of $B$. At $d=256$, a width of 12.9 reaches $B=2^{176}$.

This gives a very small protocol. A witness is a matrix $M$ with an Ajtai commitment and one exact claim, $\psi^{\top}M=u$. The absorber commits to the digits of each child's matrix, gets a Gaussian challenge $`\psi^{*}`$, and sends $`v=M\psi^{*}`$, digit by digit. The verifier checks that $v$ is short and that $`\psi^{\top}v=u\psi^{*}`$. So one message does three jobs. Its shortness is the height test. The equation checks the old claim. And $`v=M\psi^{*}`$ is the new claim, now on the other side of the matrix and with the same $`\psi^{*}`$ for all children, so that a second challenge can fold them.

Theorem 16 shows that, under Module-SIS, at capped depth and with the history kept, this is a reduction of knowledge for fractions of bounded height. It is complete for short integral witnesses, and the Module-SIS norm bound does not depend on the depth. Two challenges suffice when the children's claims are on the same side. The security proof, and only the proof, solves one shortest vector problem (SVP) in dimension 256, which costs $2^{75}$ by the heuristic [core-SVP estimate](../../conventions.md#lattices).

[The two-challenge merge](two-call-lattice-merge.md) works out this protocol, together with variants and costs. With witnesses of $2^{16}$ coefficients (59 kB), that page's prototype [merges two](../../code/recursion/two-call-lattice-merge/costs_times.out) in 0.84 ms (1.3 ms including input checks, decoding and encoding) and [keeps](../../code/recursion/two-call-lattice-merge/costs.out) 36 kB of history.

### Four challenges, and only digests kept

To keep less, a parent can prove its children's checks, and leave the verifier only the digests from which it derives the challenges. [The four-challenge merge](four-coin-merge-node.md) does this at a 40-bit modulus. It uses the test of Lemma 1, so its witnesses are short integer vectors and their norms do not drift. [Its proof takes](../../code/recursion/four-coin-merge-node/tests.out) 115 kB and leaves 1.44 kB on chain per merge. Theorem 6 of that page extracts from a tree whose height the verifier checks against a cap, and along one path each level costs 1.3 bits unless the nodes keep the symbols of the next section. The merge hides nothing, and it keeps more bytes per leaf than any of the four yardsticks.

## Link: extraction at any depth

The usual extractor for a tree is nested. To open a node it needs several answers from that node, and each answer comes from opening the parent, which needs several answers in turn. The number of runs multiplies at every level.

For the simplest folds this cannot be avoided. Take $L$ successive folds over a finite field that send nothing but binding linear commitments, with a large kernel on a samplable subspace of valid witnesses. Given a pseudorandom function (PRF), there is a prover from which a classical black-box extractor needs $2^{L-1}$ runs to open the first commitment (Theorem 6). This limits a proof technique, and it does not cover lattice folds or folds that send sumcheck messages.

So let each node say a little more. Write its public witness as a matrix $\omega$ with $k$ columns, draw an outside challenge $a$ of length $k$, and keep the product $\omega a$ in the history. We call it the node's *symbol*. To open a deep node, the extractor reruns the attacker from the query that gave $a$, and reads the new symbol straight off the output. It never touches the node's ancestors. The difficulty is that a symbol may be a lie, and the extractor cannot tell by looking at it.

Take $k=1$. True symbols are points $(a,y)$ on the line $y=\omega a$. Suppose that the first run showed a true point, and measure the slope from it to each later point. Every true rerun gives the slope $\omega$. Two false reruns give equal slopes only if their line passes through the first point, and that line meets the true one at most once, so this needs one particular value of the first challenge. Hence the first slope that repeats is almost always right.

For larger $k$, the extractor does this along $2k$ lines through the first challenge, and decodes the slopes as a Reed–Solomon word. With about $3.4k/\alpha$ expected reruns per oracle point, it fails on a true symbol with at most $\alpha$ times the probability of a false one, plus a small term for coinciding challenges (Lemma 7).

It remains to show that false symbols are rare, and here the parent helps. We ask that a false symbol under a successfully opened parent should need either an unlucky challenge or a break of an assumption, found with $O(r)$ openings of the parent when it folds $r$ columns. We call this property *lifting*. The rest is an induction down the tree, with $\alpha$ chosen so that the errors add.

Theorem 8 assumes lifting, computationally unique witnesses, and nodes that first hash their level and the size of their subtree. The final proof must be *straight-line*, that is, extractable from a single run. There are no simulated proofs and no grinding (proof of work before a challenge). With the depth capped at $L$, the reduction then makes $f=O(rkL)$ runs per query for one named path. For all $\nu$ nodes of a tree with fan-in $\sigma$, it makes $f=O(rk(\sigma L+\sqrt{\sigma\nu L}))$. Against $Q$ queries and time $T$, the main term of the error is $2\sqrt{fQT/\mathcal{W}}$, where $\mathcal{W}$ is the work needed to break the assumptions.

The merge of Theorem 16 already sends a symbol, namely $`M\psi^{*}`$, and we prove lifting for it when the children's claims are on the same side. Here are the bits for one path, counted where the bound reaches 1, for witnesses of $2^{16}$ coefficients, with 64-byte digests and $\mathcal{W}=2^{186}$, the core-SVP cost of the SIS problem in ML-DSA-65. They take the proof's own SVP call at its heuristic cost of $2^{75}$, and would be vacuous with a provable algorithm for SVP in dimension 256. Slide reduction avoids that call, at the price of larger commitments (Appendix B).

| Depth | 16 | 64 | 1,024 |
| --- | --- | --- | --- |
| Nested extraction (estimated) | 77 | 39 | 0 |
| With symbols (computed) | 85 | 84 | 82 |

With 256-bit digests the reduction with symbols guarantees 53 to 56 bits, and in the attacker's own time all its counts are up to one bit lower. It covers merges of public witnesses only, and a leaf that fits under them is an open problem.

The same idea works for hashes. Theorem 44, which is only sketched, extracts every active leaf of nested hash-based batches that is not simulated, with outside challenges. Its proof draws on those for [the cross-prover batcher](cross-prover-batching.md) and [its short batch proof](../short-proofs/short-batch-proof.md) and inherits the hypotheses made there, among them an assumption on the form of [the short block proof](../short-proofs/short-block-proof.md)'s rows. From the hash, collision resistance is all it assumes. The final proof must be straight-line, and the tree must have no cuts. The extractor gets through each level either by reruns, whose losses multiply, or by a symbol, whose losses add. Our estimate for 1,024 of the batcher's Merkle paths is 100 bits from the proof system by itself, at about 270 bytes per leaf on chain, provided the rounds above the leaves have errors of $2^{-113}$. That count is for TurboSHAKE's 12-round permutation, and with SHAKE256 it is near 295 bytes. Once the 256-bit hashes in the statement enter the count, the reduction guarantees 58 bits. These bits measure a time that includes decoding the final proofs, and in the attacker's own time they can be five fewer.

## Link: hidden queries

Rerunning the attacker costs half of the bits, and is harder still when the attacker is quantum. Could the reduction simply ask the prover about its witness, without the prover noticing?

Let the protocol draw a uniform row $r$ from the oracle, and have the prover send $rW$ for its committed $W$. The reduction replaces the row with $r=s^{\top}A+e+f$, an LWE sample plus a linear function $f$ of its choice. It knows $s$ and the commitment $AW$, so from a true answer it computes

```math
rW-s^{\top}(AW)=f(W)+eW.
```

For short $W$ this is $f(W)$ up to small noise. Under Module-LWE, every oracle point can carry such rows, undetectably even to quantum queries (Lemma 11).

Theorem 13 makes this a compiler. It starts from a protocol with hidden linear reads, which are tested only against the final short opening. That protocol must have error $\varepsilon$ per round even against an unbounded prover that sees the reads and answers them freely. The compiled protocol has public challenges, and its reduction never rewinds. For each target that the reduction guesses, the error is $O(Q^2\varepsilon)$ at $Q$ quantum queries, plus terms for the final proof, a PRF and the lattice assumptions. It needs outside challenges, capped depth and the whole history in every oracle point. Only efficiently testable events carry over from planted rows to real ones, so soundness for adaptively chosen statements needs falsity to be decidable.

[The page on hidden queries](hidden-queries-lattice-folds.md) builds a lattice fold of this kind, and proves it sound and complete. It is far from practical, as it keeps a computed 27 to 43 MB per merge. Section 9 there compares it with lists of hash-based proofs, which already have bounds of this kind.

## Provenance of challenges

A challenge is worth something only if the prover could not have known it earlier, and somebody has to vouch for that. Here are six ways to pay, at security parameter $\lambda$.

| How the challenge is justified | Price | Example |
| --- | --- | --- |
| Own challenge, derived outside the circuit | About $\lambda$ bits or more kept per proof | Half-aggregated Schnorr signatures |
| Hash computed inside a circuit | Soundness is heuristic, and a simulator cannot program the hash | Hash recursion |
| Shared challenge | Another message, plus state or a check on the other party's messages | FROST |
| Challenge drawn first | One-use tables, and a holder that remembers using them | Preprocessed masks |
| Key holders | Trust, for privacy or for *supply integrity* (that no value is created) | A committee that opens encrypted answers |
| No challenge | A reference string or a trapdoor | Linear PCPs under linear-only encryption; hash-and-sign lattice signatures |

The list is not complete. A clock fits no row, and neither do the impractically large constructions that replace the oracle with a keyed hash from LWE. Without a trusted setup, our practical merges all use one of the first two rows, and the next results suggest why.

### A short merge forgets where its challenges came from

To check that $c=G(x)$, a verifier has to query the oracle at $x$. If $x$ holds a random commitment, the verifier cannot guess it, so the merged proof has to point to it. Pointing takes bits.

Lemma 20 does the counting. Let the inputs be made independently. Given the oracle, the statements and the witnesses, let any fixed point be one of an input's oracle points with probability at most $2^{-s}$, leaving aside points that are fixed in advance or computed from the statement. Suppose that the merged proof keeps $\sigma$ bits per input, and that its check is deterministic and makes $q$ queries. Then the expected fraction of inputs whose points the check even touches is at most about

```math
\frac{\sigma+1}{s-\log_2 q},
```

once the fixed part of the proof is amortized. At $s=256$ and $q=2^{20}$, a merge that keeps nothing per input looks on average at no more than about one input in 236. The amortizing is slow, though: with a fixed part of 100 kB, the bound is vacuous below 3,400 inputs.

A check that never looks at an input's oracle points cannot tell a real Fiat–Shamir proof from a simulated one. A corollary of Lemma 20 draws the consequence, for simulators that have no trapdoor and program only points that the simulated proof's own check asks, none of them fixed in advance or computed from the statement. Without oracles in circuits, shared challenges or interaction, such zero-knowledge proofs for hard relations have, asymptotically, no short merge of this kind that is knowledge sound. [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) meet a limit of the same kind when they aggregate Schnorr signatures to half their size.

Could a different oracle help? Claims about the low-degree oracles of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383), or the arithmetized oracles of [Chen et al.](https://eprint.iacr.org/2023/587), can be accumulated while keeping nothing per claim. So we ask whether such an oracle $O$ can be built out of an ordinary one.

Theorem 32 shows what stands in the way. Let $O$ be computed publicly and statelessly, with no secret key and with $q_C$ queries, from a random oracle that appears in no circuit. Consider a merge of many claims $c_i=O(d_i)$, for inputs $d_i$ drawn independently from one distribution, whose check makes $q$ queries and is not shown the $d_i$. If it is sound against $Q$ queries, then it keeps at least about $\log_2Q-\log_2(\lambda q_Cq)$ bits per claim, unless $O(d)$ can be predicted from $Q$ points read before $d$ is known. So oracles of those two kinds, at polynomial degree, have no exact and unpredictable realization of this sort. The core of the argument is known from [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) and from [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728).

### Sharing a challenge without state

If every challenge costs bytes, a device and its host might answer the same ones. That is dangerous for a seed-only device. The host can reset it and change its own message, so that the same mask meets a new challenge, and two Schnorr answers give $z-z'=(c-c')w$ (Theorem K2).

Theorem 22 takes the host's freedom away. The device answers each round with only a salted hash of its message. It opens them all at the end, and only after it has verified the host's part of the proof. Suppose that each first request has just one continuation that the device accepts. Then no mask is ever opened under two challenges, and under the further conditions of Appendix A the secret survives resets. This is a result about hiding, and unforgeability is open.

### Linking several parties' releases

Alternatively, each party can make its own release under its own outside challenges, and pay for them. The releases are tied together by wide hashes of the values that they share. These hashes travel in the bodies, and one final proof checks that they agree.

Theorem 41, a sketch, says that against classical attackers the whole is about as sound as its weakest role. It rests on the theorems for [aggregation with outside challenges](native-challenge-aggregation.md), [light wallet proofs](light-wallet-batch-absorber.md) and [the cross-prover batcher](cross-prover-batching.md). It also assumes a lemma about the ledger: given witnesses for the accepted proofs, a violation with no unapproved spend yields a hash collision. We estimate that the reduction guarantees 61 bits, or, under the multicollision assumption, 105 with an encrypted signature of 256-bit strength and 108 with a separate release by the device, not counting the errors of simulating it. Hiding and security under resets are a conjecture.

One subtlety is that rerunning the attacker also reruns the honest devices, so the reduction uses up far more signatures than the real system would. Proposition 42 sketches three ways around this: a salt chosen by the device, a signature encrypted so that the victim can read it, or a separate release by the device. For the first we estimate 98 bits, with a signature of 256-bit strength and under the multicollision assumption. Hiding is open for the second, and the third rests on that conjecture.

Reruns can also be kept out of the reading of witnesses. In Theorem 43, another sketch, each prover encrypts its witness and spreads shares of the key over its committed columns, tagging each share through the oracle. The extractor finds the shares among the oracle queries of a single run. For a statement without spend authority this keeps an estimated 391 bytes per proof, plus a share of the batch proof. We estimate that extraction holds to 101 bits from plain collision resistance, given an assumed bound on the extractor's time and a final proof with round errors of $2^{-128}$. It builds on Theorems D1, D2 and E of [the cross-prover batcher](cross-prover-batching.md).

## Weights: advice against work

A released proof ends in a check $\langle u,f\rangle=0$, where $f$ lists the released values. The weights $u$ come from combining a large public table $T$, such as the circuit's wiring or a commitment key, with the prover's own challenges. Every prover has different challenges, so it seems that every proof costs the absorber a pass over $T$.

The prover can help. Let $T$ be an $n\times n$ matrix and let the claim be $v=x^{\top}Ty$, where $x$ and $y$ come from the challenges. The prover sends $h=Ty$ as *advice*. A checker picks a secret random $r$ and computes the sketch $r^{\top}T$, once and for all. For each proof it tests that $r^{\top}h=(r^{\top}T)y$ and that $v=x^{\top}h$. This is Freivalds' trick, and it replaces $n^2$ work by $n$ elements of advice and about $n$ work.

Theorem 34 shows that, for checks of this linear kind, the length of the advice times the length of the sketch cannot be lowered. Treat the table as an unknown vector of $D$ field elements, and let the claim be $v=\varphi\cdot T$ for a random $\varphi$ that rarely lies in any fixed hyperplane. The prover sends $l$ elements that are linear in $T$, over any number of rounds under its own challenges. The checker runs hidden linear tests, complete for every $T$, which read $c$ dimensions of $T$ chosen by its private randomness alone. Then an error below about $1/(l+2)$ forces

```math
(l+1)\,c\ge D.
```

This is a bound for one checker, one proof and a generic table, and it is vacuous if some released value is fixed or is a bit. Batches and shared challenges escape it. Tables over a subfield, such as lattice keys and wiring by zeros and ones, obey only a weaker bound.

In a merge, advice turns out to need no commitment. It is a list of partial sums, which anyone can compute after the proof's last challenge. The absorber uses it to run the first rounds of a sumcheck, the protocol that reduces a long sum to one evaluation at a random point. After those rounds all the proofs share that point, so one pass over $T$ serves all the proofs of one circuit in the batch. The final verifier repeats that pass, derives the challenges, and does tens of multiplications per proof. It never reads the advice, so none is kept, and false advice can only make the batch fail. This is Theorem 35, for merges that fit the forking theorem whatever the weights, with challenges of tensor shape and one batching scalar per equation. The pattern is that of helped verification in Sonic, by [Maller, Bowe, Kohlweiss and Meiklejohn](https://eprint.iacr.org/2019/099).

The saving is in the pass over the table. On a random table of 1.47 million entries, in batches of 1,024, [a program](../../code/recursion/release-then-absorb/advice.cpp) with 576 bytes of advice absorbs a proof in 80 µs in place of 401, and the wallet spends 0.41 ms more.

An arbitrary wiring map can be handled too, with more advice, some bytes kept per batch and more work for the prover (Lemma 36). What advice cannot remove is the cost of the challenges themselves. With outside challenges, the verifier must read about $\lambda$ oracle bits for each independent challenge that a forger could aim at (Lemma 37).

## The base: where recursion stops

Let us grant a strong form of the usual heuristic for recursion, *one-step extraction*: whoever prints an accepted proof could, with a little more work, print the step behind it and accepted proofs for its children. One might expect soundness to follow by walking down to the leaves.

But suppose that one allowed step is the identity, as it is when proofs can be rerandomized. A proof of a false statement can then be explained as the identity applied to a proof of the same statement, and that one likewise, for ever. Every extraction succeeds, and the walk never reaches a leaf.

Theorem 38 has both sides of this. Take a property like supply integrity, for which a bad header efficiently points to a bad child. Then a forgery is no more likely than the summed errors, plus the probability of a long backward walk. On the other hand, suppose that steps can be walked backward efficiently inside a decidable set of headers, as with the identity, or with merging and unmerging. Then there is a contrived verifier that satisfies one-step extraction and accepts every header in the set. An additively encrypted counter does not help. This is no attack on a real system: it shows that a black-box proof needs more than this assumption. [Chakraborty et al.](https://eprint.iacr.org/2025/311) meet such cycles in their work on malleable SNARKs.

The natural fix is a depth counter hidden inside the proof, and unlinkability defeats it. Suppose that releases forget their past statistically, so that all releases of one header have nearly the same distribution. A hidden measure then has a median that depends on the header alone. If the measure rises along honest steps, so does the median, and so the allowed steps can have no cycle (Theorem 39). This holds whenever the failure rate of the rise, plus twice the error in forgetting, is below 1/4.

So the measure may as well be public. If provers chose it freely, it could tag a proof, and tying it to the time would need an agreed clock. It is better computed from the header, and Theorem 40 does this for the hiding node. The verifier checks, outside the circuit, that the step counter is a fixed function of the header's type, its set size and its *anchor*, the ledger state that it refers to. Walks are then bounded, a shown counter carries no tag and needs no wall clock, and the circuit does not change. The price is that proofs received from the network can no longer be rerandomized, and a set cannot be shrunk in secret at one anchor. Refusals leak, too. And the bound on depth is as large as $2^{41}$, so the bound on forgery that it gives, in our example, never falls below $2^{-25.6}$. For balance under the hiding node's own steps, where an unmerge takes two children, our bound is vacuous at that depth.

Theorem 46 asks less of the counter. If the types are acyclic and some other measure can move only a bounded number of times, then counters need to be compared only on edges that change neither. Walks of extracted steps are again bounded. Some operations are still lost, and wallets need added rules, whose guarantees rest in part on further assumptions. Ranks and tiers like those of these two theorems are known, from [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506), [Chiesa, Tromer and Virza](https://eprint.iacr.org/2015/377), and [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678).

## How little soundness a ledger needs

So far we have tried to extract everything. But arguments from standard assumptions often give much less: the reduction picks a few positions in advance, and extracts only there. Can so little show that a ledger creates no money?

Suppose that the proof system has indistinguishable *modes*, one for each pair of transactions. A mode extracts witnesses, called *views*, for its two transactions, and the distribution of any one view agrees between modes within $\varepsilon$. This is an assumption. Appendix B gets it under LWE from a published batch argument and pairs of extractable hash trees, though only for a prover that holds all the views.

Two views are enough because every unit of value moves between two transactions, the one that created a note and the one that spent it. In the mode for a pair, we can compare the value that the spender claims from the creator with the value of the creator's outputs whose nullifiers first appear in the spender. Barring an invalid view or a collision, the first is at most the second. Each side of that inequality depends on one view, so its expectation is nearly the same in every mode that shows that view. Now add up the expectations over all pairs. We never see the whole ledger's witnesses at once, and we do not need to.

Theorem 27 takes a ledger's whole history from genesis, with a number $N$ of transactions that is fixed in advance. Each has at most $a$ spends and $a$ outputs, values up to $V$, and a net public outflow of size up to $aV$, where issuance counts as negative. Public data must say which view owns each position in the ledger, and a view spends only at its own positions. An output's opening, together with a key that only the reduction holds, must efficiently determine its nullifiers. If a view is invalid with probability at most $\delta$, and two views show a collision with probability at most $\kappa$, then the probability $p$ of inflating the supply by $g$ satisfies

```math
g\,p\le aV\left(N(2\varepsilon+\delta)+N^2(2\varepsilon+\kappa+\delta)\right).
```

One way to meet the condition on nullifiers puts an encryption of the nullifier key, a computed 1.6 kB, in each address and note. The public key is uniform, so in the real system nobody can decrypt, and switching it in the proof adds a Module-LWE advantage to $p$.

The loss is large. At $V=2^{51}$ and $N=2^{30}$, ruling out the creation of one unit needs the sum $2\varepsilon+\kappa+\delta$ to fall below about $`p\,2^{-111}/a`$. Theorem 28 removes the factor $V$ with encrypted counters for each bit of the values, under Module-LWE, if the modes also open paths in one tree over the whole history. At this $N$ the counters take a computed 47 kB for each transaction. A form for many blocks is open.

## What the frame misses

We have assumed that some party can see all the private values that a condition relates, as is the case in Tachyon, or else that the condition is a sum. The frame says nothing about other conditions on inputs that nobody sees together, nor about pruning, canonical 32-byte names, private evaluation of large relations, faults or small final proofs.

Two questions about the base stay open. Is there a rule that keeps the identity step and leaks nothing? And is there a useful bound on depth?

## Appendix A: known structure and further results

### The structure around the frame

The results numbered K1 to K8 are known in substance, and Appendix C gives their sources. We state them in one vocabulary.

A *joint proof* has components $R_i(x_i,p_i;w_i)$, each with a public statement $x_i$, a witness $w_i$ and a private *port* $p_i$, the value that it shares with the rest. It also has a *glue* predicate on the ports, a rule for who may learn which port, and a partial order on messages. A message must work for every value of whatever does not precede it. Glue is *covered* if one party may know all of its ports. A *touch* is one activation of a holder.

Formally, a release maps a statement and witness $(x,w)$ to a pair $(x',w')$ that hides $w$, in such a way that a witness for $x$ can be extracted from whoever has one for $x'$. Absorption is everything done afterward without the holder's secret: joining, adding, cutting, masking with a random instance, hiding a child's statement and making a final proof.

**A contribution verifies alone (Theorem K1).** Let a holder speak once, with keys unrelated to anyone else's, and let verification be public, with no state and no clock. Suppose that anyone can sample the other components and the earlier messages, so that the result depends on this one. To verify the message alone, sample the rest, absorb, and verify the result. So the message is a non-interactive proof with public ports, and zero knowledge for hard relations needs an oracle or a setup. In the same way, a device's approval of a spend is a signature, if it is needed even against a corrupt host. The four known ways around this each drop a hypothesis: a reusable correlated setup, further touches, key holders, or a clock.

**One free party per challenge (Theorem K2).** Suppose that $k$ answers under one mask reveal a seed-only holder's secret, and that others can resample a later, high-entropy message that enters its challenge. If the holder answers with probability $g$, then $4k/g$ resets recover the secret with probability at least about $g/4$. This is the reset attack of [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022). It is why FROST, by [Komlo and Goldberg](https://eprint.iacr.org/2020/852), keeps state, and why MuSig-DN, by [Nick, Ruffing, Seurin and Wuille](https://eprint.iacr.org/2020/1057), proves that its nonce was derived correctly.

**Hiding composes (Theorem K3).** Take one-touch releases that can be simulated efficiently, together with every oracle point that the released attempt asks. They stay hiding under any schedule of merges, cuts and replays, also against quantum queries, on four conditions. The prover's randomness is a PRF of the program, the parameters and its whole view, under a key independent of the witnesses. Every oracle point shows an unpredictable identifier. Inputs are validated, with a verdict that can be computed efficiently from public data. And no programmed hash occurs inside a circuit. Equal inputs give equal outputs, so a rerandomizer needs fresh randomness.

**One instruction suffices (Theorem K4, a sketch).** Imagine a trusted party with one instruction: given a low-degree curve through a step's witness and its children's points, return a random point on it. This is folding with a hidden challenge; a public one would need a secret salt. It realizes any covered glue, up to equality of whole inputs, at an error independent of depth. Given pairwise keys it also realizes sums, which leak the total of the honest ports. Each merge costs a new challenge, a base rule for absent children, and one link check and one provenance check per child. That is where our list comes from. The step map is fixed there, so weights do not appear.

**Where a commitment hides its key.** Each of the usual tools can be seen as a universal hash $\langle\Delta,w\rangle$, whose key $\Delta$ is hidden from the prover somewhere. Each hiding place costs something.

| Tool | Where the key hides | What it gives up |
| --- | --- | --- |
| Pedersen commitment | In exponents | Quantum security (Shor's algorithm) |
| Ajtai commitment | In a row planted by LWE, in the proof only | Totality, and the 32-byte size |
| Code and Merkle tree | In queries drawn after the commitment | Addition |
| Linear MAC, as in vector oblivious linear evaluation | With another party | Public checking |
| Homomorphic encryption | Under an encryption key | Unique strings |

**No commitment has everything (Theorem K5 and Lemma K6).** Let commitments be of fixed length, total, publicly computable and additive over polynomially many known generators. If strings are unique, then for any two messages a quantum algorithm either opens one commitment to both or tells their commitments apart. If strings are shorter than messages and form a commutative semigroup, it breaks binding. With no generators given, binding or hiding still falls for any commutative semigroup of such strings. Lemma K6 adds that a binding, additive, total, public commitment cannot be efficiently written as a linear image of a vector shorter than its message. Lattice commitments are not total, which is why a lattice node can use a commitment's digits as a short witness.

**Key holders must be trusted (Lemma K7).** A prover could encrypt its mask $\mu$ and its witness $w$ and leave, and a committee could open $\mu+cw$ later. Suppose that the committee determines both the challenge and the key, can rehearse a round, and must open anything posted. If it is corrupt, it rehearses, simulates a transcript of a hard statement at the challenge that it saw, and posts that. If the challenge stays the same, it has forged. If the challenge changes, it has two points on an honest prover's line, and so that prover's witness. This breaks privacy whenever the witness is hard to find.

**A circuit as one integer sum (Lemma K8).** Map an AND gate $(a,b,c)$ to the four bits $`(c,\,c+a,\,c+b,\,c+a+b+1)`$ modulo 2. Their weight is 1 if $c=ab$, and 3 otherwise. Errors only ever add weight, so those of different provers cannot cancel. A circuit is then satisfied exactly when one integer sum vanishes. The sum runs over a public string, which is uniform given the outputs, and a secret word of a fixed binary code, which does not depend on the witness. That word needs a certificate, and can be used once.

**What provenance costs in bytes.** With outside challenges and the multicollision assumption, the bytes kept per proof range from 48 for an estimated 58 bits (Theorem 33 with three challenges, under the conditions stated with its costs) to 128 for 107 bits (the cross-prover batcher), plus a share of the final proof. Both counts are for the proof system alone. Fewer challenges make the upload grow. [Proofs with one challenge](../short-proofs/single-challenge-proofs.md) take a measured 0.38 to 3.0 MB, without spend authority, and only the largest has a theorem behind its digest. A close variant of [a proof with no oracle at all](../zero-knowledge/oracle-free-lattice-nizk.md) takes 19 to 86 MB on a synthetic relation. Using no challenge at all, under linear-only encryption, is the route of [Bitansky et al.](https://eprint.iacr.org/2012/718), which [Ishai, Su and Wu](https://eprint.iacr.org/2021/977) follow with lattices. For arguments that replace the oracle with a keyed hash from LWE, see [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808), [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236), and [Paneth and Pass](https://eprint.iacr.org/2023/1394).

### More on extraction

**Symbols for Merkle-based merges (Theorem 9).** A Merkle commitment to a noisy codeword fixes a list of witnesses, where Theorem 8 wants just one. List decoding gets around this. With outside challenges, a 24-byte symbol per node and 512-bit Merkle paths checked in the circuit, all leaves can be extracted at a loss quadratic in the size of the tree. For a node of ten rounds, assuming that its first message fixes such a list, we compute 90 bits at 64 leaves and 84 at 4,096, with 672 bytes kept per merge and 368 per leaf.

**Symbols against quantum provers.** [The quantum bound for logged proof-carrying data](../quantum-proofs/logged-pcd-quantum-bound.md) extracts one leaf from a quantum prover, with an inner product as the symbol and commitments that decode to one word rather than a list. Its one proved instance that merges proofs has bodies of 2.4 GB.

**Limits and variants of hidden queries (Lemma 12 and Proposition 14).** Lemma 12 lets a short nonce, which is never sent, select the reduction's randomness. Proposition 14 shows why a few hidden reads are not enough. In a noise-free game with $k_i$ new reads before challenge $i$ and $L$ public rows at the end, catching one lie among $m$ entries with small error at every challenge needs $L\prod(k_i+1)\gtrsim m$.

### More on lattice folds

**Opening modulo a late ideal (Theorem 17).** A fraction of bounded height has no large prime in its denominator, so it can be reduced modulo any large prime. Hence the message $v$ of Theorem 16 also opens $M$ modulo any listed ideal whose primes have norm above $2^{130}$, provided that the ideal is named before $`\psi^{*}`$. A verifier outside the circuit needs no range check for this. Reading the entries as integers remains unsound.

**Soundness at twice the norm (Lemma 18).** The usual binding argument cross-multiplies two fractions. For output norm $B$ and challenges of operator norm $T$, it needs Module-SIS at norm $8TB$. Comparing two answers to the same challenge needs only $2B$, but leaves a list of candidate openings. To single one out, the verifier draws a linear map with collision probability near $2^{-562}$ after all the commitments, and the prover gives its value on every column. An interactive fold is then sound at norm $2B$, for claims read modulo $q$. Openings are not bound from one fold to the next. Under Fiat–Shamir the reduction keeps a third of the bits instead of half, and needs a collision probability near $2^{-665}$ (Theorem 3 of [the four-challenge merge](four-coin-merge-node.md)).

**Chained digits (Lemma 19).** Splitting each of $f$ children into two digits gives $2f$ columns. Writing $`z_i=\kappa s_i+s_{i+1}`$ lets neighbors share a digit, and gives $f+1$ columns with only one new commitment. At one setting, we compute that the merge of Theorem 16 sends 30 kB instead of 36, while its witnesses grow by 40%.

**Shorter challenges (Lemma 29 and Theorem 30).** In [the four-challenge merge](four-coin-merge-node.md) the norm claims already bound the real size of an extracted fraction. Its numerator is short, and its denominator is a difference of two challenges, with $\ell_1$ norm at most 72. So if it is not an integer, its residue modulo $q$ is large, about $q/72$ or more. This gap is known from the range proofs of [Couteau, Klooß, Lin and Reichle](https://eprint.iacr.org/2021/540) and of [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153). It is therefore enough to test integrality, which one Toeplitz bit string and two short layers do with error $2^{-132.7}$. At that merge's layout this [takes](../../code/short-proofs/release-absorb-proofs/part_c.out) 3.6 kbit of challenges, against 61.6 kbit for two layers of Lemma 1, and gives 3.5 times as many output values.

**Joint tails (Lemma 31).** When two random projections are stacked and come from one oracle call, it is enough that they rarely fail together. Two layers of 256 rows then lose a computed factor of 7.5 in squared norm at error $2^{-133}$, where separate bounds lose 24.

**A smaller norm bound for the padded node (Lemma 45).** For one interactive step, averaging over embeddings and capping the challenges cuts the Module-SIS norm bound threefold, if the security proof solves one exact SVP in dimension 64. We also sketch a reduction from decision Module-LWE, with a costlier extractor.

### More on challenges

**Further messages do not help (Theorem 21).** A seed-only holder might talk with the absorber for several rounds, hoping for an output that cannot be linked to its session. But whatever an extractor can do to the merged proof, a host can then do to the holder by resetting it, and so learn the witness. This holds for black-box extraction without a trapdoor, if the host can sample hard instances and can tell which queries belong to the merged proof's check.

**The conditions for sharing challenges (Theorem 22).** The device and the host answer common challenges with messages that do not read each other. The device's part can be simulated efficiently at every fixed challenge, and its masks and salts are a PRF of the request. No circuit contains the oracles, anyone who sees a request can test its validity, and no two accepted continuations follow one first request. Then the device's secret stays hidden under resets, up to equality of requests, and also against quantum queries. For one-message releases, Theorem 23 treats extraction beside simulated proofs.

**Summing under own challenges (Theorem 24).** The simplest merge would weight each input $x$ by its own challenge $G(x)$ and add. Let $G$ map onto $`\mathbb{F}_{p^D}`$, and let each input have a *defect* $\delta(x)$, zero if the input is valid, that the reduction can compute without the oracle. Fix a bound $n$. Finding at most $n$ distinct inputs with $\sum G(x_i)\delta(x_i)=0$ and some defect nonzero solves SIS modulo $p$. So the sum is sound under SIS, provided that $p$ is larger than the norm of that solution, and we compute that it needs field elements of over a kilobyte. In characteristic 2, a large enough batch can be forged by linear algebra.

**Carrying a false claim through a sum (Proposition 25 and Lemma 26).** The lattice version of that sum, which we define in Appendix B, can be forged. Over the integers, let a false claim open to $a/2$ with $a$ odd. A helper claim shifts its own opening by $1/2$, and rehashes until the two challenges add up to an even number, so that the halves cancel. A denominator $2^J$ is cleared a few bits per helper, so the costs add, much as in the ROS attack of [Benhamouda et al.](https://eprint.iacr.org/2020/945)

In general, take ring degree $d\ge 256$ and Gaussian challenges with $t$ rows, and let provers be free to shift some coordinates. The forger chooses $g$, the number of bits that a helper clears in each row, up to a limit set by the Gaussian's width. Then $dJ/g$ helpers, at $2^{gt}$ queries each, carry a lie that is confined to those coordinates, provided that they are fewer than the batch and fill under half of its bound on the squared norm. Here $J$ is about the gap in bits between the modulus and the batch's bound per entry. Lemma 26 bounds how much height can cancel under joint challenges with several rows. It covers one step. At error $2^{-\lambda}$ it does not rule out a loss of about $\lambda/(t-2)$ bits of height, so an argument that repeated it at every level would need a modulus that grows with depth.

**Few challenges from hashes (Theorem 33).** One Merkle root and three or four outside challenges give an oracle proof for repeated bit circuits, using [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md). It is knowledge sound round by round, and honest-verifier zero knowledge on challenges that pass a public test. The shapes that we cost differ from the theorem's: their soundness is sketched, with added checks, and their hiding is open. Take the multicollision assumption, and an absorber that keeps only the digests. With three challenges, we estimate that 48 bytes kept per proof would guarantee 58 bits, for an upload of 101 kB and 3.3 ms to absorb. With four, 64 bytes would guarantee 51 bits, for 83 kB and 2.6 ms. The share of the final proof is larger than those bytes, and spend authority remains heuristic.

## Appendix B: statements and proofs

This appendix states each result in full, with its proof or a link to it, its costs and its limits, and can be entered at any section. Unless a section says otherwise, $G$ and $h$ are random oracles, $Q$ bounds the oracle queries, and $q$ bounds the requests to a holder or is named as a modulus. Other notation is local to each result.

### The forking theorem: extraction along one path

Suppose that a verifier accepts a tree of merges whose challenges it derived itself, and that we want the witness at the bottom of one path. The final proof gives us the witness of the *top*, the highest node. From there the extractor works downward: it opens a node's columns by rerunning the attacker with one fold challenge changed, and assembles the child's witness from them. The forking theorem does the accounting once, from three conditions on a single node. Theorems 16, 17, 23 and 35 and Lemmas 19 and 36 apply it, and Theorem 8 is stated in its terms.

Reruns are cheap on average. If a query goes on to be used on the path with probability $\alpha$, then it takes $1/\alpha$ reruns to see it used again, but we need those reruns only with probability $\alpha$. So a column of the top costs about one rerun per query. Lower down, each successful rerun needs its own witness from the level above. Hence a level at which the child occupies $w$ columns multiplies the cost by about $1+w$.

There is one complication. The oracle sees only digests, so a rerun may come back with different messages under the same digest. The extractor therefore runs a *race*: it reruns until either the same messages return or $K$ others have appeared, in which case it holds a $(K+1)$-collision. This costs a factor $K$, paid once for the whole path. With collision-resistant digests, $K=1$.

Theorem 1 of [extraction from a tree of folds](release-then-fold-extraction.md) is a related form, and we follow its proof. Neither covers quantum queries.

#### Nodes

It helps to keep a lattice fold in mind. Its first message holds commitments $U_j=AW_j$, its last challenge is $(c_1,\ldots,c_r)$, and its output is the claim that a short $z$ has $Az=\sum c_jU_j$.

A key, made of matrices and hash keys, is sampled first, and every machine gets it without the randomness that sampled it. One search problem on the key is the *lattice problem*, and its answers are *solutions*. Fix $K\ge 1$. A finite table lists the *types* $\iota$ of nodes, and each type has:

- a level in $`\{1,\ldots,L\}`$;
- $R\ge 1$ rounds, with finite challenge sets $P_1,\ldots,P_R$ that carry fixed, samplable distributions;
- $r\ge 1$ columns, which are opened by reruns, and $r'\ge 0$ *read items*, which are read from a single witness. Together these are the *items*. Item $j$ has a *binding round* $b(j)\le R$, in which the prover commits to it;
- *slots* $i$, the places for its children, each with a set $J(i)$ of columns. These sets may overlap.

The last challenge consists of independent blocks $c_1,\ldots,c_r\in C$ and possibly one more block, and $`c_{-j}`$ is all of it but $c_j$. The set $C$ is partitioned into decidable *classes* of mass at most $\mu$, with one bound for all types. In a lattice fold, challenges from different classes have an invertible difference.

A node is a tuple $v=(\iota,x,d,m,\rho)$. It has a public input $x$ and, for each round $k$, a digest $d_k$, a visible message $m_k$ and a challenge $\rho_k\in P_k$. Its $k$-th *point*, *prefix* and *state* are

```math
y_k=(\iota,x,d_1,\ldots,d_k),\qquad\tau_k=(m_1,\ldots,m_k),\qquad\Sigma_k=(y_k,\tau_k,\rho_1,\ldots,\rho_{k-1}).
```

The oracle $G$ gives each round-$`k`$ point an independent challenge in $P_k$. An efficient, oracle-free predicate $`\mathrm{Hs}_k(y_k,\tau_k)`$ says that the messages match the digests. A *conflict* is a point with $K+1$ distinct matching prefixes.

A node's checks may read the challenges of lower nodes, and an attacker might ask for such a challenge only after it has begun the parent. To allow for this, the first state efficiently determines a finite set $N(\Sigma_1)$ of *named* points, all of lower level. A *context* $(g,\Lambda)$ consists of a challenge for each named point and a subset $\Lambda$ of those points, called *late*.

The table may also list types of level 0, which have only rounds and challenge sets. Their points may be named, but never lie on a path. The conditions, maxima and products below concern levels 1 to $L$.

#### The three conditions

A type has three more efficient, oracle-free predicates. $\mathrm{Vis}(v,g)$ says that the node's visible checks pass. $\mathrm{Out}(v;o)$ says that $o$ is an *opening*, a witness for the node's output, such as $z$. And $`\mathrm{In}_i(v,g,\Lambda;o')`$ says that $o'$ is a witness for slot $i$. A pair $(v,o)$ is *valid under* $g$ if all the $`\mathrm{Hs}_k`$, $\mathrm{Vis}(v,g)$ and $\mathrm{Out}(v;o)$ hold, and *valid* if it is so under some $g$. Two nodes are $j$-*neighbors* if they differ only in $c_j$, and the two values lie in different classes.

A *view* $W_j$ is a value that the extractor finds for item $j$, such as the fraction $`(z-z')/(c_j-c'_j)`$. It comes with a certificate, such as the numerator and denominator, and a predicate says when it is certified under a state $`\Sigma_{b(j)}`$.

There are four algorithms, Read, Open, Bind and Up. Only Bind reads certificates, and only Bind may use randomness. $`\mathrm{Up}_i`$ assembles a child's witness. It takes $v,g,\Lambda$ and views of the read items and of the columns in $J(i)$, and returns either $\bot$ or an $o'$ with $`\mathrm{In}_i(v,g,\Lambda;o')`$. We ask that the following hold for every key.

- **Open.** For a valid $(v,o)$ and a read item $j$, $`\mathrm{Read}_j(v,o)`$ is a view certified under $`\Sigma_{b(j)}(v)`$. For valid pairs $(v,o)$ and $(v',o')$ on $j$-neighbors, $`\mathrm{Open}_j(v,o,v',o')`$ is a solution or a view certified under $`\Sigma_{b(j)}(v)`$. Views of all the items, obtained in these two ways from one pair $(v,o)$, form an *opening family* of that pair.
- **Bind.** Two different views of one item, certified under one state, are a *break*. From a break, Bind computes a solution in time $t_0$.
- **Bad challenges.** Up fails only after an unlucky challenge. Precisely, there are sets $`\mathrm{Bad}_1(\Sigma_1,\Lambda,g|_{N\setminus\Lambda},(W_j)_{b(j)=1})`$ of values of the pair $`(\rho_1,g|_{\Lambda})`$, and sets $`\mathrm{Bad}_k(\Sigma_k,\Lambda,g,(W_j)_{b(j)\le k})\subseteq P_k`$ for $k\ge 2$. They need not be decidable. At every argument $`\mathrm{Bad}_k`$ has mass at most $\varepsilon_k$, under the product distribution when $k=1$. Let $(v,o)$ be valid under $g$, let $(W_j)$ be an opening family of it, and let $\Lambda$ be any set of named points. If $`\mathrm{Up}_i(v,g,\Lambda,(W_j))=\bot`$ for some slot $i$, then $`(\rho_1,g|_{\Lambda})\in\mathrm{Bad}_1`$, or $`\rho_k\in\mathrm{Bad}_k`$ for some $k\ge 2$.

#### Runs and the theorem

A *run* is one execution of a classical machine that has access to $G$ and to no other external oracle. The machine simulates the attacker, the honest parties, the verifier, and the final proof's own oracle and straight-line extractor. It also tests an efficiently decidable event $S$, on which we want to extract. A wrapper answers repeated calls from a table, and asks $`y_1,\ldots,y_{k-1}`$ before $y_k$; its queries count as asked. There is no grinding.

A run ends with nothing or, only on $S$, with a *path*. This consists of nodes $p_1,\ldots,p_n$ of strictly falling level, slots $i_1,\ldots,i_n$, and an $o_S$ with $\mathrm{Out}(p_1;o_S)$, such that:

- the run has asked all the points and named points of each $p_t$, and $\rho_k=G(y_k)$;
- all the $`\mathrm{Hs}_k`$ and $\mathrm{Vis}$ hold at $p_t$ in its context, where $g$ is $G$ on its named points, and $\Lambda$ holds those first asked after $y_1(p_t)$;
- for $`t<n`$, every $o'$ that meets $`\mathrm{In}_{i_t}`$ at $p_t$ in its context also meets $`\mathrm{Out}(p_{t+1};o')`$. This is the *link* condition.

Let $\kappa_S$ be the probability that $S$ holds and no path is named. It is the final proof's extraction error, or 0 if $o_S$ and all the messages are in hand.

Let $`Q_{\iota}`$ be the expected number of calls to $G$ at points of type $\iota$, let $Q_l$ be its sum over the types of level $l$, and let $\sum_lQ_l\le Q$. Let $T$ be a strict bound on the time of one run, sampling and replay included. It also covers $K$ comparisons of prefixes and, for each item or slot of each path node, one evaluation of Read, Open and Up, one class test and one comparison of views. Assume that strict time $t$ finds a solution or a conflict with probability at most $t/W$.

Finally, let $r_l$ and $w_l$ be the largest $r$ and $|J(i)|$ at level $l$, both taken to be at least 1, and let $\bar{r},\bar{r}',\bar{R}$ be maxima over all types. Put $`\varepsilon^{*}=\max_{\iota}\sum_k\varepsilon_k`$, and

```math
u_l=\prod_{1\le l'<l}(1+w_{l'}),\qquad\Phi=\max_lr_lu_l,\qquad f=K\big((4\bar{r}+2\bar{r}')\Phi+5\bar{r}+\bar{r}'+\bar{R}\big).
```

**Theorem (forking, one path).** Let every type meet the three conditions.

(a) There is an extractor that makes one run, the *base run*, and at most $K\Phi Q$ further runs in expectation. Say that it fails if $S$ holds and it does not output, for every $t\le n$, a value that meets $`\mathrm{In}_{i_t}`$ at $p_t$ in the base run's context. It fails with probability at most

```math
\kappa_S+KQ(\varepsilon^{*}+2\bar{r}\mu)+\frac{T+t_0}{W}+2\sqrt{\frac{fQT}{W}}.
```

The last two terms bound the success of one reduction, of expected time $(1+fQ)T+t_0$. Outside an event of the displayed probability, the views are also fixed in advance. That is, a view of item $j$ that the extractor uses at a node $p$ of the base path equals a value fixed by the run up to the query $`y_{b(j)}(p)`$, the prefix $`\tau_{b(j)}(p)`$, and randomness independent of the base run. That prefix is one of at most $K$ values fixed by the same part of the run and the same randomness.

(b) If $i_t$ is a function of $y_1(p_t)$, then $\Phi$ may be replaced by $\max_lw_lu_l$, which is less than $\prod_l(1+w_l)$.

(c) Let $\nu$ rules each name a path on one run, all or none of them at once, and let $T$ count them all. Then the bounds hold for all the paths together, with the further runs, the second term and $f$ multiplied by $\nu$.

(d) If no type names a point, then (a) to (c) still hold when all challenges off the path are strings chosen by the machine, and all the points of each node carry one bit chosen by it.

The product $QT$ is what halves the bits: at $Q=T$, the last term is useless beyond $T\approx\sqrt{W/f}$. And since $f$ grows by a factor of about $1+w$ per level, each level costs about $\frac{1}{2}\log_2(1+w)$ bits more.

Part (c) reaches every slot of a tree under one top. If nodes have at most $\sigma$ slots, take one rule for each sequence $(i_L,\ldots,i_1)$. At a node of level $l$ the rule names slot $i_l$, or the first slot if there is no such slot, and it goes on while that slot holds a node. Parts (b) and (c) then apply with $\nu=\sigma^L$.

An implementation expands its matrices from a public seed. A run can simulate that hash as an oracle of its own, and set its values at the seed's inputs to bits sampled to match the key. This costs nothing if the seed is fixed before the game and no predicate or circuit computes that hash. If the attacker may choose among $M$ seeds, and every oracle point shows the seed, the theorem applies to each seed and the bounds add. The third term then grows by a factor $M$, and the last by at most $\sqrt{M}$.

An implementation also maps hash bits to challenges. The theorem covers this, with the bit strings as the sets $P_k$, if each block of the last challenge is made from bits of its own. Suppose that $\mu$ and the $\varepsilon_k$ are computed for an ideal distribution. If each challenge is within statistical distance $\xi$ of it, the bound gains at most $KQ\xi$ for each round and named point of a type, and twice that for each column. So $\xi=2^{-64}$ voids it at $Q=2^{64}$. If no challenge is more than $1+\xi$ times as likely as in the ideal, the errors grow only by powers of that factor, which is how Theorem 16 treats its sampler.

#### Proof of the forking theorem

We use Lemmas 1 (race) and 2 (truncation) of [extraction from a tree of folds](release-then-fold-extraction.md). In the race lemma, trials are independent and identically distributed, and each shows nothing or a value $\tau$ with a bit. The race for $\tau$ reads trials until one shows $(\tau,1)$, when it ends *own*, or until $K$ other values have been shown, when it ends *crowded*. At most $K$ races end own on one sequence of trials, and parts (b) and (c) of the lemma turn this into bounds on errors.

Parts (a) and (d) bound the cost. Let each race be entered independently of the trials, with at most the probability that a trial shows its $(\tau,1)$. Then all the races together read at most $K$ trials in expectation. And if each race does some work only on the trials that show its own value, the expected total is no more than that of doing the work on one trial.

*Proof.* Randomness is drawn lazily, so a run is a branch of a finite probability tree whose first branching is the key. A *fork point* $s$ of kind $(\iota,k)$ is a vertex at which a fresh round-$`k`$ point $y(s)$ of type $\iota$ has been asked and not yet answered. A call causes at most one fresh query per round, so $`\sum_s\Pr[s]\le Q_{\iota}`$ for each kind.

A path node $p$ has fork points $s_1(p),\ldots,s_R(p)$, in this order, and we call these *used*. The levels on a path differ, so a used $s$ has one node $p(s)$ and one prefix $\tau(s)$. The *flag* $\phi_j(p)$ is 1 if column $j$ lies in $J(i)$ for the slot $i$ that the path names at $p$, and 0 otherwise.

**Procedures.** The first four do the extraction. Conf checks that a view was fixed at its binding round, and Pin checks that a prefix is one of few. Each is evaluated at most once per run and argument. A trial computes its bit only when it shows the value raced for, and a race that ends crowded records its values.

- $\mathrm{Get}$ finds a node's opening: $\mathrm{Get}(p_1)=o_S$, and $`\mathrm{Get}(p_{t+1})=\mathrm{Lift}(p_t)`$.
- $\mathrm{Lift}(p_t)$ returns $\bot$ if $\mathrm{Get}(p_t)$ does, or if $\mathrm{View}(p_t,j)$ does for some $j\in J(i_t)$. Otherwise it returns $`\mathrm{Up}_{i_t}`$ of these views and those of the read items, in the run's context.
- $\mathrm{View}(p,j)$ returns $\bot$ if $o=\mathrm{Get}(p)$ is $\bot$. Otherwise it returns $`\mathrm{Read}_j(p,o)`$ for a read item, and $\mathrm{Loop}(p,j)$ for a column.
- $\mathrm{Loop}(p,j)$ races for $\tau_R(p)$ at $s=s_R(p)$. A trial keeps $s$ and $`c_{-j}`$, and draws $`c'_j`$ and all later randomness afresh. It shows its $\tau(s)$ if $s$ is used with the caller's value of $\phi_j$, with bit 1 if its $\mathrm{Get}(p(s))\ne\bot$. The loop returns $\bot$ if the race ends crowded, or ends own with $`c'_j`$ in the class of $c_j$. Otherwise it applies $`\mathrm{Open}_j`$, and either returns the view, or records the solution and returns $\bot$.
- $\mathrm{Conf}(p,j)$ is entered if $\mathrm{View}(p,j)\ne\bot$, and races for $`\tau_{b(j)}(p)`$ at $`s=s_{b(j)}(p)`$. A trial continues from $s$ with fresh randomness. It shows its $\tau(s)$ if $s$ is used, with bit 1 if its $\mathrm{View}(p(s),j)\ne\bot$, and that view is its *outcome*. If the race ends own and the outcome differs from the caller's view, the pair is recorded.
- $\mathrm{Pin}(p,k)$ races for $\tau_k(p)$ at $s=s_k(p)$. A trial continues from $s$, and shows $(\tau(s),1)$ if $s$ is used.

The extractor evaluates $\mathrm{Lift}(p_n)$ in the base run, and outputs every $\mathrm{Lift}(p_t)$. The reduction $\mathcal{B}$ evaluates every View, Conf and Pin of the base path. It outputs the first thing that it recorded, after applying Bind if that is a break.

**Whatever is recorded is a win.** By the link condition and the definition of Up, $\mathrm{Get}(p)=o\ne\bot$ implies $\mathrm{Out}(p;o)$, so $(p,o)$ is valid under its run's context. A trial at a round-$`k`$ fork point has the caller's point and earlier challenges, which were drawn before the fork. If it shows the caller's prefix, it therefore has the caller's state $\Sigma_k$. So a loop that ends own in a different class holds a $j$-neighbor, the returned views form an opening family, and a pair recorded by Conf is a break. All the values shown at $s$ match $y(s)$, so a crowded race records a conflict.

**The race lemma applies.** We need the caller of a race to look like one of its trials, even though both contain nested races. So we draw all trials in advance, as decorations of a run. An $(L+1)$-*decorated* run is just a run. An $l$-decorated run is an $(l+1)$-decorated run together with a sequence for every last-round fork point $s$ of level $l$, column $j$ and value $`c_{-j}`$. The loop at that index reads this sequence, which consists of $(l+1)$-decorated runs conditioned on $`(s,c_{-j})`$, all independent.

At level $l$, Get is a function of the $(l+1)$-decorated run, because parents have higher levels, and View is a function of the $l$-decorated run. The base run is 1-decorated. It has further independent sequences, of $l$-decorated runs at every $(s,j)$ for Conf, and of plain runs at every $s$ for Pin.

Now fix the index of a race. The calling run, decorated as far as a trial is, has the distribution of one trial and is independent of the sequence. And the race for $\tau$ is entered only if the caller, read as a trial, shows $(\tau,1)$. So the race lemma applies, for loops to each value of the flag separately.

**Time.** The cost of a call is its number of trials, nested ones included, with nothing stored beforehand. The cost of a loop leaves out the caller's own Get. Let $O_l$ and $A_l$ be the expected costs of Get and Lift at the path node of level $l$, counted as 0 if there is none.

Fix a type, a column and a value of the flag, and sum parts (a) and (d) of the race lemma over $`(s,c_{-j})`$. These loops cost at most $`KQ_{\iota}`$, plus the expected cost of $\mathrm{Get}(p)$ on the event that a path node $p$ has that type and flag. Lift makes one Get and the loops of flag 1, of which a node has at most $w_l$. (Only one slot per node is lifted, so overlaps of the $J(i)$ play no part.) Hence

```math
A_l\le(1+w_l)O_l+Kr_lQ_l.
```

A path may skip levels, so split $`A_l=\sum_{h<l}A_{l,h}`$ by the level $h$ of the next path node, with $h=0$ if there is none. Then $`O_h=\sum_{l>h}A_{l,h}`$ for $h\ge 1$, all terms are finite by downward induction, and $`O_0:=\sum_lA_{l,0}`$ is the extractor's cost. For $h\ge 0$,

```math
\sum_{l>h}u_lA_l\le\sum_{l>h}u_{l+1}O_l+K\Phi Q\le\sum_{l'>l>h}u_{l'}A_{l',l}+K\Phi Q.
```

Every term of the last sum also occurs on the left. Canceling leaves $`u_{h+1}O_h\le\sum_{l>h}u_lA_{l,h}\le K\Phi Q`$. So $O_0\le K\Phi Q$, and also $`\sum_{h\ge 1}O_h\le K\Phi Q`$, since $`u_{h+1}\ge 2^h`$.

In $\mathcal{B}$, at level $l$, the views of one column cost at most $2O_l+2KQ_l$ over both flags, and those of one read item cost $O_l$. By the same two parts of the race lemma, each Conf costs $KQ_l$ plus the cost of its item's views again, and each Pin costs $KQ_l$. The total is at most $fQ$ trials, each of time $T$ apart from its nested trials. By the truncation lemma, with $T+t_0$ as the strict part of the time, the last two terms bound the probability that $\mathcal{B}$ records anything.

**Error.** Two unlucky events remain. The first is that a loop of the base run ends own in the class of $c_j$. Given $`(s,c_{-j})`$ and a flag, the loop is entered with $c_j$ in a given class with probability at most $\mu$. So part (c) of the race lemma bounds this event by $2\bar{r}\mu KQ$.

The second is a bad challenge. The base run's views are found after its challenges, so we use views from the Conf sequences in their place. Let $W'(s,j,\tau)$ be the outcome of the first trial that shows $(\tau,1)$ in the Conf sequence at $(s,j)$. For $s$ of round $k$, let $s_1,\ldots,s_k=s$ be the fork points of the initial parts of $y(s)$. Let $`E_{s,\tau}`$ be the event that $s$ is used with $\tau(s)=\tau$, that all the views $`W'(s_{b(j)},j,\tau_{b(j)})`$ with $b(j)\le k$ exist, and that the round-$`k`$ challenge lies in $`\mathrm{Bad}_k`$ at these views and the run's context.

Condition on $s$ and on all the Conf sequences, and fix $\tau$. This fixes $\Sigma_k$, the named points, $\Lambda$, the views, and the challenges of named points asked before $s$. The other named points differ from $y(s)$ by their level. So their entries in the table of $G$, and $\rho_k$, are independent and have their own distributions. For $k=1$ these points are $\Lambda$, and the pair $`(\rho_1,g|_{\Lambda})`$ has the product distribution. For $k\ge 2$, condition on them too. Either way, $`\Pr[E_{s,\tau}\mid s]\le\varepsilon_k`$.

Call the run *marked* if some $`E_{s,\tau}`$ holds and Pin at $s$ ends own. The event $`E_{s,\tau}`$ is independent of the Pin sequence at $s$. So by part (b) of the race lemma, the run is marked with probability at most $`\sum_{\iota}Q_{\iota}K\sum_k\varepsilon_k\le KQ\varepsilon^{*}`$.

**Conclusion.** Suppose that a path is named, nothing is recorded, and the first unlucky event does not occur. Then every race of the base run ends own. Whenever $\mathrm{Get}(p)\ne\bot$, all the items of $p$ return views, and each equals the outcome $`W'(s_{b(j)}(p),j,\tau_{b(j)}(p))`$ of its Conf. Pin ends own, which it can do for at most $K$ prefixes on one sequence. This gives the claim about views and prefixes. If some Lift fails, take the first, at $p=p_t$. There $\mathrm{Get}(p)\ne\bot$, and $`\mathrm{Up}_{i_t}=\bot`$ on an opening family. So some challenge of $p$ is bad at the views $W'$, and the run is marked. This proves (a).

For (b), the slot is fixed at each last-round fork point, so at most $w_l$ columns can have flag 1 there, and $r_l$ becomes $w_l$ in the bound on $A_l$. For (c), run the $\nu$ extractors and reductions on one base run with independent sequences, add their costs and errors, and call Bind once. For (d), note that without named points, $G$ constrains a run only at the points of its path. Put the bit into the type, which changes no constant. ∎

#### Chained states

An implementation would rather hash a short running state than a whole point in every round. This costs only a birthday term.

Let challenges come from a random oracle $G'$ on typed inputs. The running states are $st_0=G'(0,\iota,x)$ and $`st_k=G'(1,st_{k-1},d_k)`$, of $\lambda$ bits each. The challenge $\rho_k$ is made of independent blocks $G'(2,\iota,k,j,st_k)$, each $c_j$ from blocks of its own. Besides $x$, the predicates, algorithms and bad sets may read a string $\gamma(x)$ that is computed from $(\iota,x)$ by calls of kinds 1 and 2. For example, $\gamma(x)$ may list the challenges of children whose states and digests stand in $x$. A wrapper computes $\gamma(x)$ before each call $(0,\iota,x)$, and a run computes all the states and challenges of its path nodes.

**Lemma (chained states).** Let no type name a point, and let the three conditions hold with $(x,\gamma)$ in place of $x$, for every string $\gamma$. Let $Q$ strictly bound all calls to $G'$, the wrapper's included, and let $T$ be the time of the machine in the proof. Then parts (a) to (c) of the forking theorem hold, with $Q^2/2^{\lambda}$ added once to the error.

*Proof.* We simulate $G'$ from $G$, as in Lemma 7 of [extraction from a tree of folds](release-then-fold-extraction.md), by labeling each state with the point that it stands for. Repeated calls are answered from a table, and every run opens with the calls that make any fixed instances for base cases. Fresh calls are answered as follows.

- A call $(0,\iota,x)$ returns a uniform state labeled $y_0=(\iota,(x,\gamma(x)))$, where $\gamma(x)$ is already fixed.
- A call $(1,st,d)$ returns a uniform state. If $st$ is labeled $`y_{k-1}`$ with $k\le R$, then the new state is labeled $`y_k=(y_{k-1},d)`$, and $G(y_k)$ is asked.
- A call $(2,\iota,k,j,st)$ returns block $j$ of $G(y_k)$ if $st$ is labeled by a round-$`k`$ point $y_k$ of type $\iota$. Otherwise it returns a fresh value with the same distribution.

Halt, naming no path, when a returned state equals one that an earlier call returned, or that this or an earlier call took as its argument. The $i$-th call meets at most $2i-1$ such states, so a halt has probability at most $`\sum_{i\le Q}(2i-1)/2^{\lambda}=Q^2/2^{\lambda}`$.

Until a halt, each state has at most one label, each label is given once, and a state is labeled before any call takes it as an argument, or never. So all fresh answers are independent with the right distributions, and the challenges computed for a path node are the $G(y_k)$. The halting machine is thus a run with public inputs $(x,\gamma(x))$ and at most $Q$ calls to $G$. It agrees with the real run unless it halts, and the halt adds to $\kappa_S$. ∎

#### How the later results fit

Each entry uses the terms of the result that it names.

**Theorem 8** replaces the nested Get by a decoder, and has its own hypotheses on decoding and lifting. Its children may keep their messages inside the body, whereas the factor $K$ covers only visible messages. Messages in the body become read items, with $m_k=d_k$ and $K=1$, and two preimages of one digest must then give a solution. That is Corollary (messages inside the body), under Theorem 8.

**Theorems 16 and 17** have two rounds and collision-resistant digests, so $K=1$. The named points are the children's seeds, and the proof of Theorem 16 checks the three conditions.

**Lemma 19** lets children share columns, with $`J(i)=\{i,i+1\}`$ and $`W^i=\kappa W_i+W_{i+1}`$. The checks, the bound on the norm among them, read $`v^i=\kappa v_i+v_{i+1}`$, where the $v_j$ are the columns' values. The proof of Theorem 16 carries over, since it uses only these checks and that $W^i$ is a function of the views, with denominator prime to $q$, $AW^i=U_i$ for child $i$'s commitment $U_i$, and $`W^i\psi^{*}=v^i`$. Lemma 18 replaces binding by a table of answers, and lies outside the forking theorem.

**Theorem 23** asks for local extraction. Part (d) gives it with no loss, for types that name no point and read their children's challenges as strings in the first state. Lemma (locality with named points), after Theorem 23, treats named points.

**Theorem 35** is proved together with its fit, in its own section. **Lemma 36** adds only inserted rounds in the sense of that section, which bind no item, so the same proof gives its fit.

### The multicollision level: what a short digest is worth

Our reductions take time about $QT$. At $Q=T=2^{64}$ that reaches the birthday bound of a 256-bit digest, so collision resistance can take them no further. A race lets them rely instead on the difficulty of finding $k=K+1$ inputs with one digest, which for a random function is far greater. Several of our bit counts assume that the real hash does as well.

Here $h$ is the concrete hash that makes the digests of rounds, with tagged, injectively encoded inputs and a capacity or chaining value of 512 bits. Write $`h_{\sigma}`$ for its first $\sigma$ output bits. One call of its permutation or compression function takes at least one unit of time.

**Assumption (multicollision level).** Let a result use the pair $(\sigma,k)$, with $k\ge 3$. Take any classical algorithm that its proof builds from an explicit attacker, repeat it, and stop it at strict time $t$, the evaluation of its outputs included. It outputs $k$ distinct inputs with one value of $`h_{\sigma}`$ with probability at most

```math
\binom{t}{k}2^{-\sigma(k-1)}+\frac{t^2}{2^{513}}.
```

The first term is the bound for a random function. By the proof of Lemma 1 of [aggregation with encrypted witnesses](registered-escrow-leaves.md), expected time $t$ then succeeds with probability at most $t/W_k$, where $W_k=\frac{k}{2e}2^{(\sigma(k-1)-2)/k}$, provided that this is below $2^{254}$. At $\sigma=256$ [it is](../../code/recursion/release-then-absorb/symbol_bits.py) $2^{235.6}$ for $k=12$ and $2^{241.4}$ for $k=16$, against about $2^{127}$ for plain collisions. Section J of [aggregation with outside challenges](native-challenge-aggregation.md) and Section G of [the cross-prover batcher](cross-prover-batching.md) use the first term alone, and come out $1/k$ of a bit higher.

For TurboSHAKE256, the assumption follows from applying Claim 1 of [Bertoni et al.](https://eprint.iacr.org/2023/342) to this game. Collision resistance of the untruncated output cannot replace it, as that Section G shows.

The cross-prover batcher's 107 bits rest on it, at $\sigma=256$ with $k=16$. So do the higher counts under Theorem 41 and Proposition 42, at the same $\sigma$ with $k=12$, and the counts of Theorem 33, at its own digest widths with $3\le k\le 10$.

The assumption has no quantum form at these levels. [Liu and Zhandry](https://eprint.iacr.org/2018/1096) show that for constant $k$, order $2^{\frac{\sigma}{2}(1-\frac{1}{2^k-1})}$ quantum queries find $k$ inputs with one value. That is about $2^{128}$ at $\sigma=256$, for $k=12$ and for $k=16$. So a quantum version of a reduction that takes time about $QT$ could guarantee at most about $\sigma/4$ bits, or 64 with such digests.

### Lemma 1: a shortness test for any vector

With one layer of weights, two passing choices bound an entry at once. With several, an outer weight multiplies a long polynomial, and dividing by a difference of weights can double the bound at each of its coefficients. The proof avoids that loss by putting off every division until it is back at the original entry. It pays with a union bound over the differences, which is why inner layers need more terms.

Let $Z$ be an abelian group with a symmetric, subadditive *size* $|\cdot|$, such as $`\mathbb{Z}_q^t`$ with the centered sup norm. The size of a polynomial in $Z[T]$ is that of its largest coefficient. Fix entries $s_i\in Z[T]$ of degree below $m_0$, indexed by $`i=(i_1,\ldots,i_{\mu})`$. Then draw weights $`a_{l,i}=\sum_{t<D_l}\pm\mathrm{bit}_t\,T^t`$, with independent uniform bits, and any signs that are independent of the bits. The output of the test is

```math
y=\sum_ia_{1,i_1}\cdots a_{\mu,i_{\mu}}s_i.
```

**Lemma 1 (shortness for any vector).** Let $\kappa$ be the sum of the first $\lceil m_0/2\rceil$ coefficients of the series $((1-T)/(1-2T))^{\mu}$, so that $\kappa=1$ for scalar entries ($m_0=1$). Let $p_0=0$ and $`p_l=2^{-D_l}+\frac{1}{2}(3/2)^{D_l}p_{l-1}`$. If some entry has $`|s_{i^{*}}|>2^{\mu}\kappa\eta`$, then $`\Pr[|y|\le\eta]\le p_{\mu}`$.

This is Theorem 1(a) of [the four-challenge merge](four-coin-merge-node.md), which has the proof. A difference of two values of a weight is *ternary*, with coefficients in $`\{-1,0,1\}`$, and the series above bounds the inverse of a product of $\mu$ such differences, coefficient by coefficient.

The *slack* is the factor $2^{\mu}\kappa$. With two layers it is 4 for scalars and 80 at $m_0=8$, and $(D_1,D_2)=(213,134)$ gives $p_2\approx 2^{-133.6}$. Each layer is about 1.6 times as long as the one outside it, so three layers take 337, 213 and 134 terms. Theorem 1(b) there shortens the inner of two layers, at the price of more slack. For completeness, take the signs to be the product of a random sign per weight and a random sign vector per layer. Integer entries then give $`\mathbb{E}|y|_2^2=|s|_2^2\prod_l(D_l/2)`$, by Lemma 2 there.

### Lemma 2 and Theorem 3: the open node

The open node absorbs committed vectors and proves their exact norms. For that it needs only a coarse bound on each entry, enough to keep a sum of squares from wrapping around a large prime $p$. So it can afford a test with a great deal of slack.

#### The strided test

This test does divide at each layer. It limits the doublings by spacing out the terms of the weights, which splits an entry into several shorter runs. A weight of *stride* $g$ is $`\zeta=\sum_{j<D}\mathrm{bit}_j\,T^{jg}`$, with uniform bits. Weights are independent, and sizes are centered modulo $p$.

**Lemma 2 (strided test).** (a) Fix polynomials $`u_t\in\mathbb{F}_p[T]`$ of degree below $m$, take weights $\zeta_t$ of stride $g$, and let the integer $h$ satisfy $2hg\ge m$. If some $`|u_t|_{\infty}>2^hY`$, then $`|\sum\zeta_tu_t|_{\infty}\le Y`$ with probability at most $2^{-D}$.

(b) Index a fixed vector $s$ over $`\mathbb{F}_p`$ by triples $i=(t_1,t_2,t_3)$, and put $`\psi_i=\zeta_{1,t_1}\zeta_{2,t_2}\zeta_{3,t_3}`$, with $D=134$ and strides 1, 2 and 6. If some $|s_i|>2^{69}Y$, then $`|\sum\psi_is_i|_{\infty}\le Y`$ with probability at most $3/2^D$.

*Proof.* (a) Take a large $u_t$, and fix the other weights. Two passing values of $\zeta_t$ would give $\delta(T^g)u_t=e$, where $`|e|_{\infty}\le 2Y`$ and $\delta\ne 0$ is ternary, so that its end coefficients are $\pm 1$. The equation splits by the residue of the exponent modulo $g$, and each class holds at most $2h$ coefficients $x_0,x_1,\ldots$ of $u_t$. Solve for half of them upward, which gives $`|x_j|\le 2Y+\sum_{i<j}|x_i|\le 2^{j+1}Y`$ for $`j<h`$, and for the other half downward. This contradicts the hypothesis, so at most one value passes.

(b) Follow the large entry through the three layers, applying (a) with $m=1,134,400$ and $h=1,34,34$. ∎

On scalars, Lemma 1 is the stronger test, except in challenge bits.

| Three layers, scalar entries | Bits in one weight from each layer | Output coefficients | Slack |
| --- | --- | --- | --- |
| Lemma 1 | 684 | 682 | 8 |
| Lemma 2(b) | 402 | 1,198 | $2^{69}$ |

Strides win on long entries. At $m_0=256$, Lemma 1 has $\kappa>2^{128}$ from two layers on, where two strided layers give the plain node a slack of $2^{77}$, as its section shows.

#### The node

We compile an *ideal protocol*, which reduces one efficiently decidable relation to another. Its prover sends scalars, and oracles for vectors of length $m$ over $`\mathbb{F}_p`$. Its verifier outputs $E$ linear claims, with succinct multilinear weights, and combinations of oracles with field coefficients. Its error $\varepsilon$ holds against unbounded provers.

A field coefficient would make a committed vector long, so it must never scale a commitment. Instead, a combination that is carried forward is committed afresh after the last challenge, and is compared with its definition at a random point. This costs one round, and $(m-1)/p$ in the error.

Let $`R_p=\mathbb{F}_p[X]/(X^d+1)`$. A column consists of $n$ ring elements, its *rows*, and so of $N=nd$ coefficients, and $|\cdot|$ is their Euclidean norm. The key $A\in R_p^{\kappa\times n}$ is uniform. One key, one $n$ and one norm bound $\beta_z$ serve the whole system. What the node absorbs and outputs is an *accumulator* $(U,r,V;z)$, a short committed vector with one claim on its multilinear extension:

```math
|z|\le\beta_z,\qquad Az=U,\qquad\sum_i\mathrm{eq}(r,i)z_i=V.
```

Differences of fold challenges have operator norm at most $2\Theta$. For every $c$, the difference $c-c'$ is a non-unit, zero included, with probability at most $\mu$ over $c'$. A *loose opening* of $U$ is a pair with $A\bar{z}=\bar{c}U$, where $|\bar{z}|\le 2\beta_z$ and $\bar{c}$ is 1 or a difference that is a unit. Two loose openings either give the same $\bar{z}/\bar{c}$, or cross-multiply to a kernel vector of norm at most $8\Theta\beta_z$.

An oracle is committed as byte digits, under a fixed layout, and equal commitments count as one column. Its *content* is what the digits $\bar{z}/\bar{c}$ of a loose opening recompose to modulo $p$. The node's input and output relations both say that the accumulators are valid and that the ideal relation holds on the contents.

The node runs beside the ideal protocol. That protocol's input commitments count as columns of the first round, and each is either folded or passed on with no claim about it. To absorb $a$ accumulators:

1. For each absorbed $z$, the prover sends commitments $D_0,D_1$ to its low and high bytes, and its squared norm $\nu$. The verifier checks that $D_0+256D_1=U$ and $0\le\nu\le\beta_z^2$, and then draws the weights $\psi$ of Lemma 2(b).
2. The prover commits to the test's output $y=\sum\psi z$. One test covers the concatenation of all the absorbed $z$. Each coefficient of $y$ takes 23 base-4 digits, offset so that they enforce $`|y|_{\infty}\le Y=2^{45}`$.
3. One sumcheck over the rows batches the ranges of those digits, the ideal claims, each old evaluation $V$, the equation $y=\sum\psi z$ at a random point, and each norm claim $\sum z^2=\nu$.
4. The prover sends the value $V_j$ of each of the $k$ columns at the sumcheck's final point. The verifier draws short $c_j$, and the fold is the new accumulator.

**Theorem 3 (open node).** If $`N\cdot 2^{228}<p`$ and $`\beta_z^2<p`$, then the interactive node is a reduction of knowledge. Its extractor makes $k+1$ expected runs, and its error is at most

```math
\varepsilon+3/2^D+k\mu+\frac{O(m+\log_2 n+dk+D+E)}{p}+\mathrm{Adv}_{\mathrm{MSIS}}(8\Theta\beta_z),
```

where the Module-SIS reduction makes $(\rho+1)(k+1)$ expected runs for $\rho$ rounds.

This is Theorem 6 of [folding polynomial oracles](polynomial-oracle-folding.md), for children of the node's own size and 23 digits per coefficient of $y$. The proof there opens each column by redrawing its $c_j$ alone. It then shows that the openings were fixed in time, by rerunning from the state after each message and comparing. For openings fixed in time, Lemma 2(b) bounds the entries of $z$ by $2^{69}Y=2^{114}$. The sum of their squares is then below $p$, so the norm claim holds over $\mathbb{Z}$.

The node is complete only under further conditions.

- The digits are canonical, and each absorbed $z$ has $`|z|_{\infty}<2^{15}`$.
- The test's output fits: $`2993\,a\sqrt{N}\beta_z<Y`$, since a coefficient of $\psi$ is at most 2,993.
- Each column has a cap $b_j$ on its norm. Receivers test the caps, and the node's own columns must meet them too. For sign-symmetric challenges, we need $`\mathbb{E}|c|^2\sum b_j^2<\beta_z^2`$ with some margin.
- The prover may draw the fold challenge up to $L$ times, where that margin sets $L$. This multiplies the term $k\mu$ by $L$.

Take $d=64$ and challenges with coefficients in $`\{-2,\ldots,2\}`$. For one 255-bit prime, Lemma 2 of [folding polynomial oracles](polynomial-oracle-folding.md) gives $`\mu\le 129\cdot 5^{-64}<2^{-141.59}`$, from [an exhaustive search](../../code/recursion/polynomial-oracle-folding/enumerate.cpp). (At $d=32$ it has a bound that needs no search.) With 29 columns, the node then adds $2^{-132.3}$ to the ideal error and the Module-SIS term, or $2^{-128.6}$ at $L=256$. A commitment takes 8 kB at rank $\kappa=4$ and 10 kB at rank 5, and Section H of that page prices one open step.

The single $n$ matters. A small node never reads the upper rows of a longer vector, and mixing sizes lets a prover carry a false claim through the node (Proposition 8 there). Theorem 6 there admits smaller children by adding a claim that those rows are zero, and like Theorem 3 it covers one interactive step. Theorem 3 leaves out ideal protocols with quadratic claims, and those that use commitments as circuit wires, as a header needs.

### Lemma (modulus switch): trading modulus for rank

The open node needs Module-SIS at an unusually large modulus. This lemma ties it to a more familiar instance: a solver at modulus $p$ and rank $\kappa$ gives a solver at a modulus near $p^{1/k}$ and rank $k\kappa$. The idea is to round $k$ entries modulo $q$ to one entry modulo $p$, and to let the rounding errors become part of the solution. [Brakerski et al.](https://arxiv.org/abs/1306.0281) (Corollary 3.4) prove a reduction of this kind for LWE, and [Albrecht and Deo](https://eprint.iacr.org/2017/612) for Module-LWE.

**Lemma (modulus switch).** Let $R=\mathbb{Z}[X]/(X^d+1)$, $k\ge 1$ and $b=\lceil p^{1/k}\rceil$. Let $2\le q\le b-k-1$, $k\kappa d\ge 15$ and $k\kappa nd\le 2^{57}$. Suppose that a solver, given a uniform $A\in R_p^{\kappa\times n}$, outputs with probability $\epsilon$ a nonzero $x\in R^n$ with $Ax\equiv 0\pmod p$ and $|x|\le\beta$. Then for a uniform $A'\in R_q^{k\kappa\times n}$, one call to it and $k\kappa nd$ exact samples of discrete Gaussians on $\mathbb{Z}$ give, with probability at least $\epsilon/3$, a nonzero integral $(x,y)$ with

```math
A'x+y\equiv 0\pmod q,\qquad|(x,y)|\le 1.5\sqrt{2k\kappa d}\,\beta.
```

At $\kappa=4$, $d=64$, $k=6$ and $p\approx 2^{254}$, the new instance has rank 24 and a modulus near $b\approx 2^{42.3}$, and the norm grows by a factor of $2^{6.4}$. At $\kappa=1$, $d=32$ and $k=6$, the factor is $2^{4.9}$. The lemma is vacuous once the new norm reaches $q$, since that instance has trivial solutions.

*Proof.* Put $\rho_s(v)=e^{-\pi|v|^2/s^2}$, $s_0=3.7$, $r=s_0/q$ and $\epsilon_0=2^{-60}$. By Poisson summation, $\rho_s(\mathbb{Z}+c)\in(1\pm\epsilon_0)s$ for all $s\ge s_0$ and all $c$. Likewise, a sample of weight $`\rho_{s_0}`$ on $\mathbb{Z}+c$ has mean below $2^{-56}$ in size, and second moment below 2.179.

**A fine lattice.** Let $g=(1,b,\ldots,b^{k-1})$ and $\Lambda=\mathbb{Z}^k+\mathbb{Z}g/p$, so that $a\mapsto ag/p$ is a bijection from $`\mathbb{Z}_p`$ to $\Lambda/\mathbb{Z}^k$. The dual lattice $`\{w\in\mathbb{Z}^k:\langle g,w\rangle\equiv 0\pmod p\}`$ has the basis $`be_0-e_1,\ldots,be_{k-2}-e_{k-1},pe_0`$. For $`i<k`$ the first $i$ vectors have Gram determinant $`\sum_{j\le i}b^{2j}`$, so their Gram–Schmidt lengths exceed $b$. The last length is $p/|g|>(b-1)(1-1/b)^k\ge b-k-1$. So all the lengths $\gamma_i$ are at least $q$, and their product is $p$.

The dual basis, in reverse order, is a basis of $\Lambda$ with Gram–Schmidt lengths $1/\gamma_i$. On a coset of $\Lambda$, the randomized nearest-plane sampler of [Gentry, Peikert and Vaikuntanathan](https://eprint.iacr.org/2007/432) therefore outputs $e$ with probability

```math
\frac{\rho_r(e)}{\prod_i\rho_{r\gamma_i}(\mathbb{Z}+c_i)}\ge\frac{\rho_r(e)}{pr^k(1+\epsilon_0)^k}.
```

**Rounding the matrix.** Split the rows of $A'$ into $\kappa$ groups of $k$. For each group, column and coefficient, let $a'\in[0,q)^k$ be the entries. Sample $e\in\Lambda-a'/q$, and let $`a\in\mathbb{Z}_p`$ be the class of $a'/q+e$. This gives matrices $A$ and $E$ such that $A'/q+E-g\otimes A/p$ is integral.

The pairs $(a,e)$ that occur are those with $e\in ag/p+\mathbb{Z}^k/q$, and each determines $a'$. Compare an ideal distribution, in which $a$ is uniform and $e$ has weight $\rho_r$ on that coset, whose mass is at least $(s_0(1-\epsilon_0))^k$. Since $qr=s_0$, the real probability of a pair is at least $((1-\epsilon_0)/(1+\epsilon_0))^k$ times the ideal one. So every event on $(A,E)$ and the solver's randomness keeps at least $2/3$ of its ideal probability. The same estimates put the real distribution below $3/2$ times the ideal one, so the solver's expected time grows by at most that factor.

**The solution.** Run the solver on $A$, and put $y=qEx$. If $Ax\equiv 0$, then $A'x/q+Ex$ is integral, so $y$ is integral and $A'x+y\equiv 0\pmod q$. In the ideal distribution, given $A$ and $x$, the coefficients of $qE$ are independent samples of weight $`\rho_{s_0}`$. Each of the $k\kappa d$ coefficients of $y$ is a signed sum of $nd$ distinct such samples times the coefficients of $x$, so its second moment is at most $(2.179+2^{-112}nd)|x|^2\le 2.18|x|^2$. Hence $|x|^2+|y|^2$ has mean at most $2.25k\kappa d\beta^2$. By Markov's inequality, it exceeds twice that with probability at most $1/2$. ∎

### The plain node: closing the recursion

The plain node closes a variant of Theorem 3: its circuit checks two plain-node children. It hides nothing, and the hiding and padded nodes build on it. [The closed merge over Module-SIS](module-sis-closed-merge.md) specifies it in full and has the proofs.

The prime $p$ has 255 bits, the ring has degree $d=64$, and the key has rank 4. A *cell* is one coefficient of a column. There are 29 columns of $N=2^{17}$ cells, and $\beta_z^2\approx 2^{41.5}$. The step handles two set polynomials and their product, each of degree below 8,192.

Commitments are too long to hash in a circuit, so they are sent under Ring-SIS digests of their canonical bits, up to two commitments to a digest. A set's *name* is the hash of the digest of its commitment. For each child, the circuit holds the Fiat–Shamir sponge (50 permutations), the challenge bits, the fold and the closing checks. The ring splits into 64 copies of $`\mathbb{F}_p`$, and the fold is checked in each. Claims about the circuit's wiring tables and the digest's key are handed on through the node's two sumchecks, as in KiloNova, by [Zheng, Gao, Guo and Xiao](https://eprint.iacr.org/2023/1579). The sponge is wide, with rate 7: at the lower rate of the padded node's sponge, hashing alone would fill this circuit.

The shortness test has two layers of weights with $D=136$ terms and strides 4 and 9, over the $2N$ cells of the children's folds, split into polynomials of degree below 256. Lemma 2(a), applied with $m=256$, $h=32$ and then with $m=796$, $h=45$, gives it slack $2^{77}$ and error $2/2^D$ (Lemma 4 of the closed merge). We take $Y=2^{35}$. Folds of norm at most $\beta_z$ always pass, since they give $`|y|_{\infty}\le 2^{34.3}`$. And the test bounds cells by $2^{112}$, which is enough because $`N\cdot 2^{224}<p`$.

In the node's relation, the instance consists of the digests, the scalars and the challenges, and the witness of the commitments, their loose openings and the fold $z$. The check run outside the circuit is stricter than the relation: it also insists on canonical words and on capped column norms. We assume correct circuits, in the sense of condition (C) of the closed merge. [Two programs](../../code/systems/lattice-node-design/fold-check/) test the corresponding condition for the fold of the lattice-node design.

**Theorem (one closed step).** Assume correct circuits, and the computed bound $\mu\le 2^{-141.59}$. Fix the wiring tables and both keys first, and let this node's challenges be uniform. An extractor with 30 expected runs obtains a witness for the step. For each child it also obtains either the base values, which stand for an absent child, or an instance and witness of the same relation, for the same circuit, with challenges read from the hash. Its error is at most $2^{-134.6}$, plus the Module-SIS and Ring-SIS advantages of a solver with 120 expected runs. If the prover may try 256 nonces for the fold, the $2^{-134.6}$ becomes $2^{-128.7}$, at up to 256 times the runs.

This is Theorem 5 of [the closed merge](module-sis-closed-merge.md), and with nonces it is Theorem C of [the lattice merge proof](lattice-proof-node.md). The proof first shows that the digests bind the commitments, and then follows that of Theorem 3.

The theorem starts from uniform challenges and ends with hashed ones, so it cannot be applied to the children in turn. Indeed, the hash is part of every node's relation, so the recursive system rests on the random-oracle heuristic. Even granting that, nested extraction would take $30^{\mathrm{depth}}$ runs. The sponge's capacity, a header and a name are each one field element, which allows at most 127 bits against classical queries. The bound of [Chiesa and Orrù](https://eprint.iacr.org/2025/536) for a similar sponge gives about 125. Completeness assumes that the node's own columns have typical norms.

**Lattice sizes.** By the core-SVP estimate, extrapolated to this modulus, [we compute](../../code/recursion/module-sis-closed-merge/lattice_sizes.out) a block size of 800 for the commitment key and 1,444 for the digest's key, against 638 for ML-DSA-65. Lemma (modulus switch) is a lossy reduction and guarantees less, 471 and 425. A tighter switch, Lemma M+ of the lattice merge proof, guarantees about 560 for the commitment key, even at norm $2^{30.6}$.

The solver runs in expected time. If strict time $t$ finds a solution with probability at most $t/W$, then Lemma 2 (truncation) of [extraction from a tree of folds](release-then-fold-extraction.md) bounds its term by about $2\sqrt{120T/W}$, for runs of time at most $T$. Even at block size 800 this exceeds $2^{-134.6}$ for every $T\ge 1$. At $T=2^{64}$ [it is](../../code/recursion/release-then-absorb/term_sizes.py) $2^{-80}$ for block size 800, and $2^{-25}$ for block size 425, where the switch divides $W$ by 3. If we assume the same of expected time $t$, the root goes, and these become $2^{-163}$ and $2^{-51}$, the second with the switch's further factor $3/2$ on expected time.

**Conditions along a tree.** Recursion needs several things that one step does not show.

- A base case must be forced. Each node has a counter, one more than the sum of its children's, and flags that say which children are present. The counter needs a 40-bit range, and the flags must be hashed. Merging a proof with itself roughly doubles its counter, so without the range [a chosen sequence of merges](../../code/recursion/module-sis-closed-merge/constants.py) wraps it around $p$ and back to 1, at depth 302.
- The carried set polynomial must be nonzero, and parsers must insist on the base values for an absent child.
- Sets are multisets, so consensus has to check disjointness. A set can have several names, so a header that includes a name made inside a proof is not canonical.
- The keys and the sponge's initial value must hash all the parameters. In the plain node the transcript starts from a hash of the circuit's shape alone, and the name and the header hash no parameter ([the closed merge](module-sis-closed-merge.md) sketches the binding).

In contrast to hash recursion, which supports many circuits and has a final proof, the plain node supports one circuit and has none. Section F of the closed merge counts its bytes.

### Lemmas 4, 10 and Theorem 5: the hiding node

We want a release that hides its inputs whatever hash the circuit computes. Lemma 4 makes challenges uniform without programming the hash, and Lemma 10 lets a prover keep the first fold challenge that it gets. So the node that does the real work can show that challenge, and a second node masks the rest.

#### Shifting the challenges

Let an arbitrary function $H$ read the parameters, the scalars and the digests $h_1,h_2,\ldots$ of a node's messages. The prover draws *pads* $\sigma=(\sigma_i)$, commits to them in $h_1$, and takes challenge $i$ to be $H(\text{past})+\sigma_i$ in $`\mathbb{F}_p`$. The randomness that makes this commitment hiding is the *blinder*. Write $\omega$ for all the randomness other than $\sigma$ and the blinder.

**Lemma 4 (shifted challenges).** (a) Let $\sigma$ be uniform and independent of all other randomness, and let it enter only $h_1$ and the challenges that it shifts. Let the hash inputs of these challenges depend on the blinder only through $h_1$. If $h_1$ is $e$-close to independent of $\sigma$, given $\omega$, then the shifted challenges are $e$-close to uniform, jointly with $h_1$ and $\omega$.

(b) Let a verifier send uniform values in place of the hashes, and let every accepted output contain an opening of $\sigma$. Then for any prover, unless one further expected run breaks binding, the pads of an accepted run equal pads that are independent of the verifier's values. Shifted by those pads, the values are still uniform.

Part (a) is Lemma 2 of [the lattice merge proof](lattice-proof-node.md).

*Proof of (b).* After an accepted run, rerun from $h_1$ until acceptance, which costs one run in expectation. A different $\sigma$ breaks binding. Otherwise $\sigma$ is that of the rerun, which could have been drawn before the first run's values, and translation permutes $`\mathbb{F}_p`$. ∎

#### Testing the inputs first

Write the fold as $Xc$, for a real matrix $X$ made from the columns. Its mean squared length depends only on the sum of the squared entries of $X$. Its tail also depends on how evenly that sum is spread over the eigenvalues of $XX^{\top}$. We would like to test each input separately, although one column may hold cells from several, so we divide the entries among *owners*. The inequality is of the kind proved by Hsu, Kakade and Zhang.

**Lemma 10 (no retry).** Let $X$ be a real matrix with groups of columns $X_j$, and let $c$ have independent coordinates, uniform on $`\{-2,\ldots,2\}`$. Split each group among owners $J$, as $`X_j=\sum_JX_{jJ}`$ with disjoint supports. Fix positive weights with $`\sum_J1/w_{jJ}\le 1`$ over the owners present in group $j$, and put $`M_J=\sum_jw_{jJ}X_{jJ}X_{jJ}^{\top}`$. Let $t$ be the sum of the squared entries of $X$, let $F$ be the sum of the Frobenius norms of the $M_J$, and let $\ell$ be the sum of their operator norms. Then for $`0<a<1/(2\ell)`$ and $\psi(u)=(-\ln(1-u)-u)/(2u^2)$,

```math
\Pr\Big[|Xc|^2>2t+\frac{2}{a}\big(x+4a^2F^2\psi(2a\ell)\big)\Big]\le e^{-x}.
```

This is Lemma 1 of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md), which has the proof. For the identity matrix in dimension $n\gg x$, the best $a$ gives a threshold of about $2n+4\sqrt{nx}$, just above the mean $2n$.

In the hiding node, $X_j$ holds the 64 rotations of column $j$. The owners are the two children, the step with its output set, and the columns of bits and of test outputs, which get a fixed allowance. An input is *admissible* if each owner's shares of $t$, $F$ and $\ell$ lie under caps, which depend on its slot and on the degree of its set. With $e^{-x}=2^{-131}$, [we compute](../../code/zero-knowledge/hiding-lattice-release/hiding_bounds.py) a bound of 2,086,293 on the norm of the node's whole fold, half a percent under the $\beta_z\approx2{,}097{,}152$ at which it aborts. How often an honest input is admissible is open.

#### The node

The hiding node is the plain node with 31 columns, with $\beta_z^2=2^{42}-1$, and with three modes that share one circuit and one key: *public*, *blind* and *release*. [The hiding lattice release](../zero-knowledge/hiding-lattice-release.md) specifies it in full, and calls the last two modes inner and outer. A *lane* is one field element's position in a column's rows, taken over all the rows. A *masked* column has one element per row, as 64 digits in base 16, drawn from a Gaussian conditioned on spelling that element.

The three modes all reserve space for masks: pads in the first message, which shift every challenge but the weights of the shortness test (these hash only $h_1$ and a bit that marks the blind mode), an extra column entering the fold with coefficient 1, and a mask for each of the two sumchecks. The first message binds the masks of the sumchecks and of the release node's shortness test, and the extra column is committed before the fold challenge. One sumcheck's mask sums to zero whatever its coefficients, and the other's sum is sent before the challenge that batches it. Nodes also have a public step counter larger than that of any child. The counter lies in $[0,2^{40})$, and so does its gap over each child's, less one. The one exception is a release node, which copies the counter of its blind child. Two nodes make up a release.

**The blind node** runs any step on valid, admissible inputs. It commits to its messages as masked columns, and fills the extra column and some idle cells with Gaussians. It has no nonce, and aborts if its fold is longer than $\beta_z$.

**The release node** verifies the blind node with one half of the circuit. The other half is switched off, and supplies masks for the evaluations. It masks the outputs of its shortness test and its own fold, both with rejection sampling, and drops an attempt unless its fold challenge meets both of two public bounds on operator norms. If too many attempts are dropped, or a value is out of range, both nodes restart, for at most $R=200$ runs.

#### Hiding

The *public part* of a release is its set, its header with the header's opening, its counter, and the set's name.

**Theorem 5 (hiding for every hash).** Assume:

- exact samplers, true randomness (10 MB for a run) and no timing leak;
- Assumption (shape) of [the lattice merge proof](lattice-proof-node.md), which lists what each message reads;
- completeness: on valid children, the claims of both provers are true at every challenge, apart from a zero challenge.

Take any $H$, any digest key, and any $A$ outside a fraction $2^{-8000}$. Take valid, admissible children and a true, admissible step that the prover does not refuse on other grounds (an oversized set commitment, a root of unity in an unmerged set, a cap on a row or a rounding check). Then the release is within statistical distance

```math
2\delta\min(R,1/\rho),\qquad\delta\le 2^{-130.6},
```

of a distribution $\mathcal{S}$ that depends only on the public part, where $\rho$ is the probability that a run of $\mathcal{S}$ finishes. This is at most $2^{-121.9}$ for every $H$, and $2^{-128.5}$ if $H$ gives $\rho\ge 1/2$.

This is Theorem H of the lattice merge proof. Its proof is that of Theorem 6 of the hiding lattice release, with a sharper count of the excluded keys. It fixes an accepted view, adds up the prover's random choices that produce it, and finds that each mask is either forced or ranges over a coset of nearly constant Gaussian mass. Lemma 4 makes the blind node's fold challenge nearly uniform, and Lemma 10 bounds the abort by $2^{-131}$.

So two inputs with equal public parts are within twice that distance, even for an unbounded observer who crafted the children. Testing validity at random points adds a negligible term. This is statistical witness indistinguishability. The distribution $\mathcal{S}$ is not efficient, since its last step draws a short preimage under $A$, and so the theorem is used through pairs of inputs.

Such pairs exist even when the public part fixes a secret, as a hash in the header fixes its preimage. The children need only pass the verifier's checks, and whoever holds some short vectors in the kernel of $A$ can try to forge one for any public part whose set is admissible and whose counter the identity step may output. Lemma Sim of [the lattice-node design](../systems/lattice-node-design.md) does this for that design's fold, and releases the forgery through the identity step. That is an efficient simulator, with advice that depends on $A$ alone, and its error adds the probability that none of its tries is valid, admissible and accepted for release, for which we have only a measured rate, given under the padded node. So for that fold, if that probability is small, a secret that is hard to find from the public part and this advice stays hidden.

A malicious $H$ can still make every run fail, or make no input admissible. The theorem takes a uniform $A$, and deriving $A$ from a hash uses the random-oracle heuristic.

#### Soundness

**Theorem (one hiding step).** Assume correct circuits, in the sense of condition (C′) of the hiding lattice release, and the computed bound on $\mu$, as for the plain node. Fix the wiring tables and both keys first, and also whether the node is blind. Let the verifier draw the weights of the shortness test uniformly, and send uniform values for the pads to shift. From a public or blind node, an extractor with 33 expected runs obtains the step's witness and, for each child that is present, an instance and witness of the relation for nodes that are not blind. As for the plain node, this relation is wider than the check outside the circuit. From a release node it obtains only a blind child in the relation for blind nodes, with the same set, name, header and counter. In both cases the children's challenges are read from the hash. The extractor's error is below $2^{-134.5}$, plus the advantages of a solver with 99 expected runs against Module-SIS at norm $2^{30.35}$ and against Ring-SIS for the digests.

This is Theorem C′ of the lattice merge proof, which rests on Lemma (reference run) there. The new difficulty is that the extractor must redraw one $c_j$, which is a few digits of a *shifted* value, so it has to know the pads. It reads them from an independent rerun, as in Lemma 4(b).

As for the plain node, the theorem cannot be applied again to the children, so it does not reach the step behind a release. The counter makes the recursion well founded, at a depth of up to twice its value. That sets are nonzero also comes only from this descent, since an unmerge of two zero sets proves any output (Lemma 8 of the hiding lattice release). But nested extraction would cost $33^{\mathrm{depth}}$ runs, and Fiat–Shamir is heuristic. As before, the sponge has a capacity of one field element. [The core-SVP estimate](../../code/zero-knowledge/hiding-lattice-release/soundness_bounds.py), extrapolated to this modulus, gives the commitment key a block size of 782, and the lossy reduction of Lemma (modulus switch) guarantees 462.

The theorem's solver runs in expected time, as do those for the plain node, the padded node and Lemma 18. Block size 462 is a classical cost of $W=2^{134.9}$. If expected time $t$ succeeds with probability at most $t/W$, the 99 runs and the switch's factors 3 and $3/2$ [leave](../../code/recursion/release-then-absorb/term_sizes.py) 126 bits. If we assume that only for strict time, the solver's term is about $2\sqrt{99T/W}$, as for the plain node. At $T=2^{64}$ and block size 782 this is $2^{-78}$, far above the $2^{-134.5}$. Through the switch it reaches 1 near $T=2^{124.7}$.

#### What still shows

**Refusals.** Whether an input is admissible depends on a child's cells, its slot and its set. If the child or the step is private, a refusal can give one bit to whoever can shape these. The padded node takes up this problem.

**The counter.** No hidden counter survives a release, so the counter is public, and rerandomizing must change it. The least allowed value shows the depth, and a value near the maximum blocks all later steps. A local clock would be a poor substitute, since it is not consensus data, and strict growth bars two successive releases at one reading. Theorems 40 and 46 give better rules.

**The steps.** The circuit has nine steps, which give only the shape of a ledger: identity, seed, merge, unmerge, close, start and extend for a sync service, spend, and *lift*, which moves a proof to a newer anchor. Under these rules a note can be spent twice, by an empty service proof and a lift over the epoch that holds its nullifier, unless consensus keeps all nullifiers for ever. The padded node's rules exclude this only together with checks by consensus, as its limits below say. There are no signatures or memos, close ignores the value, and whoever knows an output's opening can unmerge it. A service also recognizes the spend that uses its proof, since the nullifier in its header becomes a root of the released set.

The hiding lattice release discusses samplers, timing and seeded randomness in Section C and this ledger in Section E. Its Sections F and G describe two ways of shrinking a release, a second fold and a hash-based final proof, both of which bring the merging to an end. The final proof hides only what has already been released, and its verifier must also check the set's form, the counter and the header's opening. A seed must be a hash of a fresh tape, the parameters and the whole request, under a secret key of the holder that is independent of the witnesses. It must also hash an identifier of the build, or after a repeated tape two builds whose floating point differs can reuse masks. Section H works out the costs.

### The padded node: more steps and fewer refusals

A ledger needs many kinds of step, and a wallet should not be refused because of its secrets. The padded node extends the hiding node in both directions. A registry lets each proof choose its step's constraints, and random padding makes a step's wires look to Lemma 10 much like uniform bytes. Part 4 of [the lattice merge proof](lattice-proof-node.md) specifies it, and [the lattice-node design](../systems/lattice-node-design.md) builds a ledger on an edited form.

The node's sponge is Poseidon, by [Grassi et al.](https://eprint.iacr.org/2019/458), again with a capacity of one field element. There are six slots for sets of half the size, two for each child and two for the output. The registry has 40 *tables* of constraints, one for each kind of step. Ten give the shape of a ledger, without spend authority, value hiding or memos, and the other 30 are free.

#### The digest and the registry

The sponge has a low rate, so it absorbs three coefficients of the digest of a $2^{16}$-bit input in one field element, at weights 1, $2^{81}$ and $2^{162}$ up to a common unit. The digest's key is uniform modulo $q_0=2^{64}-59$ and the product is left unreduced, so equal packings give a ternary kernel vector (Lemma Z there). This is an instance that [Dao et al.](https://eprint.iacr.org/2026/1983) use in Akita. The key holds two such instances, which loses a factor of 2.

For the registry, the prover commits to the step's wires once, as a lane $e$ whose first entry is constrained to be 1 and supplies the tables' constants. Before all challenges it sends a selector $`t\in\mathbb{F}_p^{40}`$, which outside release mode is checked to be Boolean with sum 1. Table $i$ acts on the lane $t_ie$, which needs no commitment of its own. An unregistered table holds the false constraint $0\cdot 0=1$, and the key hashes all the tables. Then in a sound step outside release mode exactly one table is selected, and it is registered and holds on $e$, at an added error of $40/p$ (Lemma V there). This costs a pass over all the tables, and no challenge. A node shows its table until it is released.

#### Padding

The test of Lemma 10 reads the step's wires, so a refusal depends on them. A *pad*, in this section, is a random polynomial of degree at most three. The prover adds its value at $i$ to the element in row $i$ of a lane, and the checks subtract it again. Pads are sent before the first challenge. Any four elements of a padded lane are independent and uniform, whatever the lane held, and four moments are enough to bound a spectrum. The prover first tries without pads, and then draws fresh ones until the test passes, at most 319 times. Each proof must also pass an *admission test* on its own columns in order to count as valid, so a parent knows bounds for its children's cells.

**Theorem (padded node).** (a) Assume correct circuits, in the form of Assumption (tables) of the lattice merge proof. With or without pads, one interactive step is sound as for the hiding node, with 33 expected runs and error about $2^{-134.6}$ plus the lattice terms. However, an absent child's set and header are arbitrary, a step may leave the low half of a present child's set unlinked and so free, and the blind child of a release need not have the same name. It is left to each table to check that sets are nonzero, monic and of the right width, and to open a free half to a nonzero value, or match its name, before any test of membership.

(b) Assume exact samplers and tests, true randomness, no timing leak, Assumption (shape) and completeness. As in Theorem H″ of that page, exclude the inputs that the prover refuses for a root of unity in an unmerged set or for a rounding check. Without pads, for every hash and almost all keys, the releases of any two other valid, admissible inputs with one public part are within $2^{-130.5}$.

(c) With pads, make the assumptions of (b) and those of Lemma (a pad is found) below. For every hash, almost all keys, valid children and every true step that is not so refused and whose output set admits a pad, the release is within $2^{-131.5}+16\cdot 2^{-319}$ of a distribution that depends only on the public part. The step need not be admissible.

*Proof.* Part (a) is Theorem C″ of that page with part (a) of Theorem (with pads). Part (b) is Theorem H″, where a release takes at most 16 runs. For (c), the blind node tests its actual columns, and by hypothesis (i) of the lemma below it uses upper bounds on the three quantities of Lemma 10. The test has $x=140\ln 2$, so after a pass the node aborts with probability at most $2^{-140}$, whether the step was admissible or not. Part (b) of Theorem (with pads) counts the pads that pass as part of the input, the zero pads of the first try among them, and gives the distance $2^{-131.5}$ from one distribution for all of them. By the lemma, all the tries of a run fail with probability at most $2^{-319}$. ∎

As with Theorem 5, these parts compare inputs, forged ones included. Lemma Sim of the lattice-node design gives an efficient simulator, with advice that depends on the key alone, for that design's own fold, and its rate of success rests on Assumption (rate of Sim) there. On that fold, with a planted key substituted for the advice, [972 tries of 1,000](../../code/systems/lattice-node-design/tests/simulator.out) succeed. Sets and unreleased nodes need pads too. Theorem 3(c) in Part 5 of the lattice merge proof bounds the failure of a try for a random hash, in a form of the pads whose top cell takes no carry. The top cell of this node's pads does take one, and for its sets and unreleased nodes such a bound is open.

#### A pad is found

A column of bytes has $n=2^{11}$ rows, each spelling two field elements, so it has two lanes and $N=2^{17}$ cells. Our unit is $U=5461N$, about the squared norm of a column of uniform bytes. For a block of columns, let $G_w$ be its Gram matrix, divided by $U$, at one of the ring's 32 embeddings $w$ up to conjugation. The block's triple $(t,f,\ell)$ consists of the mean of $\operatorname{tr}G_w$, the mean of $\operatorname{tr}G_w^2$ and the largest operator norm. One uniform column has a triple near $(1,1,1)$.

The blind node computes values $t',F',\ell'$ for its 24 columns of bytes, and evaluates the bound of Lemma 10. Put $T=64t'+0.14$, $F=8F'+0.1$, $L=\ell'+0.07$, $x=140\ln 2$ and $\beta_z^2=2^{42}-1+5\cdot 2^{37}$. The test passes if, for some $a=i/(400L)$ with $`0<i<200`$,

```math
\Big(2U\Big(T+\frac{x+4a^2F^2\psi(2aL)}{a}\Big)\Big)^{1/2}+6\sqrt{N}\le\beta_z.
```

**Lemma (a pad is found).** Assume the following.

(i) The computed values are close upper bounds: $t\le t'\le 1.001t$, $\sqrt{f}\le F'\le 1.001\sqrt{f}$ and $\ell\le\ell'\le\max(4,\,1.001\cdot 24^{1/256}\ell)$.

(ii) A padded try draws uniform pads for the two lanes of each of $m$ columns, and neither the contents of these lanes nor the other columns depend on the pads. The cells of an element $x$ are the bytes of $`x+\sum_{j<31}128\cdot 256^j`$, with 128 subtracted from each of the low 31.

(iii) The other $24-m$ columns lie in three blocks, whose triples are within 1.001 times the following caps. The first has at most 7 columns, within $(6.02,6.45,1.84)$. The second has 2, within $(1.97,1.98,1.17)$. The third is either like the first, with $m\le 10$, or has at most 5 columns within $(4,4,1)$, with $m\le 11$. If the first too has at most 5 within $(4,4,1)$, then $m\le 12$ is allowed.

Then a padded try passes with probability at least $1/2$, whatever the lanes hold. So 319 independent tries all fail with probability at most $2^{-319}$.

The second block is the output set, and the others are the children, leaving out any set column that the step chooses freely and so pads. The admission test enforces the first two caps, which then hold for any subset of a block's columns. An absent child is replaced by the base values, and the cap $(4,4,1)$ is for these. The 4 in (i) lets a prover stop refining $\ell'$ once it is that small. That an implementation meets (i) and (ii), keeps the base values within their cap, pads its free columns and tests admission to within 1.001 is an assumption.

*Proof.* We show that the padded columns are nearly orthonormal, and nearly orthogonal to the rest. Every bound below grows with the size of a block, so we take the blocks at 7, 2 and 7 columns whatever $m$ is, although the node has only 24 in all. The figures are for $m=10$, and [a script](../../code/recursion/release-then-absorb/pad_bound.py) computes them for every case.

*The cells.* Any four elements of a padded lane are independent and uniform, and the lanes are independent. For the analysis, redraw each element of $2^{254}$ or more uniformly below that. Since $`p-2^{254}<2^{126}`$, some element changes with probability below $2^{-110}$. The sum in (ii) is now uniform modulo $2^{254}$. So 31 cells are uniform on $[-128,127]$, the top cell is $\tau+64b$ with $\tau$ uniform on $[0,63]$, and the 31 cells and $\tau$ are independent. The carry $b$ is 0 unless $\tau=0$, and $`\Pr[b=1]<2/255`$.

Write the padded columns as $Z+M+E$, where $E$ holds the cells $64b$ and $M$ is the mean of the rest. Write $Y$ for the other columns. Products are taken at $w$ and divided by $U$. The cells of $Z$ have mean variance $5461V$, with $V=0.97075$. The matrix $M$ has rank one and $(t,\sqrt{f},\ell)\le m(0.00573,0.00575,0.00715)$. As in Lemma 10, these three quantities are subadditive over blocks, so for $Y$ they are at most $(14.03,6.49,4.86)$. And since $(\operatorname{tr}G)^2\le k\operatorname{tr}G^2$ for a block of $k$ columns, the root mean square of $`\operatorname{tr}Y^{*}Y`$ is at most 15.44.

*Five events.* Put $`D=Z^{*}Z/V-I`$, $`C_0=M^{*}Z`$ and $`C_1=Y^{*}Z`$, and let $\nu$ count the elements with $b=1$.

| Event | Fails with probability below |
| --- | --- |
| $\sum_w\operatorname{tr}D^4\le s_1=0.149$ | 0.13 |
| $`\sum_w\operatorname{tr}(C_0C_0^{*})^2\le s_2=1.32\cdot 10^{-4}`$ | 0.02 |
| $`\sum_w\operatorname{tr}(C_1C_1^{*})^2\le s_3=0.176`$ | 0.27 |
| $t(Z+M)\le t_0=9.794$ | 0.07 |
| $\nu\le 396$ | 0.01 |

The first three follow from the fourth moments in Lemma Wh of [the lattice merge proof](lattice-proof-node.md), by Markov's inequality. For the fourth, $`U\,t(Z+M)`$ is a sum over $4096m$ pairwise independent elements, and each term has variance below $7.42\cdot 10^8$. For the fifth, $\nu$ has mean at most $\bar{\nu}=8192m/255$ and fourth central moment at most $3\bar{\nu}^2+\bar{\nu}$. All the losses sum to less than $1/2$, so suppose that the five events hold.

*The padded block.* The Gram matrix of $Z+M$ is $VI+H$, with $`H=VD+C_0+C_0^{*}+M^{*}M`$. So its $\ell$ is at most $`V(1+s_1^{1/4})+2s_2^{1/4}+0.0715<1.861`$. Its $f$ is $`2V\,t(Z+M)-mV^2`$ plus the mean of $\operatorname{tr}H^2$. The root of that mean is at most $V(ms_1/32)^{1/4}+2(s_2/32)^{1/4}+0.0575$, so $`f<9.96`$.

Now add $E$. Since $w^{32}=\pm i$, we have $`\operatorname{tr}E^{*}E=4096\nu/U\le e^2`$ at every $w$, with $e=0.0477$. As $E$ meets only zero cells, it raises $t$ by at most $e^2$. It raises $f^{1/4}$ and $\ell^{1/2}$ by at most $e$, by the triangle inequality in Schatten norms and over $w$. So the padded block has $(t,f,\ell)$ within $(9.80,11.08,2.00)$.

*All the columns.* The cross block $`Y^{*}(Z+M+E)`$ has operator norm at most $`s_3^{1/4}+\sqrt{4.86}(\sqrt{0.0715}+e)<1.35`$. The root mean square of its Frobenius norm is at most $`(ms_3/32)^{1/4}+\sqrt{4.86}(\sqrt{0.0573}+e)<1.12`$. So the 24 columns have $t\le 23.83$ and $`f\le 6.49^2+11.08+2\cdot 1.12^2<7.47^2`$. Their $\ell$ is at most 5.40, which bounds the top eigenvalue of the matrix with diagonal 4.86, 2.00 and off-diagonal 1.35. Smaller $m$ give smaller values, and the other cases of (iii) give at most $(22.8,7.1^2,4.7)$.

By (i), $\ell'$ is at most the larger of 4 and $`1.001\cdot 24^{1/256}\cdot 5.40<5.48`$. Also $t\le 24\ell\le 24\ell'$ and $f\le 24\ell^2\le 24\ell'^2$, since each $G_w$ is a $24\times 24$ matrix. So $t'\le 1.001\min(23.83,24\ell')$ and $F'\le 1.001\min(7.47,\sqrt{24}\,\ell')$. For a fixed $i$ and $\ell'$, the test's left side grows with $t'$ and $F'$. We compute, on intervals that cover this range of $\ell'$, that its square at the best $i$ is below $0.991\beta_z^2$. ∎

With only 1% to spare, the calculation must be redone if any cap changes.

#### Limits

**A ledger needs checks outside the proof.** No lift may cross the end of an epoch, which a flag marks. If the block prover may choose that flag, a note can be spent twice. Lemma W of [the lattice merge proof](lattice-proof-node.md) excludes this if consensus takes as a block only a proof whose header has the type of a closed block, checks the flag, the chain's tip and the set's name, reads the block's published list canonically and checks it against the set, and refuses duplicates within the current epoch. The lemma assumes correct circuits with no tables beyond those of the ledger's steps, collision resistance across hash tags, binding names and no preimage of the first anchor. It also assumes extraction down to the base, which needs the public counter.

Consensus has to recompute the name itself, because a second name for a set costs nothing to make, and would leave older notes unspendable. For the same reason verifiers must refuse a set with a coefficient that is not written canonically. If two notes have the same commitment, one of them is lost. There must also be a step that reopens published sets. It takes any set, so merge, unmerge, lift and close must refuse its result. Without that step a miner could halt the ledger by withholding a mergeable proof, which nobody can rebuild from a seed and the chain.

**What pads leave open.** The number of tries can depend on a secret, so the leak moves from refusals into time. On the fold of the lattice-node design, a threshold on the time [guesses](../../code/systems/lattice-node-design/times/pad_leaks_times.out) a test step's secret in roughly 350 runs out of 400 if the first try has no pads, and does no better than chance if private steps are padded from the first try, under a keyed seed. Even so, a padded try's pass rate can depend on the input. Masks must be reseeded after a retry, or repeated randomness links releases. A pad is also chosen freely, and a needless one is accepted, so a pad can tag a proof as far as the block's final proof. A padded closing proof needs one more merge before its final proof, and stalls if that merge needs a pad too. Appendix C of [the lattice-node design](../systems/lattice-node-design.md) uses a form in which no proof on the network holds a pad.

**Lattice sizes.** [The core-SVP estimate](../../code/recursion/lattice-proof-node/constants.py) gives the commitment key a block size of 764 at the norm $2^{30.61}$ of the node without pads, which is larger than the norm with them, against 638 for ML-DSA-65. A less lossy modulus switch, Lemma M+ of the lattice merge proof, guarantees about 560 with the key's seed programmed. That reduction also pays for the solver's 99 expected runs and divides the success probability by 16, a loss of $2^{10.6}$ in expected time. Lemma 45 lowers the norm. For the packed digest, Dao et al. estimate a block size of 556.

### Theorem 6: bare linear folds need exponentially many runs

How many runs does it take to undo $L$ folds? With two folds, the extractor varies $c_2$ in $z=c_1W_1+c_2W_2$, and two runs give $W_1$. With three it again needs two values of $c_2$. But the prover can answer each with a fresh $W_3$, which takes two runs to remove, so four are needed, and the doubling goes on.

**Theorem 6 (linear folds).** Let $\varphi$ be linear over a finite field and binding against the extractor, and let $V$ be a samplable subspace of valid witnesses. In each of $L$ successive folds, the prover sends $U_t=\varphi(W_t)$ and receives $c_t\ne 0$. It ends by sending $z=\sum c_tW_t$. Take the prover with $`W_t=F(c_1,\ldots,c_{t-1})`$, for a PRF $F$ with values in $V$, which stops at a zero challenge. A classical black-box extractor that makes fewer than $2^{L-1}$ complete runs opens $U_1$ with probability at most

```math
\frac{1}{|\ker\varphi\cap V|}+\mathrm{Adv}_{\mathrm{bind}}+\mathrm{Adv}_{\mathrm{PRF}}.
```

*Proof.* Replace $F$ by a random function. The prefixes $v$ of challenges form a tree, and each has its own witness. Given all the commitments, the parts $k_v$ of these witnesses in the kernel are independent and uniform. Each run reveals one linear form in them, so $`k_{\mathrm{root}}`$ stays uniform unless it lies in the span of these forms.

Suppose that some weighting of the runs gives $`k_{\mathrm{root}}`$, and let $\Lambda_v$ be the total weight of the runs through $v$. Then $\Lambda_v=\sum\Lambda_u$ over the children $u$ of $v$, and the coefficient of $k_v$ is $\sum c_u\Lambda_u$, where $c_u$ is the last challenge in $u$. At the root this coefficient is 1, so some child has $\Lambda_u\ne 0$. At every other inner prefix it is 0, so $\Lambda_v\ne 0$ forces two such children. That makes $2^{L-1}$ leaves. With fewer runs the extractor can only guess $W_1$, and any other opening breaks binding. ∎

The count is tight: given two distinct nonzero challenges, $2^{L-1}$ runs recover $W_1$. The theorem needs a commitment that binds on a whole subspace without being injective there. When its strings are unique and of fixed length, Theorem K5 shows that such a commitment is not quantum-safe. Lattice commitments bind only short vectors, and we have no such bound for their folds.

### Lemma 7: decoding a witness from symbols that may lie

We want to recover a node's witness from the symbols that it shows in reruns, with no way to test a single symbol. True symbols are linear in the challenge, so along a line they all have one slope. Seen from a true first run, false symbols rarely agree on a slope, so a repeated slope is almost always right.

Call the matrix that we want a *word*. A word $\omega\in F^{e\times k}$ has the symbol $\omega a$, and symbols have capped length. The challenge $a\in A^k$ is one block of oracle output, with distribution $\chi$. Either $A=F$ is a field, or $A$ is a domain with fraction field $F$ and exact arithmetic.

Fix $2k$ distinct $z_j\in A$, and take the directions $u_j=(1,z_j,\ldots,z_j^{k-1})$. The true slopes $\omega u_j$ then form a Reed–Solomon encoding of each row of $\omega$. A *line* $l$ is a coset of some $Au_j$, and we assume that $\chi$ conditioned on a line can be sampled, together with the oracle bits behind it. Put

```math
\mu=\max_j\sum_l\max_{x\in l}\chi(x),
```

summing over the lines in direction $u_j$. This is the probability of guessing a challenge from its line, which is $1/|F|$ for uniform challenges over a finite field.

Now fix a *fork point*, a moment in a run at which the query for $a$ has been asked and not yet answered. A continuation of the run is *useful* if the extractor needs this node at the end of it. Fix reference messages for the node and a word $`\omega^{*}`$ that is valid for them, independently of the continuation. A useful run is *true* if it shows those messages and the symbol $`\omega^{*}a`$, and *junk* otherwise. We may also fix no word, and then every useful run is junk.

**The decoder** has a parameter $m\ge 6$, and starts from a useful first run that shows $(a_0,y_0)$, which anchors its lines. For each $j$ it draws continuations, or *trials*, with $a=a_0+tu_j$. It stops when $m$ are useful, or when one slope $(y-y_0)/t$ has appeared at two distinct $t\ne 0$. It records that slope, or else an erasure. Finally it decodes the $2k$ results to degree below $k$, and tests that the result is valid for the first run's messages.

**Lemma 7 (anchored lines).** The decoder makes at most $n=2km$ expected trials per fork point, and

```math
\Pr[\text{the first run is true and the decoder fails}]\le\alpha\Pr[\text{junk}]+\zeta,
```

where $\alpha=1.68/(m-2)$ and $\zeta=2.5m^2\mu$. So any $`\alpha<1/2`$ can be had with $n\le 3.36k/\alpha+6k$.

This is Lemma 6 of [the four-challenge merge](four-coin-merge-node.md), whose proof holds as it stands when a trial with other messages counts as junk. In outline, fix a direction and a line $l$, and let $P_l$ be the probability that a trial on $l$ is useful. The decoder enters $l$ with probability $\chi(l)P_l$ and then makes at most $m/P_l$ trials on average, which sums to $2km$. The trials do not depend on where the first run lies on $l$. From a true first run, the line goes wrong only if fewer than two of the $m$ useful trials are true, or by a coincidence of points. The first has at most $0.84/(m-2)$ times the probability of junk on $l$. The second costs at most $1.25m^2\mu$ over all lines, with wrong slopes counted twice. Decoding fails only if the erasures plus twice the wrong slopes exceed $k$, so Markov's inequality over the $2k$ directions doubles both bounds.

For the Gaussian challenges of Theorem 16, take $A=\mathbb{Z}[X]/(X^{256}+1)$ and $z_j=X^j$, which allows $k\le 256$. A point $x$ is the likeliest on its line in direction $u_j$ when every coefficient of $\sum_iX^{-ij}x_i$ lies in $(-k/2,k/2]$, and each coefficient is a sum of $k$ independent Gaussians. At that theorem's least width, 12.9, [we compute](../../code/recursion/release-then-absorb/symbol_bits.py) that $\mu$ is about $2^{-442}$, $2^{-212}$ and $2^{-117}$ for $k=16$, 64 and 128. At width 16.2 and $k=16$ it is $2^{-522}$.

A symbol can be as short as one field element. Lemmas 8 and 9 of [one kept symbol per merge](kept-symbol-merge-node.md) give decoders for a single evaluation $`P_{\omega}(a)`$ of the word as a polynomial, at about $k/\alpha^2$ trials, and for a bilinear form. Whatever their form, symbols belong only on released words, since a host that can reset a holder could run the same decoder against it.

### Theorem 8: extraction at a loss polynomial in the depth

Lemma 7 bounds a node's failures by its junk. Lifting says that a node is rarely junk if its parent was decoded. We add these up over a tree, with weights that charge each node for everything that can go wrong below it. No decoder calls another, so the runs do not multiply with depth.

#### The model

Runs and fork points are those of the forking theorem. The key is drawn first, and reruns keep it. A node's *record* is its digests and outside challenges, a *top* is a node that the final proof opens, and $`\kappa_{\mathrm{seal}}`$ is the error of that proof's extractor. We write Get for the decoder of Lemma 7.

Let $T$ be the time of one run, counting the attacker, the honest parties, the validators, the final proof's extractor, one decoding, and the openings, class tests and comparisons at one node. Let $Q$ strictly bound the number of the run's oracle points. A node has $R$ rounds, and we make the run ask its earlier points first, which costs a factor $R$ in $Q$ and $T$.

Each node has a word to be extracted, a fork point, a test of validity that is fixed there, and a symbol. The symbol can sit on either side of a merge.

- **Parent side.** The word is the node's input witnesses. The challenge $a$ follows all the commitments, and the symbol is visible before the challenge that batches it.
- **Child side.** The word is the node's own body, and $a$ is part of its last oracle answer. Every digest precedes that query, and neither the record nor the node's check reads $a$. The parent's first query holds its children's records and symbols, and the parent proves both the child's check and its symbol. Bodies are packed into words with exact ranges, and two valid bodies give a break.

We make five assumptions.

1. **The needed nodes form a forest.** They are an efficiently computable set, with one node per first query, and no point is simulated. They descend from tops whose bodies are in hand. Each of the others has a designated parent, which is needed too and has at most $\sigma$ needed children. An accepted run is *void* if the final proof's extractor fails, or if it shows a fault in the names by which parents point to their children. In a void run nothing is needed. Let $`\kappa_{\mathrm{tag}}`$ be the probability of such a fault. On the child side the name is a *tag*, a block of the child's last oracle answer, and a fault is a tag that collides or is guessed.
2. **Sizes come first.** A node's first query shows its level $h\le L$ and the size $\nu$ of its unfolded tree, and the same for each of its slots. Levels fall strictly, and sizes count cut and repeated slots without wrapping around. The query likewise shows the parameters $\alpha$ and $\Psi$ below.
3. **Decoding.** Get calls no other Get, and has the property in Lemma 7. For a leaf without a symbol, junk means that extraction over one level fails. Such leaves have $\alpha=0$, as do tops on the child side.
4. **Lifting.** At each fork point, $`\omega^{*}`$ (or no word) can be fixed so that junk under a successful parent Get has one of two causes. One is a bad challenge, and these number at most $`Q\varepsilon^{*}`$ in expectation, counting repeated classes of fold challenges. The other is a win for a *solver*, which breaks an assumption. Summed over the needed nodes, with any weights that their first queries fix, the solvers cost at most $c_N$ times the trials of the parent Gets, and $2(c_N+R)+1$ further runs per query. Each of these calls at most one Get, whose trials are among those that $c_N$ counts. For a top, the parent Get is the output of the final proof's extractor.
5. **Hardness.** Strict time $t$ wins with probability at most $t/\mathcal{W}$, where $1/\mathcal{W}$ is summed over all the problems, collisions of digests included. Wins can be checked, and challengers keep no state.

Lifting is the main assumption. We prove it below for Theorem 16 and, from the conditions of the forking theorem, on the child side. Theorem 44 sketches it for hash-based nodes that determine one word.

#### The theorem

Think of $\Psi(v)$ as the blame that $v$ takes for the failures below it, if it is junk or its Get fails. Junk at $v$ also pays for $\alpha$ failures of its own Get, each of which carries $\Psi$ more. So junk is charged $\Phi=\Psi+\alpha(1+\Psi)$ in all.

**Theorem 8 (extraction from symbols).** In this model, let each node have $\Phi=\alpha+(1+\alpha)\Psi$, and let $\Psi(p)\ge\sum_c\Phi(c)$ over the needed children $c$ of $p$, in every run. Take each node's $n$ from Lemma 7, or $n=0$ if the node has $\alpha=0$ and so runs no decoder, and let $\zeta$ be the largest of that lemma's values. With maxima over nodes, put

```math
C=\max(1+\Phi),\qquad f=c_N\max\big((\sigma+\Psi)n\big)+2C(c_N+R+1).
```

Let $t_0$ be the work done once after a win, such as the SVP call in the security proof of Theorem 16. Without grinding, the probability that the run is void, or that some needed node is junk or has a failing Get, is at most

```math
\kappa_{\mathrm{seal}}+\kappa_{\mathrm{tag}}+CQ(\varepsilon^{*}+\zeta)+2\sqrt{fQT/\mathcal{W}}+t_0/\mathcal{W}.
```

*Proof.* Void runs give the first two terms, and add nothing to the sums below. Among the needed nodes, let $J$ be the junk ones, $N$ the true ones whose Get fails, and $\mathcal{E}$ the junk ones under a successful parent Get, which includes every junk top. Each junk node is in $\mathcal{E}$ or has its parent in $J\cup N$, so $`\sum_J\Phi\le\sum_{\mathcal{E}}\Phi+\sum_{J\cup N}\Psi`$. That is,

```math
\sum_J\alpha(1+\Psi)\le\sum_{\mathcal{E}}\Phi+\sum_N\Psi.
```

Lemma 7, weighted by $1+\Psi$ and summed over fork points, gives

```math
\mathbb{E}\sum_N(1+\Psi)\le\mathbb{E}\sum_J\alpha(1+\Psi)+CQ\zeta.
```

Combining the two cancels $\sum_N\Psi$, and leaves $`\mathbb{E}|N|\le\mathbb{E}\sum_{\mathcal{E}}\Phi+CQ\zeta`$. A highest node that is junk or fails lies in $\mathcal{E}\cup N$. So, given the key, the probability that there is one is at most $`\mathbb{E}\sum_{\mathcal{E}}(1+\Phi)+CQ\zeta`$.

By lifting, bad challenges contribute at most $`CQ\varepsilon^{*}`$ to this sum. The rest is a weighted count of wins. Call its expectation $e$. To bound it, let a *try* make one run, pick one of its $Q$ queries uniformly, keep the node there with probability $(1+\Phi)/C$, and call its solver. A try wins with probability $e/(QC)$. Its expected time is $y/(QC)$ with $y\le fQT$. Indeed, the children of a parent have $\sum_c(1+\Phi(c))\le\sigma+\Psi$, so they charge it at most $c_N(\sigma+\Psi)$ Gets, and these give the first term of $f$. The second covers the try's own run and the solver's other runs, whose time includes the decoding of the Get that they call.

Repeating tries until a win takes expected time $x=y/e$. If we stop at time $t$, Markov's inequality and hardness give $\mathbb{E}(1-x/t)^{+}\le(t+t_0)/\mathcal{W}$, on average over keys. Finally $\min(1,e)=\min(1,y/x)\le(1-x/t)^{+}+y/t$, and we take $t=\sqrt{fQT\mathcal{W}}$. ∎

It remains to choose each node's $\alpha$. A small $\alpha$ costs trials, and a large one makes $\Psi$ grow toward the top. We arrange that $(\sigma+\Psi)/\alpha\le\lambda$ at every node that is decoded from its symbol, so that the first term of $f$ is at most $c_Nk\lambda(3.36+6\max\alpha)$. The other nodes keep $\alpha=0$, which only lowers their $\Phi$.

**For one path,** $\sigma=1$. Let the nodes with symbols have levels 1 to $L$. Put $x=1+\Psi$ and $\alpha=x/\lambda$, with $x=1$ at level 1. Going up a level multiplies $x$ by $1+\alpha$, which lowers $1/x$ by at most $1/\lambda$, and $C$ is the value after $L$ such steps. So $\lambda=L/(1-1/C)$ suffices, as long as every $\alpha$ stays below $1/2$. For example, if $L\ge 3$ we can take $\lambda=2L$ and $C=2$.

**For all the nodes of a tree** with $L\ge 3$ and $\nu\le\bar{\nu}$, write $\eta$ for Euler's number, and put

```math
\lambda=(\sigma+\eta)L+\sqrt{\eta\sigma\bar{\nu}L},\qquad B=\frac{\eta\sigma}{\lambda-\eta L}.
```

A node of level $h$ and size $\nu$ takes

```math
\alpha=\frac{\sigma+B\nu}{\lambda}\le\frac{1}{L},\qquad\Psi=(1+1/L)^h\frac{\sigma(\nu-1)+Bh\nu}{\lambda}\le B\nu.
```

Each of its children then has $\Phi(c)\le(1+1/L)^h\nu_c(\sigma+Bh)/\lambda$, and $\sum\nu_c\le\nu-1$ gives the condition on $\Psi$. Theorem 4 and Lemma 8 of [the four-challenge merge](four-coin-merge-node.md) make the same count in an abstract model, with other weights.

#### Lifting for Theorem 16

In that merge, the word is the children's witnesses stacked together, the challenge is $`\psi^{*}`$, and the symbol is $(v_i)$. The fork point is the first oracle call. Validity is decided by that theorem's rule, including its handling of a *late* seed, meaning a seed not yet queried at this call. The validity test is therefore determined at the fork point, and heights are computable exactly in polynomial time; see Section A of [the two-challenge merge](two-call-lattice-merge.md). For $\mu$ we use the value stated after Lemma 7, multiplied by the sampler's factor $1+2^{-11}$.

Only runs accepted by the verifier contain needed nodes, which means every needed node passes its checks. Tags are unnecessary, because a parent's first message contains the complete instance of every child. On a path, which may be specified by the run, the levels are all distinct and $`\kappa_{\mathrm{tag}}=0`$. In a tree (unrolled, with a shared node repeated once for each use), several nodes may share one first query. Of these nodes we need only the first in a fixed order. Unless the run exhibits a collision, they all have the same first message and hence the same inputs. It follows that $`\kappa_{\mathrm{tag}}\le T/\mathcal{W}`$. For a needed node, the designated parent is the needed node whose first query is that of the node's parent in the tree. The child's instance occupies one of that parent's slots, and the seed of a slot identifies a single first query, so a designated parent has at most $\sigma$ needed children.

The table of identifiers gives the level $h$, and $\alpha$ and $\Psi$ can be functions of it. For a tree, take $\nu$ to be the size of the full tree of that level. A deep tree with far fewer nodes does better with a checked field for the size in each instance.

**Lemma (lifting for Theorem 16).** Let the digests resist collisions, and let the children's claims be on the same side. If the merge folds $r$ columns, then lifting holds on the parent side with $c_N=2(1+r)$. The density $`\varepsilon^{*}`$ is the larger of that theorem's density of bad challenges and $r$ times the mass of a class.

*Proof.* A procedure $Y(v)$ takes the fold $z$ from the parent's Get. Since that Get tests validity, $z$ is tight, opens $v$'s output and meets its claim, also when $v$'s seed was late for the parent. For each column, $Y$ continues from $v$'s second query with $c_j$ alone redrawn, until the node with those two queries is needed and its parent's Get succeeds. It stops if the messages differ from $v$'s or the class of $c_j$ repeats, and otherwise opens $W_j$. A *race* repeats the run from the first call, with $Y$, until $Y$ ends with all the columns. Draw one race per fork point in advance. Its first message is the reference, and its recomposed columns $W$ are $`\omega^{*}`$ if they are valid. If $Y$ can never end so, we fix no word.

The solver runs $Y$, and if it gets all the columns it runs the race and compares. A different message under one digest is a collision, and different columns solve Module-SIS, as in the proof of Theorem 16. A repeated class has probability at most $r$ times the mass of a class, for each second query. In the remaining case the node shows the reference message and $`v_i=W^i\psi^{*}`$, for the $W$ drawn in advance. If $W$ is valid, the node is true. If not, then $`\psi^{*}`$, or a late $\psi_i$, is a bad challenge for the first clause of validity that $W$ fails. That set of values of $`\psi^{*}`$ and the late seeds depends only on the race and the fork point, where none of them has been drawn. So its density counts once for each first query.

Each loop is entered only on the event that stops it. So by Wald's identity it costs, on average, what one trial costs from the same point. A trial is one run, with a Get at that run's parent if the node is needed, and the node's weight is the same in all trials from one point. Summed over the points, this is one run per query and the weighted parent Gets of one run. Hence $Y$ costs $1+r$ parent Gets and $r$ runs per query. The race costs as much again, and one run more. ∎

So Theorem 8 extracts a valid witness for every input of every merge on the path or in the tree. What such a witness shows at an input with no merge below it is up to the leaf.

#### What the reduction guarantees

At $Q=T$, the main term of Theorem 8 reaches 1 at $(\log_2\mathcal{W}-\log_2f)/2-1$ bits. [We evaluate this](../../code/recursion/release-then-absorb/symbol_bits.py) for Theorem 16's merge of two children on the same side, each with $2^{16}$ coefficients. We take 64-byte digests, $k=16$, $c_N=14$ and $\mathcal{W}=2^{186}$, the [core-SVP cost](../../conventions.md#lattices) of SIS in ML-DSA-65. For nested extraction we put the $f$ of the forking theorem, parts (a) and (c), into the same formula. Part (b) would add half a bit for paths fixed in advance. The last column is for a full binary tree of depth 12.

| | Path of depth 16 | Depth 64 | Depth 1,024 | All of 4,095 merges |
| --- | --- | --- | --- | --- |
| Nested extraction | 77 | 39 | 0 | 74 |
| With symbols | 85.1 | 84.2 | 82.2 | 82.5 |

The figures for a path take $\lambda$ near $L$, with $m=\lfloor 1.68\lambda/x\rfloor\ge 6$ at each level, at a price of $2^3$ to $2^7$ in $C$. There $\alpha=1.68/(m-2)$ is above $x/\lambda$, so the program computes $C$ and $f$ from these values, level by level. At these counts the other terms of the bound, apart from the final proof's error, are below $2^{-40}$. For depth 64, [Lean](../../lean/recursion/release-then-absorb/PotentialWeights.lean) checks the weights and that the bound, without the terms for void runs, is below 0.9 at $Q=T=2^{84}$ and $`\varepsilon^{*}\le2^{-129}`$, given the model's assumptions as hypotheses. The figures count $Q$ and $T$ after the factor $R=2$, so in the attacker's own time they are up to one bit lower. With 256-bit digests the same reduction guarantees 53 to 56 bits, again less up to one. The security proof's SVP call in dimension 256 is taken at its heuristic cost of $2^{75}$, and a provable algorithm in that dimension would make the bound vacuous. The call is made once, so any cost up to $2^{146}$ adds at most $2^{-40}$. Slide reduction needs SVP only in dimension 64, and keeps $\mathcal{W}$ with commitments of 7.7 kB in place of 5.1 ([the two-challenge merge](two-call-lattice-merge.md)).

The merge itself has $c_N=10$, which gives a quarter of a bit more. We take 14 to leave room for a leaf of six columns that opens and binds against Theorem 16's tight fractions, at the same Module-SIS bound. Such a leaf is an open problem. The lemma does not cover children on the wrong side, or nodes with a list of valid words.

The counts are for small witnesses. At $2^{16}$ coefficients, the history kept is [69%](../../code/recursion/two-call-lattice-merge/costs.out) of the size of the leaves. Larger witnesses raise $k=n_2$, and $\mu$ grows with $k$. For square matrices at depth 64, with the rank raised to keep $\mathcal{W}$, the program gives 83.2 bits at $2^{20}$ coefficients and 82.7 at $2^{22}$, where the term $CQ\zeta$ has risen to $2^{-14.6}$. At $2^{24}$, where $k=256$ and $\mu\approx 2^{-47}$, that term reaches 1 below $Q=2^{30}$, or $2^{73}$ at width 16.2, for every choice of $\lambda$. Beyond that size our directions $u_j$ run out.

#### Lifting on the child side

On the child side, lifting follows from the three conditions of the forking theorem, whose notation we now use. That theorem has visible messages, while here a node leaves only digests. So we first move the messages into the body.

**Corollary (messages inside the body).** In the setting of the forking theorem, let the messages $`\hat{m}_1,\ldots,\hat{m}_R`$ be part of the opening $o$. Let $\mathrm{Out}$ test that $`d_k=H(\iota,k,\hat{m}_1,\ldots,\hat{m}_k)`$ for all $k$, where $H$ is an oracle-free hash fixed by the key, with an injective encoding. Let $\mathrm{Vis}$, $`\mathrm{In}_i`$ and the set of named points read no $`\hat{m}_k`$. Suppose that the three conditions hold when a pair $(v,o)$ is read with $`\hat{m}_k`$ as its message of round $k$, and with these tests as $`\mathrm{Hs}_k`$. Count collisions of $H$ as solutions. Then the conditions hold with $m_k=d_k$ and $R$ more read items. So the theorem holds with $K=1$, and no conflict exists.

*Proof.* Let $`\mathrm{Hs}_k`$ say that $\tau_k=(d_1,\ldots,d_k)$. For each $k$, add a read item of binding round $k$ whose view is $`(\hat{m}_1,\ldots,\hat{m}_k)`$, certified if it hashes to $d_k$. Two different such views are a collision.

The certificate of any other item $j$ now also holds a prefix of length $b(j)$. This must hash to $`d_{b(j)}`$, and the view must be certified in the given sense under the state with that prefix. $`\mathrm{Open}_j`$ first compares all the messages, and Bind first compares the two prefixes. They return a collision if these differ, and otherwise act as given. So an opening family is also one in the given sense. $`\mathrm{Up}_i`$ finds all the messages among the views, and $`\mathrm{Bad}_k`$ finds the first $k$ among the views bound by round $k$. ∎

To place symbols in this setting, let the challenge $a$ and the tag form the further block of a node's last challenge. The parent's public input $x$ holds each slot's record, challenge $a$ and symbol, and $`\mathrm{In}_i`$ tests the child's check and its symbol. The run checks that the record and challenge in the named slot are those of the next node on the path, which gives the link condition.

**Lemma (lifting on the child side).** Assume the following.

- Every parent $p$ has at most $R$ rounds, $r$ columns and $\bar{\sigma}$ slots. It meets the hypotheses of the corollary, with no named points, with its body as the opening and with its check as $\mathrm{Out}$. $\mathrm{Vis}$ holds at needed nodes.
- Its first fork point fixes the record, challenge $a$ and symbol of each slot, in every continuation in which $p$ is needed. These are read as part of $x$, and $`\mathrm{In}_i`$ asks for a valid body of the slot's record that shows the slot's symbol.
- Each needed node below a parent is *held* by one designated slot of that parent, which shows the node's own record, challenge $a$, $\alpha$ and $\Psi$.
- A node's fork point is its last query, with only $a$ and the tag fresh, and a continuation is useful if the node is needed below a parent. Tops count as true, with their body as Get.
- $T$ also covers Read, Open, Up and the comparisons at one node, and $t_0$ covers Bind.

Then lifting holds for the nodes with a symbol, with

```math
c_N=(R+2)(1+r),\qquad\varepsilon^{*}=\bar{\sigma}\big(\max_k\varepsilon_k+r\mu'\big).
```

Here $\mu'$ bounds the mass of a class, and the maximum is over all types and rounds. The factor 2 in the last term of $f$ becomes $\max(2,\bar{\sigma})$. For leaves without a symbol, lifting remains an assumption.

*Proof.* We first define a procedure $X(p,i)$ that opens a slot. It runs only if $p$ is needed and slot $i$ holds a node. It stops if $p$'s Get fails, and otherwise takes the read items from the body. For each column it redraws $c_j$ alone at $p$'s last query, until the node there is needed, its slot $i$ holds a node, and its Get, called only then, succeeds. It then opens $W_j$. So $X$ ends with a solution, with a repeated class, or with all the views. A repeated class has mass $\mu'$ for each last query, slot and column. From all the views, $`\mathrm{Up}_i`$ gives a body or $\bot$.

Next, draw two kinds of races in advance.

1. At the fork point of a node $v$, repeat a continuation, with $X$ at the slot that holds $v$ there, until a body returns. Let $`\omega^{*}`$ be its word, or none if no body can return.
2. At each round-$`k`$ query of a parent and for each slot $i$, with all of challenge $k$ fresh, repeat a continuation with $X(\cdot,i)$ until $X$ ends with all the views and $`\mathrm{Up}_i`$ gives $\bot$. Let $`\hat{\varsigma}_k`$ be its views bound by round $k$.

A query contains its node's first query, so at most one needed node passes through it, and at round $k$ that node has the state $\Sigma_k$ fixed there.

The solver of $v$ runs $X$ at its slot. If it gets a body, it runs the first race. A different body is then a break. The same body makes $v$ true, since by $`\mathrm{In}_i`$ the slot's symbol is $`\omega^{*}a`$. If it gets $\bot$, it runs the $R$ races of the second kind. A differing view is again a break. Otherwise some challenge $k$ lies in $`\mathrm{Bad}_k`$ at $`\hat{\varsigma}_k`$. That set is independent of the challenge, and has mass at most $\varepsilon_k$ for each query and slot. The queries of all rounds number at most $Q$, which gives $`\varepsilon^{*}`$.

For the cost, every loop is entered only on the event that stops it, so it takes at most one trial on average. The weight $1+\Phi(v)$ is fixed by $v$'s first query, and also by $p$'s first query with the slot. With these weights, $X$ totals $1+r$ parent Gets and $r\bar{\sigma}CQ$ runs, one for each column, slot and last query. Each of the $R+1$ families of races repeats that total, which gives $c_N$. The races' own runs add $CQ$ for the first kind and $\bar{\sigma}CQ$ for the second, over all rounds together, and the tries add $CQ$. So outside the parent Gets, the runs sum to at most $\bar{\sigma}c_NCQ$. ∎

### Theorem 9: symbols for Merkle-based merges

Theorem 8 needs each node to have a unique witness, but a Merkle commitment to a noisy codeword fixes only a list of them. So we let the symbol be one evaluation of a polynomial that holds the witness. If some witness on the list matches the symbol in even a small share of reruns, then list decoding finds it.

*Setting.* An inner node is an oracle proof with Merkle-committed messages and outside challenges. Its witness $W\in\mathbb{F}^k$ packs the children's bodies. The first message should be a codeword from which $W$ is read linearly, so each codeword near the committed table gives one candidate for $W$. The children's Merkle paths are checked in the circuit with a concrete hash, so the extractor cannot read them from oracle queries. One block of the first challenge is a point $a$, and the symbol is $y=\sum W_ia^i$. The symbol is public and enters all later queries, and a later challenge batches it with the node's other claims. We also ask the following.

- A node's first query holds its level, circuit and parameters, the digest of its first message, and each child's digests, challenges, nonces, size and symbol. Each later query extends the one before. Levels fall strictly from parent to child.
- A node's size exceeds the sum of its children's sizes. This is checked outside the circuit, with a range check so that nothing wraps, for cut children too. So a cap on sizes bounds by $N$ the number of inner nodes below any node. Both $N$ and $k$ are maxima over the admitted circuits.
- The nodes to be extracted, which we call *wanted*, can be recognized efficiently. There is at most one for each first query. Each is either a *top*, whose body the final proof's extractor has returned, or has one designated parent, which is also wanted and records it in its first query. If that extractor fails, nothing is wanted.
- A node has $R$ rounds, messages of $\ell_1,\ldots,\ell_R$ symbols and at most $\sigma$ children. Rounds after the first may have grinding, as in [aggregation with outside challenges](native-challenge-aggregation.md), which we call *the aggregation page* in this section. A witness is *valid* if it holds, for each child, a body that passes the child's check against the record in the first query.
- Any first message determines a list of at most $\Lambda$ valid witnesses. For any messages fixed before their challenges, acceptance with no listed witness matching $y$ needs a bad challenge. Bad challenges number at most $\Gamma$ in expectation, over all the queries of a run.
- Digests and Merkle nodes resist collisions: expected time $t$ finds one with probability at most $t/\mathcal{W}$.

Let $T$ be the time of a run, with the final proof's extractor, and $D$ the time of one list decoding with its tests of validity.

**Theorem 9 (symbols with lists).** For $\alpha,\mu>0$, put

```math
n=8k(\Lambda/\alpha)^2,\qquad \eta=\exp\left(-\frac{k\Lambda}{3\alpha}\right),\qquad p_0=\frac{4n\Lambda}{\alpha|\mathbb{F}|},
```

and suppose that $c=(1-\mu)(1-\eta)-\alpha(N+1)$ is positive. Let $M=\sum_iM_i$, for any integers with $\sum_i\ell_i/M_i\le\mu$. The best choice is near $(\sum_i\sqrt{\ell_i})^2/\mu$. Against $Q$ queries, an extractor of expected time $T+Q(nT+D)$ finds the bodies of all wanted leaves, except with the final proof's error and with probability at most

```math
Q\eta+\frac{\Gamma+Qp_0+t/\mathcal{W}}{c},\qquad t=(1+M)\big(QT+\sigma Q(nT+D)\big).
```

From the bodies, Proposition 5 of the aggregation page extracts the leaves' witnesses, with $\sigma Q(nT+D)$ as its cost $C$, and its error adds to the bound.

Since $\alpha$ must be below $1/(N+1)$, the time grows as $N^2$, though not with the depth or the number of trees.

*Proof.* The extractor decodes each wanted inner node by itself. It reruns the attacker from the node's first query, its *fork point*, until it has $n$ samples $(a,y)$ from runs in which the node is wanted. It list-decodes them and keeps any valid candidate. Let $`P^{*}`$ be the probability of such a run from that point. The decoder is entered with probability $`P^{*}`$ and then makes $`n/P^{*}`$ reruns, so all decodings together take expected time at most $Q(nT+D)$. Call the point *strong* if $`P^{*}\ge p_0`$ and some valid $W$ matches $y$ in a share $\alpha'=\alpha/\Lambda$ or more of these runs, and *weak* otherwise.

At a strong point, each sample adds a new point of agreement with probability at least $3\alpha'/4$. [Sudan](https://doi.org/10.1006/jcom.1997.0439)'s list decoder needs more than $\sqrt{2kn}=\alpha'n/2$ of them, so by a Chernoff bound it fails with probability at most $\eta$. This gives the term $Q\eta$.

It remains to show that weak points are rarely wanted. We define a node's messages by tables, as in Section E of the aggregation page. Call a run *useful* for a node if the node is wanted and its body is in hand, from the final proof or from a fresh decoding of its parent. At each query of round $i$, draw in advance a table of $M_i$ useful reruns, and let it give the message whose symbols they open. By Claim 1 there, a useful run opens a position that is missing from one of its $R$ tables, without a collision, with probability at most $\mu$. If it misses none, it is accepted on the tables' messages. So it shows a collision, or a bad challenge, or a $y$ that matches the list of the first table.

Split $`P^{*}=P^{+}+P^{-}`$, where $P^{+}$ counts the runs in which the parent is strong or the node is a top. A run is useful with probability at least $(1-\eta)P^{+}$. So some listed witness matches with probability at least $(1-\mu)(1-\eta)P^{+}$, less the terms for bad challenges and collisions. But the first table is independent of the run, so at a weak point either this has probability below $`\alpha P^{*}`$, or $`P^{*}<p_0`$.

Sum over the weak points that a run reaches, and put $\Omega=\mathbb{E}\sum P^{+}$. Every weak node with a weak parent lies below a weak node that $P^{+}$ counts, so $\mathbb{E}\sum P^{-}\le N\Omega$. Hence $`c\,\Omega\le\Gamma+Qp_0+e`$, where $e$ is the expected number of nodes at which the run and its tables show a collision. And $\Omega$ bounds the probability that any wanted node is weak.

To bound $e$, make one run and pick one of its $Q$ queries uniformly. If it is the first query of a wanted inner node, fetch the body and draw the $R$ tables. This finds a collision with probability $e/Q$. Fetching the bodies of all the nodes separately costs $C\le\sigma Q(nT+D)$, and the tables of round $i$ cost $M_i(QT+C)$ in all, as in the proof of Proposition 5. So the expected time is at most $t/Q$, and $e\le t/\mathcal{W}$. ∎

As an example, take the aggregation page's ten-message wallet proofs with 512-bit Merkle nodes as the leaves. For the merge, take its merge proof with ten messages, in a shape for 8,192 hash calls. This takes 224 kB and is checked in 4,048 calls, so it can verify two proofs of its own shape. With a 24-byte symbol, $k$ is about $2^{14}$, and $\Lambda=61$ at the radius for which the shape is sized. Theorem 11 there gives the round errors, and we assume the list property above for this shape. At $Q=T$, [we compute](../../code/recursion/release-then-absorb/list_symbols.py) that this theorem and Theorem 1 of that page guarantee the following bits, rounded down, for a full binary tree.

| Leaves | 64 | 1,024 | 4,096 |
| --- | --- | --- | --- |
| Nested extraction | 50 | 5 | 0 |
| With symbols | 90 | 86 | 84 |

The figures give the final proof an error of $`Q\,2^{-128}+Q^2\,2^{-257}`$ and an extractor of time $2^{36}$, the aggregation page's estimate for its block proof. They do not charge $D$. For the two larger trees, that needs a decoder well below cubic time. At 4,096 leaves $n$ is about $2^{53}$, and the interpolating polynomial has degree $\ell=4\Lambda/\alpha\approx 2^{20}$ in $y$. The Kötter–Nielsen–Høholdt algorithm, as [Nielsen](https://arxiv.org/abs/1406.0053) states it, adds the samples one at a time and keeps one candidate polynomial for each degree in $y$. A candidate can be dropped once its weighted degree passes $\sqrt{2kn}$, so each has about $n$ terms at most, and the whole takes about $2\ell n^2\approx 2^{128}$ multiplications. Finding the factors and testing them takes fewer. This is below $nT\approx 2^{137}$, and charging it leaves the table as it is. Solving the linear system in $n^3$ steps would lower the last two counts to 73 and 61.

Each merge keeps 672 bytes and each leaf 368, and a merge proves its children's Merkle paths as plain recursion would. A subtree that is cut still counts toward $N$, and the theorem does not cover theft.

### Lemmas 11, 12 and Theorem 13: compiling hidden queries

We want a reduction that questions the prover about its committed columns and never rewinds it. It does not guess which oracle points will matter, but plants a question at every one (Lemma 11). Theorem 13 then reduces soundness to a game against an unbounded prover. In this section the $Q$ oracle queries may be quantum.

*Notation.* Let $R=\mathbb{Z}[X]/(X^d+1)$, let $q$ be any modulus, and let $A\in R_q^{n\times m}$ be uniform. We write $|\cdot|$ for the centered sup norm and $\Vert\cdot\Vert$ for the $\ell_1$ norm. A *row* is a vector in $R_q^m$, used as a linear function on columns.

*Planting.* Order the oracle points by *type*, meaning level and round, and let each return at most $k_0$ rows. For a statistical parameter $\kappa$, put $\tilde{m}=\lceil md\log_2 q\rceil+2\kappa$. For each type the reduction draws $B=SA+E_0$, whose $\tilde{m}$ rows are Module-LWE instances of rank $n$ with $m$ samples, uniform secrets and bounded noise. A planted row at the point $y$ is

```math
\rho^{\top}B+f(y),
```

where the *selector* $`\rho\in\{0,1\}^{\tilde{m}}`$ is drawn independently for each row. This has the form $s^{\top}A+e+f$, with the secret $s=S^{\top}\rho$, and we say that the row *asks* $f$. Let $\eta$ bound the noise $\Vert\rho^{\top}E_0\Vert$ for all $\rho$.

The row's *reading* on a column is the prover's value minus $s^{\top}$ times the commitment. If both come from a column $z$ with $|z|\le\beta$, then the reading is within $\eta'=\eta\beta$ of $f(z)$.

**Lemma 11 (planting everywhere).** Let $f(y)$ be efficiently computable from the query $y$, its challenge and nonce, and the secrets, selectors and rows of lower types, given the function $H$ of Lemma 12. Then the advantage in telling planted rows from uniform ones is, per type, at most

```math
4Q\sqrt{k_02^{-\kappa}}+\tilde{m}\,\mathrm{Adv}_{\mathrm{MLWE}}.
```

*Proof.* For uniform $B$ the subset sum $\rho^{\top}B$ is a universal hash, so each row is $2^{-\kappa}$-close to uniform on average. This oracle and the uniform one then each differ from a common oracle only on an independent sparse set of points. The one-way-to-hiding lemma, as in [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), says that quantum queries barely notice such a change, and gives $2Q\sqrt{k_02^{-\kappa}}$ for each. Now switch the rows of $B$ to Module-LWE one at a time. For this the reduction needs its own random function, or a quantum-secure PRF. ∎

*The lazy game.* Planting turns the protocol into the following game. We call it lazy because the prover never has to have a witness in mind.

1. In each round, the prover sends a message and declares some columns. The verifier sends a public challenge $c$ and $k_0$ blank slots.
2. A *tracker*, which plays the reduction's part, draws private randomness $\gamma$ and fills the slots with linear functions computed from its view.
3. The prover, which is unbounded, sees these functions and gives any readings that it likes.
4. After the last round, the prover shows a $Z$ with $|Z|\le\beta$. It is accepted if the protocol's visible check, which reads $Z$, holds, and each $f(Z_j)$ is within $\eta'$ of the readings for $f$, folded as the columns were.

A *view* lists the messages, challenges and readings, each $\gamma$, the earlier rows with their secrets and noise, the children's views and the public rows. A parent's first message, siblings included, counts as a message after each child's last view. The game is *$`\varepsilon`$-lazily sound* for an event $\mathcal{E}$ if some set of *doomed* views has these three properties, for every fixing of the secrets, noise and selectors.

- Every accepting play in which $\mathcal{E}$ holds enters the set.
- For every doomed view and next message, the probability over $(c,\gamma)$ that some readings lead out of the set is at most $\varepsilon$.
- At the end, no $Z$ is accepted from a doomed view.

The tracker's randomness has to be fresh at each oracle point, so the oracle supplies it through a nonce $\nu$. The next lemma lets that nonce be short, by taking $\gamma=H(y,\nu)$.

**Lemma 12 (short nonce).** Let $H$ be one truly random function held by the reduction, and let accepted queries have at most $\ell\ge\kappa$ bits. Let $\mathrm{Bad}(y)$ be a set of pairs $(c,\gamma)$ of probability at most $\varepsilon$, which depends on $H$ only at points below $y$. Let $\nu$ have $\log_2(1/\varepsilon)+\log_2\ell+4$ bits. Then, except with probability $2^{-\kappa}$ over $H$, for every $y$ the pairs $(c,\nu)$ with $(c,H(y,\nu))\in\mathrm{Bad}(y)$ have probability at most $2\varepsilon$.

*Proof.* That probability is a mean of independent values in $[0,1]$, one for each nonce and each with expectation at most $\varepsilon$. By a Chernoff bound it exceeds $2\varepsilon$ with probability at most $\exp(-16\ell/3)$. Take a union over the $2^{\ell+1}$ strings $y$. ∎

The lemma fails for a PRF, which may replace $H$ only outside this step. If a long nonce is acceptable, then taking $\gamma=\nu$ needs no $H$ and halves the first term of Theorem 13, since the prover is allowed to know every earlier $\gamma$.

*The compiled protocol.* The oracle $G(y)$ returns $c$, the nonce $\nu$ and $k_0$ uniform rows. The verifier recomputes them all, so none is sent, and $G$ occurs in no relation. For each declared column, the prover sends $U_j=AW_j$ and the column's value on every row. The verifier checks that $|Z|\le\beta$, that $Z$ matches the folded commitments and values, and that the visible check holds. A straight-line final proof under its own oracle, with error $`\kappa_{\mathrm{seal}}`$, may do this in its place.

Depth and history are capped. A query $y$ holds the parameters, the program, the statement, all messages, and all lower points with their $(c,\nu)$, listing shared nodes once. A point's level is its height in that history.

*The reduction.* It sorts the rows into ordered *families*, whose number grows as the depth times the number of rounds. Each family has its own $B$, and plays the part of a type in Lemma 11. A family's $f$ may read $\gamma=H(y,\nu)$ at the listed points, but the selectors, secrets and rows of earlier families only. The first $n_0$ families are planted without a guess, and $\Pr_0$ denotes probability in the resulting game. The other $n_1$ may depend on a guessed target $g$. For each $g$ there is an event $`\mathcal{E}_g`$ to be ruled out, and an event $\mathrm{Break}$ is set aside to be bounded separately. These events can be tested efficiently given the secrets of the first $n_0$ families.

**Theorem 13 (compiler).** For each $g$, suppose that an efficient tracker makes the game $\varepsilon$-lazily sound for $`\mathcal{E}_g`$ without $\mathrm{Break}$, and that it respects the order of families and agrees with $\Pr_0$ on the first $n_0$. Let $\Delta$ be the bound of Lemma 11 plus $`2\,\mathrm{Adv}_{\mathrm{QPRF}}`$, at a running time that includes expanding the rows of each queried history. Let queries and nonces have the lengths in Lemma 12, and let $Q$ count the queries of honest parties and the verifier too. Then every efficient event that needs no secret changes in probability by at most $n_0\Delta$ between the real game and $\Pr_0$. Under $\Pr_0$, acceptance with some $`\mathcal{E}_g`$ has probability at most

```math
\sum_g\left(16\varepsilon(2Q+1)^2+n_1\Delta+2^{-\kappa}+\mathrm{Adv}_{\mathrm{QPRF}}+\kappa_{\mathrm{seal}}+\Pr[\mathrm{Break}]\right),
```

where $\mathrm{Break}$ is measured in the fully planted game.

*Proof.* Switch the families in order, by Lemma 11. No planted row uses the secrets being switched, and the reduction samples for itself those that the events need.

In the last hybrid, fix $H$, all secrets and all selectors. The tracker's view at $y$ is now a function of $y$. An accepted history maps to a play of the lazy game through its readings, and the claims on $Z$ give the game's final check. If $`\mathcal{E}_g`$ holds without $\mathrm{Break}$, this play enters the doomed set, and by induction on the level it must leave it again. So at some listed point $y$, the answer $(c,\nu)$ lies in the set of Lemma 12. Finding such a point is a generic quantum search at density $2\varepsilon$, with two indicator queries for each oracle query. The search bound, in the form given by [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), gives the first term. ∎

Theorem 1 of [hidden queries for lattice folds](hidden-queries-lattice-folds.md) carries this argument out for one lattice merge. Part E of [the supplement](../short-proofs/release-absorb-proofs.md) proves three variants, under conditions stated there. In the first, the rows sit in a reference string, are seen before any message and use no $\gamma$. In the second, queries hold collapsing digests in place of messages, and $f$ reads no message. Both are in Theorem Cm. In the third, encrypted tags carry the tracker's state, so that the reduction need not expand whole histories (Lemma Tg).

### Proposition 14: how many hidden reads a lie needs

The merge of [hidden queries for lattice folds](hidden-queries-lattice-folds.md) spends many rounds of reads to chase one lie. Could a handful do? In a noise-free model, $k$ new reads before a challenge narrow the search by a factor of at most about $k+1$.

*The game.* A vector of $m$ entries over a field $\mathbb{F}$ should be zero, but is nonzero at an entry $g$. The reduction and the prover know $g$, and the verifier does not. A state consists of the challenges so far, a space $S$ of linear functions that the reduction has read, and the prover's values on them, a linear form $v$ on $S$. At the start, $S_0=\langle e_g\rangle$ and $v(e_g)\ne 0$.

In round $i$ of $\mu$, the reduction extends $`S_{i-1}`$ to $S_i$ by at most $k_i$ dimensions, a budget that holds in every play. The prover sees $S_i$ and extends $v$ to it. Challenge $i$ follows, with a distribution that depends only on earlier challenges. At the end, the challenges choose $L$ public rows with span $\Pi$, and the prover wins if $v$ vanishes on $`S_{\mu}\cap\Pi`$.

Fix $`0\le\varepsilon<1`$, and define *doomed* states backward. A final state is doomed if the prover has lost. An earlier one is doomed if the reduction has reads that, whatever the prover answers, make the next state doomed with probability at least $1-\varepsilon$.

**Proposition 14 (locality).** If

```math
L\prod_i(k_i+1)<(1-\varepsilon)^{\mu}m,
```

then for some $g$ the start is not doomed. That is, a prover passes each challenge with probability above $\varepsilon$.

This is Theorem 2(a) of that page, whose proof follows all possible lies at once and counts dimensions. Over finite fields of size at least $1/\varepsilon$, tensor products reach $L\prod(k_i+1)=m$ (part (b)). With one challenge, for example, arrange the vector in $L$ blocks of length $k_1+1$, and let the public rows apply one random combination to each block. The reduction reads the rest of the block that holds $g$, and the combination of a nonzero block vanishes with probability only $1/|\mathbb{F}|$. For smaller fields tightness is open, and catching every lie forces $\mu\varepsilon\ge|\mathbb{F}|^{-L}(1-L/m)$ (part (c)).

*Limits.* The error is counted per challenge, and a total error $\delta$ gives only $\varepsilon=\delta^{1/\mu}$. The proposition bounds only proofs that are statistically sound under one planting, with final rows independent of that planting. Any commitment sent after the first challenge must be counted among the reads. Proofs that rewind escape it. Whether it carries over to noisy rows is open, and such a bound would have to count bits, since one reading can pack several short entries.

### Lemma 15: the height test

How likely is a random combination of fractions to be a small integer? A denominator confines the coefficients to one coset of a sublattice, and a large entry confines them to a thin slab. Poisson summation measures both effects at once.

*Notation.* Let $R=\mathbb{Z}[X]/(X^d+1)$, with $d$ a power of two and fraction field $K$. For a vector or matrix $W$ over $K$, let $|\sigma W|$ be the Frobenius norm at the complex embedding $\sigma$. Then $`|W|^2=\frac{1}{d}\sum_{\sigma}|\sigma W|^2`$, over the $d$ embeddings, is the squared norm of the coefficients. The *denominator* of $W$ is the ideal $`\mathrm{den}\,W=\{x\in R:xW\text{ integral}\}`$, and the norm $NJ$ of an ideal is its index in $R$. The height at scale $b>0$ is

```math
H_b(W)=N(\mathrm{den}\,W)\prod_{\sigma}\left(1+|\sigma W|^2/b^2\right)^{1/2}.
```

Write $\rho_s(x)=e^{-\pi|x|^2/s^2}$. For a positive constant $c_0$ with $c_0^2>1/(2\pi)$, put $`C=c_0\sqrt{2\pi e}\,e^{-\pi c_0^2}`$ and $1+\epsilon=1/(1-C^d)$.

**Lemma 15 (height test).** Fix $W\in K^{n\times m}$, $y_0\in K^m$ and any $B>0$. Let the entries of the row $\psi\in R^n$ be independent exact discrete Gaussians of width $`s=c_0\sqrt{d}\,B^{1/d}`$, and put $y=y_0+\psi W$. Then $y$ is integral with probability at most $`(1+\epsilon)^n/\min(N(\mathrm{den}\,W),B)`$, and it is integral and of norm at most $\eta$ with probability at most

```math
\frac{(1+\epsilon)^n\,e^{\pi\eta^2/(sb)^2}}{\min(H_b(W),B)}.
```

We use $c_0=1/2$ and $d\ge 256$, where $\epsilon\le 2^{-22}$. The degree matters: at $d=1$, 16 and 64, the factor $1+\epsilon$ is about 17, 1.63 and 1.02.

At $c_0=1/2$ and $d=256$, the two bounds are Lemma 4 of [the two-challenge merge](two-call-lattice-merge.md), with $J=R$, $N_0=B$ and all weights $0$ or $1/(\tau b)^2$, where $\tau^2=ds^2/2\pi$. The proof there uses the values of $c_0$ and $d$ only in [Banaszczyk](https://doi.org/10.1007/BF01445125)'s tail bound. In general the scaled dual lattice has no vector shorter than $c_0\sqrt{d}$, and taking $r^2=2\pi c_0^2$ in that step gives the factor $1/(1-C^d)$. Its first step, Lemma 3(ii), is a special case that we also use: one entry of $\psi$ lies in a given class modulo an ideal $J$ with probability at most $(1+\epsilon)/\min(NJ,B)$.

The height is also the right measure for binding, because a fraction of small height has a short integral multiple.

**Lemma (clearing).** Let $v$ be a nonzero vector over $K$, let the ideal $`J\subseteq\mathrm{den}\,v`$ be prime to the modulus $q$, and let $Av=0$ modulo $q$. Then $Jv$ is a lattice of rank $d$ in the kernel of $A$, with determinant $`\det=NJ\prod_{\sigma}|\sigma v|`$. One call to a Hermite-SVP algorithm with factor $\gamma$ finds a nonzero vector of norm at most $\gamma\det^{1/d}$ in it. This solves Module-SIS if that norm is below $q$.

*Proof.* For $x\in J$, the vector $xv$ has length $|\sigma x|\,|\sigma v|$ at the embedding $\sigma$, which gives the rank and the determinant. An integral vector of norm below $q$ is nonzero modulo $q$ if it is nonzero. ∎

### Theorems 16 and 17: a merge with two challenges

If witnesses may be fractions of bounded height, a merge needs only two challenges, one for the height test and one for the fold. Each level tests its children's heights afresh, so the Module-SIS norm bound does not grow with depth. Theorem 1 of [the two-challenge merge](two-call-lattice-merge.md) proves a form of this directly, for trees verified outside any circuit, and that page has the costs and variants. Here we fit the merge to the forking theorem, with validity fixed at the first challenge, which is the form that Theorems 8 and 23 use.

*Tight fractions.* Take the notation of Lemma 15, with $d=256$ and $c_0=1/2$. Let honest witnesses be integral, with norm at most $\beta$. A Gaussian challenge stretches a norm by about $\tau=s\sqrt{d/(2\pi)}$. For two constants $a$ and $x$ and a cap $P$ on denominators, put

```math
b=a\beta,\qquad \eta^2=x\tau^2\beta^2,\qquad B=Pe^{dx/(2a^2)}.
```

Call $W$ *tight* if $`N(\mathrm{den}\,W)\le P`$ and $H_b(W)\le B$. By the two bounds of Lemma 15, a $W$ that is not tight passes the test with probability at most $(1+\epsilon)^n/P$.

*The relation.* An instance consists of an identifier, its node's digests, a commitment $U$, a seed for $\psi\in R^{n_1}$, and $u\in R^{n_2}$. A witness is a tight $M\in K^{n_1\times n_2}$, with denominator prime to $q$, such that $AM=U$ modulo $q$ (reading $M$ as a vector) and $\psi^{\top}M=u$ in $K$. Successive levels put the claim on alternate *sides* of $M$. The level, the side and all bounds come from a fixed table of identifiers, for cut children too, and $a,B,P$ are the worst over all admitted parents.

A child's seed carries that child's identifier, so it is an oracle point of lower level. An attacker might not have queried it by the time of the parent's first challenge. Such a seed is *late*, and the instance then counts as valid only with $M=0$ and $u=0$.

*The protocol.* Write child $i$'s witness in base $\kappa$ as $`M_i=\sum_j\kappa^jM_{ij}`$, with centered low digits.

1. The prover sends the children's full instances, commitments $`U_{ij}=AM_{ij}`$ that recompose to $U_i$, and a nonce.
2. The first challenge is the Gaussian vector $`\psi^{*}\in R^{n_2}`$.
3. The prover sends $`v_{ij}=M_{ij}\psi^{*}`$, with entries in $R$ and of capped length, and a second nonce. With $`v_i=\sum_j\kappa^jv_{ij}`$, the verifier checks over $R$ that $`\psi_i^{\top}v_i=u_i\psi^{*}`$ and $\sum_i|v_i|^2\le\eta^2$.
4. The second challenge gives independent uniform elements $`c_{ij}\in R`$, each with $w$ coefficients $\pm 1$ and the rest zero. Differences of distinct such elements must be units modulo $q$. At $w=27$ this holds for a prime $q>2^{27.1}$ that splits into eight primes of $R$, since a difference has field norm at most $`(2\sqrt{w})^d<q^{32}`$.
5. The output is the commitment $`\sum c_{ij}U_{ij}`$, with the claim that its value at $`\psi^{*}`$ is $`\sum c_{ij}v_{ij}`$, unreduced. The prover redraws the second nonce until the new witness has $`|\sum c_{ij}M_{ij}|\le\beta`$.

The final proof shows that the root's witness is tight and that its claim is exact. An integral witness of norm at most $\beta$ is tight, since its height is at most $(1+1/a^2)^{d/2}\le B$. The vector $`\psi^{*}`$ is expanded from the whole oracle point, by a sampler whose probabilities are at most $1+2^{-11}$ times the Gaussian's. It maps disjoint blocks of bits to coefficients by a table, so its distribution on a line can be sampled exactly, as Lemma 7 needs.

**Theorem 16 (merge).** Let the children's claims be on the same side, let digests resist collisions, and suppose that

```math
1.3\,\gamma\cdot 2\sqrt{2w}\cdot b\,B^{4/d}<q,
```

where $\gamma$ is the factor in Lemma (clearing). Then the node meets the three conditions of the forking theorem, for Module-SIS at the norm on the left. Bad challenges have density at most $(1+2^{-11})(1+\epsilon)^{n_2}/P$. At $w=27$, each of the $\binom{256}{27}2^{27}$ fold challenges is a class of probability $\mu\le 2^{-147}$.

So if Module-SIS is hard at that norm, which does not depend on the depth, then at capped depth and with the history kept the merge is a reduction of knowledge for tight witnesses. The security proof, and only the proof, makes one SVP call in dimension 256.

Completeness covers only integral witnesses of norm at most $\beta$. Take two such children with $N$ coefficients each, two digits in base 13, $w=27$, $x=2.5$ and $\beta=68\sqrt{N}$. Then each round passes with probability at least 1/5 per nonce, if $`\psi^{*}`$ is an exact Gaussian. The sampler lowers the first round's rate by less than $2^{-11}$.

*Proof.* There are two rounds, and the columns are the digits, with $b(j)=1$. The named points are the children's seeds, and $\mathrm{Out}$ is the relation above. So is $`\mathrm{In}_i`$, except that for a late seed it asks that $M=0$, $u=0$ and still $AM=U$. The next node on a path is one whose first point is the slot's seed and whose output is the slot's instance. So the link condition holds, for a late seed because 0 is tight and meets every such claim.

*Open.* Two tight answers $z$ and $z'$, to challenges that differ by $\bar{c}$ in $`c_{ij}`$ alone, give the view $`W_{ij}=(z-z')/\bar{c}`$. Its certificate is the answers and challenges. It is certified if the challenges differ, the answers are tight with denominators prime to $q$, and $`A(z-z')=\bar{c}U_{ij}`$, so that $`AW_{ij}=U_{ij}`$ modulo $q$. Neighbors share $`\psi^{*}`$ and the second message, so a view in an opening family also has $`W_{ij}\psi^{*}=v_{ij}`$ in $K$.

*Bind.* Two different views cross-multiply to a nonzero kernel vector with four terms, each a tight answer times a difference of challenges. Apply clearing with the product of the four denominators, and let $t_0$ be the time of that call. The four heights contribute $bB^{4/d}$ and the differences $2\sqrt{2w}$. The constant 1.3 bounds $(27/16)^{1/2}$, the supremum of $\sum t_k/\prod(1+t_k^2)^{1/2}$ over four terms. Lemmas 1(iii) and 2 of [the two-challenge merge](two-call-lattice-merge.md) give the details.

*Bad challenges.* $`\mathrm{Up}_i`$ tests $`W^i=\sum_j\kappa^jW_{ij}`$, which has $AW^i=U_i$, while $`W^i\psi^{*}=v_i`$ is integral and short. Take $\varepsilon_2=0$. The views and the first state determine the first clause that is false for some child, and $`\mathrm{Bad}_1`$ is the set of challenges under which the checks pass although it is false.

- If $W^i$ is not tight, then it has passed the height test.
- If $\psi_i$ was drawn earlier and $\delta=\psi_i^{\top}W^i-u_i$ is nonzero, then the check gives $`\delta\psi^{*}=0`$. For a Gaussian this has probability at most $s^{-d}$.
- If the seed is late and $(W^i,u_i)\ne 0$, then acceptance needs a nonzero $W^i$ or $u_i$ to vanish at $`\psi^{*}`$, or a fresh $\psi_i$ to solve one nonzero equation. This has probability at most $2s^{-d}$.

The last two are far below $1/P$, so the first case sets the density, for cut children too.

Completeness is Lemma 7(i) of that page, whose proof bounds the sum of the $|v_i|^2$. The sampler multiplies the first probability of failure by at most $1+2^{-11}$. ∎

The message $v_i$ can do one more job for free. A tight fraction has no large prime in its denominator, so it can be read modulo any ideal made of large primes.

**Theorem 17 (late opening).** In Theorem 16, let $\mathfrak{a}$ be an ideal such that every prime above it has norm above $P$, as certified by the table, and let $S$ be an $R/\mathfrak{a}$-algebra. A child may carry a further claim $e^{\top}M=u'$ over $S$, with $\mathfrak{a}$, $e$ and $u'$ in the first message. If the verifier also checks that $`e^{\top}v_i=u'\psi^{*}`$, then the theorem covers this claim, with the same error.

*Proof.* The new claim is the last clause of $`\mathrm{In}_i`$, for late seeds too. If the earlier clauses hold, then $W=W^i$ is tight. Its denominator has norm at most $P$, so it is prime to $\mathfrak{a}$ and the reduction of $W$ is defined. Suppose that $\delta=e^{\top}W-u'$ has an entry $\delta_l\ne 0$. Its annihilator is a proper ideal that contains $\mathfrak{a}$, and so has norm above $P$. Given the other entries of $`\psi^{*}`$, the check confines $`\psi_l^{*}`$ to one class of that ideal. By the bound for classes after Lemma 15, this has probability at most $(1+2^{-11})(1+\epsilon)/P$, since $B\ge P$. ∎

The ideal and the claim must be named before $`\psi^{*}`$, since afterward any $u'$ that solves the check would pass. Reading the entries as integers is unsound too. For example, $1/(1-X)$ has every coefficient equal to $1/2$, yet it is tight and passes the test in a few tries. Proposition 17 of [the two-challenge merge](two-call-lattice-merge.md) carries a similar fraction through a whole merge.

*Sizes.* Take the parameters for completeness above, with $P=2^{130}$, $a=3.17$ and $B=2^{176}$. We take the security proof's SVP call to be exact, at the heuristic core-SVP cost of $2^{75}$. [Blichfeldt](https://doi.org/10.1090/s0002-9947-1914-1500976-6)'s bound then gives $\gamma=5.65$. If this merge is the only type of parent, [we compute](../../code/recursion/release-then-absorb/merge_sizes.py) a Module-SIS norm of $2^{11.2}\beta$, or $2^{25.3}$ at $N=2^{16}$. There a 40-bit modulus needs rank 4, so a commitment takes 5 kB. We price the messages at the Gaussian width of that page's prototype, 16.2. This is more than the 12.9 that $B$ requires, which only lowers the errors and costs 1 kB. A merge then sends 36 kB, or 41 kB with a leaf's commitment, against 58 kB for a witness. (The prototype's encoding gives [41 and 59 kB](../../code/recursion/two-call-lattice-merge/costs.out), or 69%.) The $`v_{ij}`$ grow as $\sqrt{N}$, so a merge sends about 120 kB at $2^{20}$ coefficients and 1.4 MB at $2^{27}$. Section I of [the two-challenge merge](two-call-lattice-merge.md) has timings, weaker lattice reduction and a comparison with published folds. It also shows a forgery against a verifier that reads its bounds from the inputs in place of the table.

*Depth.* Along a path, the forking theorem's error term is below $2^{-129.9}Q$, and for all leaves part (c) multiplies it by $2^L$. The reduction's time matters more, since nested extraction triples it at every level. With four columns, two for each child, part (a) gives $f=64\cdot 3^{L-1}+22$ runs per query for a path that the run names. That is about $21\cdot 3^L$, and by part (c) all leaves take about $21\cdot 6^L$. With the formula under Theorem 8, work factor $2^{186}$ and 64-byte digests, [the guarantee](../../code/recursion/release-then-absorb/symbol_bits.py) is 88 bits at depth 1. At depth 12 it is 80 for a path and 74 for all leaves, and with 256-bit digests 51 and 45.

*Limits.* A child on the wrong side costs a level, or a third challenge with all commitments sent before it. If its node is not cut, a further block of its own last challenge will do (Part H of [the supplement](../short-proofs/release-absorb-proofs.md)). A verifier outside the circuit needs no range check. But a final proof over a finite field must range-check every $`v_{ij}`$, and at $2^{16}$ coefficients it is then cheaper to open the child.

*Extensions.* A joint norm check gives up to 680 columns one denominator (Lemma 12 of [the two-challenge merge](two-call-lattice-merge.md)). Quadratic constraints modulo a fixed ideal, all of whose primes have norm above $P$, then fold with the same two challenges, at the price of a one-child merge or a third challenge per leaf (Theorem 3 there). This needs every value of a fold challenge to be unlikely modulo that ideal, which Section F there shows in two cases.

Part H of the supplement sketches masking by rejection sampling, which needs a Module-SIS norm near $2^{40}$ and a secret nonce per attempt. The output still shows its level, so it is not [unlinkable to the proofs that it came from](../../goals.md#r18).

### Lemmas 18 and 19: soundness at twice the norm, and chained digits

These two lemmas make a lattice fold cheaper, one by lowering its Module-SIS norm and the other by sending fewer commitments. With answers of norm $B$ and challenges of operator norm $T$, cross-multiplying two fractions gives a kernel vector of norm $8TB$. Lemma 18 instead compares two answers to the same challenge, which differ by at most $2B$. That binds each answer but leaves many candidates for each column, so we add a *pin*: an early answer that singles out one of them.

*The protocol.* Fold challenges come from a set $C$, and have operator norm at most $T$. A *slope* is a quotient $\bar{z}/\bar{c}$ of a difference of answers by a difference of challenges that is a unit of $R_q$.

1. The prover sends all commitments $U_1,\ldots,U_k$. Nothing later changes $C$, $k$, $A$ or $B$.
2. The verifier draws a *row* $\phi$ from a family of $R_q$-linear maps from $R_q^n$ to an $R_q$-module. The prover sends the pins, which are its values $F_j$ on the columns.
3. Some public-coin *middle* rounds reduce a claim about the columns to an $R_q$-linear map $E$ and values $V_j$. They must have error $\varepsilon$, under their own condition that nothing wraps, for any slopes $W_j$ that are fixed before their first challenge and end with $V_j=EW_j$.
4. The verifier draws $c$ uniformly in $C^k$, independently of earlier challenges. The output claims that $Az=\sum c_jU_j$, $\phi(z)=\sum c_jF_j$, $Ez=\sum c_jV_j$ and $|z|\le B$.

Here $B$ is the bound that is proved for the extracted integral $z$. A mask with coefficient 1 may be committed in step 1, if its values are sent before $c$ and the middle rounds read neither its commitment nor its values.

**Lemma 18 (soundness at twice the norm).** For every $c\in C$, let $c-c'$ be a non-unit, zero included, with probability at most $\mu$ over $c'$. Let $\delta$ bound $\Pr[\phi(W)=\phi(W')]$ for distinct slopes. Then an extractor for the interactive protocol, with $k+1$ expected runs, outputs slopes $W_j=\bar{z}/\bar{c}$ with $|\bar{z}|\le 2B$ and $AW_j=U_j$ that meet the claim of the middle rounds. That claim reads $W$ modulo $q$, unless $q>8TB$. The error is at most

```math
\varepsilon+k\mu+k|C|\sqrt{\delta}+(k+1)\,\mathrm{Adv}_{\mathrm{MSIS}}(2B),
```

for a reduction that makes two expected runs.

*Proof.* Fix the state after the commitments, and call a challenge vector $c\in C^k$ a *point*. Make a table by drawing, independently for each point $c$, an answer $`z^{*}(c)`$ from the distribution of $z$ given acceptance at $c$. The reduction runs the prover once and, on acceptance, reruns it with the same $c$ until it accepts again, at an expected cost of one run. It finds a nonzero kernel vector of norm at most $2B$ with probability $`\nu=\Pr[\text{accept},z\ne z^{*}(c)]`$.

The extractor forks each $c_j$ in turn. Each forked point has the distribution of the first point, so all $k+1$ answers lie on the table except with probability $(k+1)\nu$. Unless a difference is a non-unit, $W_j$ is then one of at most $|C|$ candidate slopes at $c$, all fixed before $\phi$, and it has the value $F_j$.

Let $\gamma$ be the density of pairs of points that have distinct candidates with equal $\phi$, so that $\mathbb{E}\gamma\le|C|^2\delta$. Let $M$ be the density of points with a candidate of value $F_j$, and $m_a$ the density of those where the slope $W_a$ is the only one. Let $m_1$ be the largest of these, and put $r=M-m_1$. Then

```math
\gamma\ge M^2-\sum m_a^2\ge Mr\ge r^2.
```

Since $c$ comes last, $W_j$ differs from the heaviest slope with probability at most $\mathbb{E}\sqrt{\gamma}$. That slope is fixed before the middle rounds, so their error applies. ∎

Openings are not bound from one fold to the next, and the pins reveal one row of values.

Theorem 2 of [the four-challenge merge](four-coin-merge-node.md) counts pairs of challenges rather than candidates, and arrives at $\delta^{1/4}$ instead of $|C|\sqrt{\delta}$. To make the error per column $2^{-141}$ when $|C|=2^{140}$, either count asks for $\delta$ near $2^{-562}$. Lemma 4 of that page exhibits such rows. In degree 32 or 64 over a completely split 255-bit prime, with $n\le 2^{24}$, an $E$ that reads only what is pinned, and norms set as in that lemma, a pin costs 190 to 380 bytes per column and the row adds one challenge. We do not know if a shorter row is enough, or if $2B$ is optimal.

For one node, the same page's Theorem 3 gives the Fiat–Shamir version. It assumes that the node's messages and answer are sent openly, that each challenge is hashed from the parameters, the round number and all earlier messages, the first of which holds the commitments and whatever defines the relation, and that the middle rounds have round-by-round soundness. Its error contains a term $2\delta^{1/5}$ for each query and each column. Having $\delta^{1/5}=2^{-133}$ means $\delta=2^{-665}$, and pins of the sizes given above reach it. Its reduction reruns with the same $c$ by guessing the last query. This costs about $Q^2$ runs and leaves a third of the bits, not half. Is the cost only additive in the depth once challenges come from outside and outputs are exact? That question is open, and so are quantum provers and a hash inside the circuit.

*Chained digits.* To keep norms from growing, a fold first splits each of its $f$ children into two digits, which makes $2f$ columns. But the low digit of one child can serve as the high digit of the next, if we let digits be larger. In base 10, the children 47 and 23 become $47=10\cdot 4+7$ and $23=10\cdot 7-47$, with the three columns 4, 7 and $-47$. The last one is chosen so that every division comes out exact.

**Lemma 19 (chained digits).** For $z_1,\ldots,z_f\in\mathbb{Z}^N$ and a base $\kappa$, let $`s_{f+1}`$ be the centered residue of $\sum_i(-\kappa)^{f-i}z_i$ modulo $\kappa^f$, and let $`s_i=(z_i-s_{i+1})/\kappa`$. Then all $s_i$ are integral, $`|s_{f+1}|_{\infty}\le\kappa^f/2`$, and $`|s_i|\le(|z_i|+|s_{i+1}|)/\kappa`$. The commitments $D_i=As_i$ and $U_i=Az_i$ satisfy $`\kappa D_i+D_{i+1}=U_i`$, so only $D_1$ needs to be sent.

*Proof.* The congruence $`s_{i+1}\equiv\sum_{l\le i}(-\kappa)^{i-l}z_l`$ modulo $\kappa^i$ holds at $i=f$. Subtracting it from $z_i$ and dividing by $\kappa$ gives it at $i-1$. ∎

This is also Lemma 5 of [the four-challenge merge](four-coin-merge-node.md). When Theorem 16 uses it, $`\kappa W_i+W_{i+1}`$ opens $U_i$. Children then share columns, which the forking theorem admits at no cost. At $f=2$, $w=27$, $\kappa=11$, $\beta=619\sqrt{N}$ and $N=2^{16}$, [we compute](../../code/recursion/release-then-absorb/merge_sizes.py) that a merge keeps 30 kB instead of 36. In exchange, the witness grows by 40%, to 82 kB, and the Module-SIS norm from $2^{25.3}$ to $2^{28.4}$.

### Lemma 20 and Theorem 21: a short merge forgets

How many of its inputs' oracle points can the check of a short merged proof visit? The points are unpredictable, so the merged proof has to describe each one that is visited, and a counting argument limits their number. A check that avoids an input's points cannot tell how its challenges were made.

*Setting.* A holder of $(x,w)$ outputs a proof $o$, whose deterministic check queries a set $Y$ of points of $G$. An absorber outputs $(x',o')$, whose deterministic check queries a set $C$ of at most $q$ points. No circuit contains $G$.

Some points are common knowledge. They form a set $K=K_0\cup K(x)$, which can be enumerated and has polynomial size. Here $K_0$ is fixed, and $K(x)$ is computed from $x$ and includes the queries that compute it. The other points are *spread*: given $(G,x,w)$, any fixed point outside $K$ lies in $Y$ with probability at most $2^{-s}$, where $s>\log_2q$.

**Lemma 20 (short merges forget).** Let $k$ holders have independent randomness, given $G$ and all the $(x_i,w_i)$. Let $x'=(x_1,\ldots,x_k)$, and let $o'$ have at most $B=L_0+k\sigma$ bits. Then, for a uniform $i$, the set $C$ meets $Y_i$ outside $K$ with probability at most

```math
\delta=\frac{\sigma+1+(L_0+1)/k}{s-\log_2q}.
```

*Proof.* Fix $G$ and the $(x_i,w_i)$. There are fewer than $2^{B+1}$ strings $\pi$ that could be the merged proof, and each fixes a set $C(\pi)$. That set hits each of the $k$ inputs independently, with probability at most $p=q2^{-s}$. So $`\mathbb{E}\,p^{-\mathrm{hits}(\pi)}\le2^k`$. Summing over $\pi$ and applying Jensen's inequality gives $\mathbb{E}[\mathrm{hits}(o')]\log_2(1/p)\le B+1+k$. ∎

The bound is for large batches. At $\sigma=0$, $s=256$, $q=2^{20}$ and a fixed part $L_0$ of 100 kB, it is vacuous below 3,400 inputs. It extends to seed-only holders on distinct requests, if the absorber is efficient and their keys are distinct, jointly uniform and independent of $(G,x,w)$. We then replace the PRF first, and add $`k\,\mathrm{Adv}_{\mathrm{PRF}}`$.

*The consequence for zero-knowledge proofs.* Let instances $(x,w)$ be samplable without $G$, and let the holders' instances be independent samples. We need four error terms.

- An honest merge is rejected with probability at most $\gamma$.
- For $o$ there is a simulator that receives $x$ but no trapdoor, and that programs $G$ only at points outside $K$ queried by the check of its output. An efficient test given $x$ distinguishes the pair of the simulator's output and the programmed oracle from the pair of an honest $o$ and $G$ with advantage at most $\zeta$. The standard Fiat–Shamir simulator qualifies whenever no challenge point lies in $K$.
- The merge is an argument of knowledge for each of its inputs: whenever an efficient prover, on input a sampled $x$, produces with probability $\epsilon$ an accepted $(x',o')$ that includes $x$ among its statements, an extractor recovers a witness for $x$ with probability at least $\epsilon-\kappa$.
- Finding a witness for a sampled $x$, within the extractor's running time and with any trapdoor the extractor holds, succeeds with probability at most $\mathrm{Adv}$.

**Corollary (zero-knowledge proofs).** In the setting of Lemma 20, with an efficient absorber,

```math
\delta\ge1-\gamma-\zeta-\kappa-\mathrm{Adv}.
```

*Proof.* Define a prover that gets $x$. It draws a uniform $i$, puts $x_i=x$, and simulates $o_i$. Let $G'$ be $G$ with the simulator's answers written over it. The prover samples the other instances, and runs their holders and the absorber under $G'$.

Consider the test that does the same from a given $o_i$ and oracle, runs the checks of $o_i$ and of the merge, and passes if the merge is accepted and $C$ misses $Y_i$ outside $K$. On an honest proof it passes with probability at least $1-\gamma-\delta$, by Lemma 20, and so on a simulated one with probability at least $1-\gamma-\delta-\zeta$. When it passes, the check of the merge has asked no programmed point, so it accepts under $G$ too. The extractor then finds a witness for $x$ with probability at least $1-\gamma-\delta-\zeta-\kappa$, from a prover that was given only $x$. ∎

So when those four terms are small, the merge asymptotically keeps about $s-\log_2q$ bits per input or more. This needs knowledge soundness and a hard relation: if every statement is true, the empty merge is sound. Canonical unsalted proofs, tables of $G$ kept on the ledger, shared challenges and interaction all fall outside the setting.

*Further messages.* Unlinkability also forces the check to avoid a holder's points, since the holder can test for a hit. Could a longer conversation between holder and absorber make that safe? Take a seed-only holder that may be touched any number of times and queries a set $Z$ of points, those that made its instance and seed included. Suppose the following.

- The holder distinguishes an output made from its own session from one made from an independent seed's with advantage at most $e$. The other session's $C$ meets $Z\setminus K_0$ with probability at most $q2^{-s}$.
- $K_0$ has polynomial size, and the host can sample instances together with their seeds and their ledger, by an algorithm that may call $G$.
- An online rule tries to mark all the absorber's queries in $C\setminus K_0$, and none in $Z$. In every run with $C\cap Z\subseteq K_0$, it is right with probability at least $1/f$. Disjoint domain tags give $f=1$, if all points of $Z\setminus K_0$ carry the holder's tag and the absorber asks points with that tag only in $Z\cup K_0$.

**Theorem 21 (further messages do not help).** Under these conditions, let the merge have completeness error $\gamma$. Let it have a black-box extractor with error $\kappa$ and no trapdoor, whose main run uses an honest oracle. Then a host that resets the holder finds a witness with probability at least

```math
(1-\gamma-e-q2^{-s})/f-\kappa-\mathrm{Adv}_{\mathrm{bind}}.
```

The last term covers an $x'$ that only commits to $x$.

*Proof.* By unlinkability, $C\cap Z\subseteq K_0$ except with probability $e+q2^{-s}$. Define a prover against an oracle $G'$ as follows. It takes a private oracle that agrees with $G'$ on $K_0$. Under that oracle it samples an instance and a seed, with randomness that is a random function of $G'$ on $K_0$. It runs the holder and the absorber under the same oracle, and routes the marked queries to $G'$. If the rule is right, this has the distribution of a real run, and is accepted as often.

The host runs the extractor on this prover, which it emulates with $G$ as the private oracle, resetting the holder for each rerun. The main run agrees with $G$ on $K_0$, so the witness extracted is for the holder's statement. A rerun that changes $G'$ on $K_0$ gets an instance that the host made itself, which has the same distribution. ∎

The theorem says nothing if the host can find witnesses anyway, as when the device signs and the host proves knowledge of the signature. A holder that spot-checks random queries of the absorber makes $f$ exponential, and that case is open.

### Theorem 22: sharing challenges without state

A seed-only device $D$ and its host $H$ would like to answer the same challenges. The danger is that the host resets the device and steers one mask into two different challenges. So the device shows only salted hashes until it has verified the host's part, and we ask that the host's first message leave it just one way to pass.

*Setting.* In round $k$ the two parties contribute $a_k^D$ and $a_k^H$, neither of which reads the other party's part. The common challenges are $c_1,\ldots,c_r$, where $c_r$ is the last one that the device's reply uses. The device's part, including whether it aborts, is a function of the first request and the challenges. At any fixed challenges, an efficient simulator that holds no secret of the device gives it within distance $\zeta$. No circuit contains $h$ or $G$, requests are classical, and the PRF key is independent of all witnesses.

*The compiler.* With resets, the host's requests form a tree. Its *root* is the whole first request. The public part of the root holds the parameters, the statement, a label and $a_1^H$. The private part holds the firmware build, the key path and the inputs that the host supplies. A *node* of this tree is $\tau_k=(\mathrm{root},a_2^H,\ldots,a_k^H)$, and $`\bar{\tau}_k`$ is the same without the private part. Under separate tags, the mask is a PRF of the root, and $`\mathrm{salt}_k`$ is a PRF of $\tau_k$. Put

```math
d_k=h(\bar{\tau}_k,a_k^D,\mathrm{salt}_k),\qquad c_k=G(\bar{\tau}_k,d_1,\ldots,d_k).
```

Touch $k\le r$ returns $d_k$, and never branches on a secret. A last touch recomputes all the $d_j$ and $c_j$, checks the user's approval, and runs the verifier $V_H$ for the host's part. If a check fails it returns a plain refusal. Only otherwise does it open the hashes or report an abort, which opens nothing but counts as a release.

*The ambiguity game* measures the host's freedom. An attacker gets a fresh uniform challenge for each of $n$ nodes, by classical queries, where $n\le rq$ counts every node on a requested path. It also picks the $d_k$, and may query any oracle that $V_H$ reads, under disjoint tags. It wins by finding two paths under one root that $V_H$ accepts and that differ in $(a_2^H,\ldots,a_r^H)$. Write $`\mathrm{Adv}_{\mathrm{amb}}`$ for its probability of winning.

**Theorem 22 (sharing challenges without state).** Let the public part of the root hold all that the verifiers and the simulator read, and let one simulator serve every valid private part. Let the device test validity, with a verdict that can be computed efficiently from the request and the public keys. Give the simulator the public paths, the bits for validity and approval, and the pattern of equalities among roots.

Let $\ell$ be the smaller of the lengths of a salt and a digest, let each public root occur with at most $m\le n$ private parts, and put $p=m2^{-\ell}$. Let $Q$ include the device's own oracle calls. Then the advantage in distinguishing the device from the simulator is at most

```math
\mathrm{Adv}_{\mathrm{PRF}}+2n\zeta+\mathrm{Adv}_{\mathrm{amb}}+2np+E,
```

where $E=2Qp$ for classical oracle queries and $E=8(Q+1)\sqrt{p}$ for quantum ones.

*Proof.* Replace the PRF by a random function, and draw the salts in advance, indexed by $\bar{\tau}$ and the order of first touch. Collisions of salts or of digests cost $2np$.

We use the one-way-to-hiding lemma of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) twice. If two oracles differ on a set that each query, when measured, hits with probability $p$, then they can be distinguished with advantage at most $4(Q+1)\sqrt{p}$, or $Qp$ classically. The lemma needs a set that is fixed in advance, whereas salts are opened as the game goes on. So let $S$ hold all the inputs $`(\bar{\tau},\cdot,\mathrm{salt})`$ with a salt drawn for $`\bar{\tau}`$. Describe $h$ as a private function on $S$ and an independent public one elsewhere. The device reads the private function. A wrapper answers queries at opened salts from it too, and passes all other queries on. Requests are classical, so the wrapper knows which salts are open. Now answer the queries that are passed on from the public function alone. This changes answers only on $S$, and after the change a query that is passed on hits $S$ only by guessing one of at most $m$ unopened salts, with probability at most $p$. Each digest is then uniform and can be drawn in advance. Do the same for $G$, with the digests drawn for each $`\bar{\tau}_k`$ in place of the salts, and touched nodes in place of opened ones.

Now a touch returns a fresh digest and fixes a fresh challenge, and masks are read only at a release. Stop the game at a second accepted path under one root. Until then, each mask meets just one vector of challenges, which is independent of it, so we can simulate. In the simulated game, causing a stop is winning the ambiguity game. ∎

Against quantum queries the bound needs wide salts and digests. At $m=Q=2^{64}$, the term $E$ [is](../../code/recursion/release-then-absorb/term_sizes.py) $2^{-157}$ for $\ell=512$, and only $2^{-29}$ for $\ell=256$. The PRF key has to be wide too. Let the PRF be a random oracle under a uniform 256-bit key that is used only inside its inputs, and let $Q$ count queries to it. The same lemma, on the inputs that hold the key, gives $`\mathrm{Adv}_{\mathrm{PRF}}\le 4(Q+1)2^{-128}`$, or $Q2^{-256}$ for classical queries. At $Q=2^{64}$ the first is $2^{-62}$. No proof can bring it near $2^{-157}$, since a quantum search for the key, tested against an opened salt, succeeds with probability of order $2^{-128}$.

The game has one device. For several with independent keys, count $n$ and $m$ over all of them and take one PRF term for each. The theorem is about the device's secret. We have proved neither unforgeability nor hiding for the host, which also loses the ability to prove again without the device.

*Which host proofs are unambiguous?* Suppose that each root has at most one canonical path. Suppose too that every prefix off that path, or every prefix if there is none, is doomed, in the sense of round-by-round soundness, and is revived by a challenge with probability $\varepsilon_u$. Then $`\mathrm{Adv}_{\mathrm{amb}}\le n\varepsilon_u`$, provided that every challenge that $V_H$ reads belongs to a node. Later Fiat–Shamir challenges of error $\varepsilon$ add $Q\varepsilon$, or about $Q^2\varepsilon$ for quantum queries.

Sumcheck rounds on a polynomial fixed by the first request qualify. A Merkle root adds a term for collisions, and must fix a uniquely decoded word. Free nonces, free masks and digits checked only in the $\ell_2$ norm are all ambiguous. Parallel repetition does not lower $\varepsilon_u$, since a host can leave the canonical path in one copy alone. It is open whether the game can be bounded when the first message is an Ajtai commitment, and whether a hiding lattice host can share its fold challenge.

Could the device make sure of a later Merkle root by spot checks? The trouble is that a host can get a second root by changing one hash value deep in the tree. The next remark shows that, when the hash is used as a black box, nearly all of each distinct tree must be hashed again by someone else, if such changes usually pass.

**Remark (black-box hashes).** Let $z_1,z_2,\ldots$ be the honest host's distinct queries to $h$, over its whole life. Let its randomness fix a set $J$ of $N$ indices that it always reaches, take $j$ uniform in $J$, and let $h'$ be $h$ resampled at $z_j$. Run all parties under $h$ and under $h'$, with the same randomness. Let $\theta$ be the probability that three things hold:

- the runs have the same root, and the host sends the same messages to the device up to the root, and at any time to every party that the attacker cannot reset;
- the runs differ in $(a_2^H,\ldots,a_r^H)$;
- $V_H$ accepts both.

Let $q_V$ be the expected number of points indexed by $J$ that anyone but the host asks. Then an attacker that holds the host's randomness has $`\mathrm{Adv}_{\mathrm{amb}}\ge\theta-q_V/N`$, using twice the nodes of one run, restarts included.

*Proof.* Run the host under $h$ and then under $h'$, against parties that keep $h$. When the host is the first to ask $z_j$, swapping $h$ and $h'$ is an involution. The others ask $z_j$ with probability $q_V/N$, and otherwise the second path passes under $h$. ∎

The remark does not reach a Merkle root that the host has already sent, either to the device by the first request or to a party that cannot be reset, such as the chain. Nor does it reach a tree sent after the last challenge, or a list of hashes that the setup or the chain certifies once.

### Theorem K3 with quantum queries, and Theorem 23: extracting beside simulated proofs

A security proof often has to simulate the honest releases and, in the same run, extract from the attacker's. Merging makes this delicate. An honest Schnorr proof for $X_1$ and the attacker's own proof for $X_2-X_1$ together prove $X_2$, yet the attacker need know no witness for $X_2$. So we extract only a target's own component, along a path that has no simulated node. We first need a form of Theorem K3 in which it is easy to tell which points are programmed.

*Setting.* Take the setting of [Theorem K3](#theorem-k3-hiding-composes), one of the known results at the end of this appendix, with $n$ classical requests of at most $L$ attempts each. Oracle points are cumulative and tagged with their round. The first point shows an *identifier* in the clear, computed from the attempt's randomness and public fields. No value of the identifier has probability above $2^{-u}$, given the request, the witness and any output that does not release it. The simulator outputs every point that the released attempt asked, with its challenge. Its distance $\zeta$ is per request; if it is per attempt, read $nL\zeta$ for $n\zeta$. Put $p=nL2^{-u}$.

**Theorem K3 (with quantum queries).** The advantage against hiding is at most

```math
\eta=\mathrm{Adv}_{\mathrm{PRF}}+\mathrm{Adv}_{\mathrm{links}}+n\zeta+nLp/2+E,
```

where $`\mathrm{Adv}_{\mathrm{links}}`$ is the advantage against the hiding of the commitments to ports, and $E=Qp$ for classical oracle queries and $E=4(Q+1)\sqrt{p}$ for quantum ones.

*Proof.* Draw each attempt's randomness in advance, indexed by the public fields, which the point shows, and by the order of first use. Identifiers collide with probability at most $nLp/2$. Let each attempt read a private oracle, and let a wrapper answer points with released identifiers from that oracle. The points that show one of the identifiers drawn form a set fixed in advance, and a query that the wrapper passes on hits it only by guessing an unreleased identifier. So by the one-way-to-hiding lemma, used as in the proof of Theorem 22, routing all other queries to an independent oracle costs $E$. The holder's challenges are then fresh, so we can simulate. ∎

Against quantum queries the identifier must be wide. At $nL=Q=2^{64}$, the term $E$ [is](../../code/recursion/release-then-absorb/term_sizes.py) $2^{-30}$ for $u=256$ and $2^{-158}$ for $u=512$.

The advantages $`\mathrm{Adv}_{\mathrm{PRF}}`$ and $`\mathrm{Adv}_{\mathrm{links}}`$ cover all keys and all commitments together, so each is at most the number of these times the advantage against one. Their reductions must also supply the oracles, as must the reduction to the PRF in Theorem 22. [Zhandry](https://eprint.iacr.org/2012/076) shows that $2Q$-wise independent functions do this exactly for $Q$ quantum queries. Polynomials take time quadratic in $Q$. As [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) observe, that cost goes away if the advantages are taken over distinguishers that have a random oracle of their own.

Call extraction *local*, with error $`\varepsilon_{\mathrm{ks}}`$, if it yields a witness for the target's own component in the following game. Only the points on the target's path are answered by the oracle, and the attacker chooses all other challenges. Each parent's first message holds its children's output claims. Each node's points may also carry one bit of the prover's choice.

**Theorem 23 (extraction beside simulated proofs).** Let extraction be local. Let each first point hold the statement $x$ and a label $\ell$, and call a node *simulated* if its first point equals a released first point. Let statements, labels and validity bits be efficiently computable from public data. Consider an efficient event that names an accepted target whose $(x,\ell)$ was never released and whose path has no simulated node. Its probability is at most $`\eta+\varepsilon_{\mathrm{ks}}`$, plus the probability that, in the simulated game, it occurs and a witness is extracted.

*Proof.* The attacker, the simulator and the wrapper together form one algorithm that holds no secret. Its oracle takes, as the extra bit, whether the identifier was released. Programmed points extend simulated first points, so none lies on the path. The challenges of simulated siblings are strings that this algorithm chose. ∎

When is extraction local? Against classical queries, part (d) of the forking theorem gives locality for types that name no point. The merge of Theorem 16 does name points, those of its children. The next lemma covers nodes of that kind, provided that their soundness can be argued one child at a time.

Take the setting and notation of the forking theorem, with these changes.

- The oracle reads a further bit, as $G(\beta,y)$, and $Q$ counts calls under both bits.
- The named points are a union of sets $N_i(\Sigma_1)$, one for each slot. Both $`\mathrm{In}_i`$ and $`\mathrm{Up}_i`$ read the context only through $`g|_{N_i}`$ and $\Lambda_i=\Lambda\cap N_i$.
- The condition on bad challenges holds slot by slot. That is, there are sets $`\mathrm{Bad}_k^i`$ of mass at most $\varepsilon_k$, with $N_i$, $\Lambda_i$ and $`g|_{N_i}`$ in place of $N$, $\Lambda$ and $g$. If $`\mathrm{Up}_i=\bot`$ on an opening family of a pair valid under $g$, then $`(\rho_1,g|_{\Lambda_i})\in\mathrm{Bad}_1^i`$, or $`\rho_k\in\mathrm{Bad}_k^i`$ for some $k\ge2$.
- Along with a path, the run names bits $\beta_t$ and $`\beta'_t`$. The challenges of $p_t$ are $G(\beta_t,y_k)$. On $`N_{i_t}`$ its context is $`G(\beta'_t,\cdot)`$, and $y$ is late if $`(\beta'_t,y)`$ is first asked after $(\beta_t,y_1)$. The run has asked all these pairs. All other challenges and context values are strings that it chooses.

**Lemma (locality with named points).** In this setting, parts (a) to (c) of the forking theorem hold with $`2\varepsilon^{*}`$ in place of $`\varepsilon^{*}`$, if $i_t$ is a function of $y_1(p_t)$. Otherwise they hold with $`2\sigma\varepsilon^{*}`$, for at most $\sigma$ slots per node. No other term changes.

*Proof.* Put $\beta_t$ into the type of $p_t$, so that fork points are fresh pairs $(\beta,y)$ and the wrapper asks earlier points under the same bit. The procedures fork only at points of path nodes. The steps on correctness, symmetry, time and equal classes need only two facts about a context: a path node with its opening is valid under it, and the link holds in it. So those steps stand.

For a slot $i$ and a bit $\beta'$, let $`E_{s,\tau,i,\beta'}`$ be $`E_{s,\tau}`$ with $`\mathrm{Bad}_k^i`$, on the event that the run names $i$ and $\beta'$ at the node of $s$. Condition on $s$ and all the Conf sequences, and fix $\tau$, $i$ and $\beta'$. This fixes $\Sigma_k$, $N_i$, $\Lambda_i$, the views, and the challenges of the pairs $(\beta',y)$ asked before $s$. The other entries $G(\beta',y)$ with $y\in N_i$, and $\rho_k$, are independent, each with its own distribution, and $`\mathrm{Bad}_k^i`$ reads no value off $N_i$. So the event has probability at most $\varepsilon_k$ given $s$, and it is independent of the Pin sequence.

Now replace $`E_{s,\tau}`$ by the union of these events over $\beta'$, and over $i$ unless $y(s)$ fixes it. At the first Lift that fails, $`\mathrm{Up}_{i_t}=\bot`$, so the run is marked through $`(i_t,\beta'_t)`$. ∎

Suppose in addition that each $N_i$ holds only points of the child in slot $i$. The points named by the last slot are then the target's own, and count as on its path. Taking $`\beta'_t`$ to be that child's bit, extraction is local against classical queries. To apply Theorem 23, let a node's bit say whether its identifier has been released at the one time when the verifier checks the final proof. The path is read from that proof's extracted witness, and its error is taken on statements with these challenges.

The proof of Theorem 16 reads only $\psi_i$ for child $i$, as the lemma requires. The lemma does not cover a node whose bad sets read the challenge of a sibling off the path, and locality for chained states is open.

### Theorem 24: summing under own challenges

Suppose that each input $x$ has a *defect* $\delta(x)$, which is zero if the input is valid, and that a merge checks only $\sum G(x_i)\delta(x_i)=0$. Each weight depends on its own input alone, so an attacker can hash many false inputs and look for a subset that cancels. Over $`\mathbb{F}_{2^{256}}`$ this is easy: among the weights of 257 false claims with equal defects, linear algebra finds a subset that sums to zero. In large characteristic, a cancellation solves SIS, provided that the reduction can compute the defects. It divides each oracle answer by the defect, so that what remains is a sum of short preimages. With every defect equal to 1, the sum is LtHash, the lattice hash of [Bellare and Micciancio](https://doi.org/10.1007/3-540-69053-0_13), whose collision resistance also reduces to SIS.

*Setting.* Let $p$ be prime, and read $`\mathbb{K}=\mathbb{F}_{p^D}`$ additively as $`\mathbb{Z}_p^D`$. The oracle $G$ is uniform on $\mathbb{K}$, and $`A\in\mathbb{Z}_p^{D\times m}`$ is a random SIS matrix. Fix a batch size $n$ and a Gaussian width $s$, about 2.5 standard deviations as usual, with $`s\sqrt{nm}<p`$. Call $A$ *good* if it is onto and $s$ is at least twice the $\epsilon$-smoothing parameter of its kernel lattice, the width at which a Gaussian becomes nearly uniform modulo that lattice.

The defect $\delta(x)\in\mathbb{K}^t$ is deterministic, and can be computed efficiently when $x$ is first asked. The computation may use a trapdoor independent of $A$, such as a MAC key. It may call $G$, but only below $x$ in a fixed well-founded order. The count $Q$ covers the attacker's queries, its outputs and all the points reached recursively from them.

**Theorem 24 (computable defects add).** Suppose that an attacker finds at most $n$ distinct inputs $x_i$, not all of defect zero, with

```math
\sum_iG(x_i)\,\delta(x_i)=0.
```

Then a reduction solves $`\mathrm{SIS}_{D,m,p}`$ at norm $s\sqrt{nm}$. It loses an additive $O(Q\epsilon)+1/|\mathbb{K}|$ and negligible Gaussian tails, and its success is multiplied by the fraction of matrices that are good.

*Proof.* Choose a secret uniform $\pi\in\mathbb{K}^t$. For each input, draw a Gaussian $v(x)\in\mathbb{Z}^m$ and answer

```math
G(x)=Av(x)/\langle\pi,\delta(x)\rangle,
```

or answer uniformly if the denominator is 0. The answers are nearly uniform and independent of $\pi$. So a nonzero defect that the attacker chooses has a nonzero projection, except with probability $1/|\mathbb{K}|$. Projecting the attacker's equation onto $\pi$ gives $A\sum v(x_i)=0$, where the sum runs over the inputs with a nonzero projection. Given $G$ and $\pi$, the $v(x_i)$ are independent Gaussians on cosets of the kernel lattice, so their sum is short and nonzero. ∎

The proof extends to quantum queries, if $\delta$ is a fixed function that can be computed from the start and $Q$ counts each query's worst-case recursion. The term $O(Q\epsilon)$ becomes $64Q^2\epsilon$. Indeed, each $Av(x)$ is uniform except where an independent bit of bias $2\epsilon$ is set. By a bound of [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256), $2Q$ queries detect such bits with advantage at most $8\cdot2\epsilon\cdot(2Q)^2$. A $4Q$-wise independent function supplies the randomness.

The price is a large field. We size the SIS instance for block size 638, that of ML-DSA-65, by the core-SVP estimate. With $\epsilon=2^{-128}$, the best $m$, and a width $s\approx11.2$ at which half of the matrices are good, [we compute](../../code/recursion/release-then-absorb/sum_field.py) that a field element takes 1.2 kB for 64 claims and 1.9 kB for 4,096. The verifier still hashes every $x_i$. Schnorr defects $`\delta_0+c\,\delta_1`$ have an unweighted term, and need a second oracle.

The sizes of 1.2 and 1.9 kB are for classical queries, where the same argument makes the term $2Q\epsilon$. At $\epsilon=2^{-128}$ the quantum term $64Q^2\epsilon$ reaches $1/2$ at $Q=2^{60.5}$. A smaller $\epsilon$ costs little: at $\epsilon=2^{-264}$, which keeps the term at $1/4$ for $Q=2^{128}$, the same computation gives 1.25 kB and 2.0 kB. The larger price is time. If the $4Q$-wise independent function is a polynomial, its $2Q$ evaluations take $8Q^2$ multiplications, on at least as many bits as an element of $\mathbb{K}$. That is more than $2^{144}$ bit operations at $Q=2^{64}$, and passes $2^{169}$, the quantum core-SVP cost of the instance, near $Q=2^{76}$. The time is linear in $Q$ if the reduction has a random oracle of its own, or uses a PRF that is secure against quantum queries and adds its advantage.

### Proposition 25: carrying a false claim through a sum

Here we define our own lattice version of the last section's sum, and show when it can be forged. A lie confined to a few coordinates can be written modulo $q$ as a small fraction, with denominator $2^J$. If provers can shift those coordinates at will, the forger adds helper claims that also open to fractions, and rehashes each until its challenge clears a few more bits of the denominator.

*The merge.* Let $R=\mathbb{Z}[X]/(X^d+1)$, with $d\ge256$ a power of two. Let $q$ be an odd prime and $\Phi$ a common matrix over $R_q$. Each input leaves a *record* $r$, which passes an arbitrary visible check and has a target $T(r)$. An honest body is a $z$ with $\Phi z=T$ and $|z|\le\beta$. The record's challenge $c=G(r)\in R^t$ is Gaussian of width $s$, with variance $\tau^2$ per embedding. A set of at most $n$ distinct records is accepted with a body $Z$ of $t$ rows if $|Z|\le B$ and each row $\rho$ satisfies

```math
\Phi Z_{\rho}=\sum_ic_{i\rho}T_i.
```

The bound is set for the largest batch, with $`B\ge1.1\,\tau\beta\sqrt{nt}`$.

Call a set $F$ of coordinates *free* if, for every $\delta\in R_q^F$, a prover can output visibly valid records, under fresh nonces, with $T=\Phi(z+\delta)$ for some integral $z$ that it knows.

**Proposition 25 (carrying a false claim).** Let $F$ be free, and put $\omega=\sqrt{d|F|}/2$. Let a false statement have visibly valid records with $T=\Phi(z_0+\kappa)$, where $\kappa\in R_q^F$ and $|z_0|\le\beta$. Choose $J$ and $1\le g\le d$, put $h=\lceil dJ/g\rceil$, and suppose that $`h<n`$ and

```math
\beta+q\omega/2^J\le\beta\sqrt{n/2},\qquad s\ge\tfrac{1}{2}\sqrt{d}\,2^{g/d},\qquad h(|z|+\omega)^2\le n\beta^2/2,
```

where the last inequality must hold for the integral vector $z$ of every shifted record that the forger uses as a *helper*. Then, with $h$ helper records and about $h2^{gt}$ queries, a forger gets the false record accepted with probability about 0.17 or more.

*Proof.* Let $\pi=1+X$, so that $(\pi)^d=(2)$. Let $a$ be the centered lift of $2^J\kappa$. Modulo $q$, the false record opens to $z_0+a/2^J$, which has norm at most $\beta\sqrt{n/2}$. Helper $`j\in\{0,g,2g,\ldots\}`$ takes the shift $`\delta_j=[\pi^ja]_{2^J}/2^J`$, read modulo $q$, where the brackets denote the centered residue. As a fraction, $\delta_j$ has norm at most $\omega$.

Let $Z$ be the sum of these fractional openings, weighted by their challenges. Modulo integral vectors, $Z$ equals $Ea/2^J$, where $E$ starts as the false record's challenge $c_0$, and a helper with challenge $c$ adds $`c\,\pi^j`$. Helper $j$ rehashes until $E\equiv0$ modulo $\pi^{j+g}$ in all rows, which fixes $gt$ nearly uniform bits. In the end $E$ is divisible by $2^J$, so $Z$ is integral and meets the equations.

Given its predecessors, each challenge is a Gaussian on a coset of the ideal $(\pi)^g$. That ideal contains 2, so the coset is symmetric about 0 and the challenge is centered. By the Poisson step of Lemma 15, with $B=2^g$, the width $s$ smooths the ideal, so the cosets have nearly equal mass and the variance stays near $\tau^2$. The mean of $|Z|^2$ is therefore at most about $t\tau^2n\beta^2$. Markov's inequality gives success with probability about $1-1/1.1^2$. ∎

Theorem 2 of [message-free merges](message-free-merges.md) proves a form of this with exact constants. Helpers of norm about $\beta$ may fill only half of a batch, and $gt\le\lambda$ keeps the work near $2^{\lambda}$, at security parameter $\lambda$. So the forgery matters in batches above about $2tdJ/\lambda$ records. Since $`h<n`$, it costs at least $2^{tdJ/n}$, though that bounds only this one strategy. When the free coordinates are masks, the helpers' statements are true, so being able to decide falsity does not help.

Several designs lie outside the proposition, which says nothing about their soundness: a bound that scales with the size of the set, ternary challenges of fixed weight (which are constant modulo $1+X$), claims modulo a second large prime, and formats that reveal a short functional under a row drawn for each record.

### Lemma 26: how much height can cancel

The forger of Proposition 25 could steer each challenge separately. Suppose instead that two fractional witnesses $u$ and $x$ are both fixed before a challenge $c$ with $t$ rows combines them. To cancel an ideal $J$ of norm $NJ$ from the denominator, every row must land in one class modulo $J$. While that norm is small enough, this has probability at most about $(NJ)^{-t}$. The lemma treats the denominator and the size together, through the height $H_b$ of Lemma 15. Here $K$ is the fraction field of $R$, and $\zeta_K$ is its Dedekind zeta function.

**Lemma 26 (cancellation of height).** Let $d=256$, $\epsilon=2^{-22}$ and $`1<\theta\le t-2`$. Fix $u\in K^{t\times m}$ and $x\in K^m$, draw $c\in R^t$ from the exact Gaussian of width $s$, and let $w=u+cx^{\top}$. Put $\tau=s\sqrt{d/2\pi}$ and $k_0=d\log_2(s/8)$. Let $O$ stack $u$ and $x$, with $x$ scaled by $\tau$ only in the height's size factor. Then

```math
\mathbb{E}\,H_b(w)^{-\theta}\le(1+\epsilon)^t\left(\zeta_K(t-\theta)\,H_b(O)^{-\theta}+\zeta_K(\theta)\,2^{-tk_0}\right).
```

*Proof.* Let $`\mathfrak{D}=\mathrm{den}\,O`$, and let $J_c$ be the part of it that cancels in $w$. Two challenges with $J\mid J_c$ agree modulo $J$ in every row, and

```math
N(\mathrm{den}\,w)^{-\theta}\le\sum_{J\mid J_c}(NJ/N\mathfrak{D})^{\theta}.
```

The rest of $H_b(w)^{-\theta}$ is a product with one factor $(1+y)^{-\theta}$ for each complex place. So the term for $J$ is the weight $(NJ/N\mathfrak{D})^{\theta}$ times the mean of this product, counted as 0 unless $J\mid J_c$. Write each factor as a Gamma mixture of the functions $\exp(-\gamma y)$, and apply the Poisson step of Lemma 15 row by row. It bounds that mean by $(1+\epsilon)^t$ times the sum of two quantities: the product's mean under a continuous Gaussian divided by $(NJ)^t$, and $2^{-tk_0}$. Summing over $J$ with the weights gives the two zeta values.

For the continuous mean, take $f(y,a)=(A+|y|^2)^{-\theta}$ on $\mathbb{C}^t$, with $A=m_0+a$ for a constant $m_0>0$. Then $\frac{1}{4}\Delta f-\partial_af$ has the sign of $(\theta+2-t)|y|^2+(1-t)A$, which is not positive. So $f$ is a supersolution of the heat equation, and averaging $f(\cdot,0)$ over Gaussian noise of variance $a$ around $y$ gives at most $f(y,a)$. At a place $\sigma$, let $y$ list the components of the rows of $\sigma u/b$ along $\sigma x$, let $m_0$ be 1 plus the squared norm of the rest, and let $a=\tau^2|\sigma x|^2/b^2$. Then $f(y,a)$ is the factor of $H_b(O)^{-\theta}$ at $\sigma$. ∎

By Markov's inequality, $w$ rarely has a height far below both $H_b(O)$ and $2^{tk_0/\theta}$. The lemma takes exact Gaussians, so a sampler built on tables needs high precision.

### Theorems 27 and 28: supply integrity from pairs of transactions

Can a proof system that reveals only two transactions at a time show that a whole ledger creates no money? It can, because expectations add even when they are taken in different experiments. Theorem 27 pays for this with a factor of the largest value $V$, and Theorem 28 removes that factor. We then build the modes that both theorems assume.

#### The ledger and its modes

The ledger's whole history from genesis has $N$ transactions, with $N$ fixed in advance. Transaction $t$ has a public outflow $b_t$, where issuance counts as negative, and the verifier checks that $|b_t|\le aV$. *Inflation by $g$* is the event $\mathcal{W}$ that the history is accepted and $\sum b_t\ge g$.

A *slot* is the position in the ledger of a commitment, a nullifier or a *pad*, which is a dummy value. A note may have a different nullifier in each epoch. Its *first match* is the first slot that matches its nullifiers, in or after the epoch of its commitment.

A *view* is a witness for one transaction. It is *valid* if all of the following hold.

- It opens every slot that it owns. Its spends and outputs are exactly the owned slots that it opens as nullifiers and as commitments. There are at most $a$ of each, with integer values in $[0,V]$. A slot opened as a nullifier or a pad has value 0 as an output.
- Each spend names a slot $o$, opens the commitment there, takes its value from that opening, and is that note's first match.
- The total values spent and created satisfy $`b_t\le\mathrm{in}_t-\mathrm{out}_t`$.

We ask two things of the ledger.

- *Ownership.* The public data alone assign every slot to one view.
- *Location.* There is an efficient *locator*, which takes the public data, a key held by the reduction, a slot $o$ and an opening of it. Its output is the whole sequence of nullifiers, epoch by epoch, of every valid spend with that opening.

**Assumption (modes).** There are experiments, called modes $0$, $t$ and $(t,u)$, that output the public data with no view, with the view of $t$, or with the views of $t$ and $u$. Mode $(t,t)$ is mode $t$.

1. No test can tell two modes apart, from what both show, with advantage above $\varepsilon$. We ask this between modes 0 and $t$, and between mode $(t,u)$ and each of 0, $t$ and $u$. A test is a time-bounded algorithm that holds the locator's key, with enough time to check validity, run the locator and scan the public data.
2. In every mode and for each view that it names, acceptance with that view invalid has probability at most $\delta$. This includes any error in the walk over the epochs that proves a first match.
3. In mode $(t,u)$, two valid views show a *collision* with probability at most $\kappa$. One kind of collision is two openings of one commitment, or of one *key field*, the part of a note that commits to its nullifier key. The other is one string opened under two of the three *types*: commitment, nullifier and pad. For $t=u$ the collision lies within one view.

**Theorem 27 (supply from pairs).** For a ledger with ownership and location, under Assumption (modes), the probability $p$ of inflation by $g$ in mode 0 satisfies

```math
g\,p\le aV\left(N(2\varepsilon+\delta)+N^2(2\varepsilon+\kappa+\delta)\right).
```

*Proof.* Let $`\mathrm{in}_{tu}`$ be the value of the spends of $t$ that name slots of $u$. Let $`X_{ut}`$ be the value of the outputs of $u$ whose first match lies in $t$. By ownership and location, each is computed from the public data and one view. An invalid view gets $\mathrm{in}=\mathrm{out}=X=0$. Every expectation below carries the indicator of $\mathcal{W}$, and its subscript is the mode.

Moving $b_t$ from mode 0 to mode $t$, and allowing for an invalid view, gives

```math
\mathbb{E}_0\,b_t\le\mathbb{E}_t\Big(\sum_u\mathrm{in}_{tu}-\mathrm{out}_t\Big)+aV(2\varepsilon+\delta).
```

Moving $`\mathrm{in}_{tu}`$ to mode $(t,u)$ costs $aV\varepsilon$. There $`\mathrm{in}_{tu}\le X_{ut}`$, unless $u$ is invalid or a collision shows, which costs $aV(\delta+\kappa)$. Moving $`X_{ut}`$ to mode $u$ costs another $aV\varepsilon$. An output has at most one first match, so $`\sum_tX_{ut}\le\mathrm{out}_u`$ always. When we sum over $t$ and $u$, the outputs cancel and only the errors remain, while the left sides add up to at least $gp$. ∎

The figure of $2^{-111}$ in [the section on how little soundness a ledger needs](#how-little-soundness-a-ledger-needs) is $1/(VN^2)$ at $V=2^{51}$ and $N=2^{30}$. With $a=g=1$, errors of that size make the bound vacuous. Divided by $a$, [it becomes](../../code/recursion/release-then-absorb/term_sizes.py) $2^{-112}$ at $a=2$, and $2^{-123}$ if a transaction may have 4,095 spends. If $\kappa$ is the chance $T^2/2^{257}$ of a collision in an ideal 256-bit hash, over the $T$ calls of a mode, that term alone leaves 72 bits at $a=2$. The argument uses inequalities between integers, and does not carry over to sums modulo a prime. Nor does it cover burning of value.

*Ownership is necessary.* Create two notes of value $V$, and publish their two nullifiers beside three transactions, without saying which belongs to which. Each transaction withdraws $V$. Let each view claim one of the notes at random, and let any two views shown together claim different ones. All three errors are zero, and yet $V$ has been minted.

*Building a locator.* One way is to put $`\mathrm{Enc}_{K_0}(\mathrm{nk};r)`$, an encryption of the nullifier key, in the address and in the note commitment, and to have each spend recompute it. The public key $K_0$ is uniform, so in the real system nobody can decrypt. The proof switches $K_0$ to a real key, at the cost of one Module-LWE advantage $\varepsilon_0$, and the left side of the bound becomes $g(p-\varepsilon_0)$. Decryption must be correct for every $r$ that the relation accepts. With that condition, and the LWE block size of ML-DSA-65, [we compute](../../code/recursion/release-then-absorb/locator_size.py) a ciphertext of 1.6 kB. The instance has rank 4, $q$ near $2^{15}$ and binomial entries in $`\{0,\pm1\}`$. The block size is for the primal attack, and [further attacks](../../conventions.md#the-two-formulas) take more off so narrow a secret than off that of ML-DSA-65. Correctness for every $r$ fails for at most a fraction $2^{-127}$ of the real keys, which adds to $\varepsilon_0$.

The key $K_0$ [takes](../../code/recursion/release-then-absorb/term_sizes.py) 9.6 kB. If it is expanded from a seed, the switch needs an oracle that can be programmed at those fixed inputs and that appears in no circuit. Each spend must also prove 20 ring products, 2,304 range checks on the randomness and noise, and the rounding of 1,280 coefficients. With a hash commitment, every opening of a note hashes the ciphertext, at about 12 more calls of TurboSHAKE256 or 25 of BLAKE3.

#### Counting bit by bit

The factor $V$ appears because a rare event that involves a large value can hide one unit in an expectation. But if more value is spent than was created, then some bit position has more ones among the spends than among the outputs. Counting those ones is Theorem 27 with $V=1$. No mode sees enough to tell which position it is, so we let the ledger carry the counts in encrypted form.

Each transaction carries an additive Module-LWE ciphertext of $l$ counters, scaled by $\Delta$, where $l$ is the bit length of the enforced range of values. Counter $j$ is the number of its spends with bit $j$ set, minus the number of such outputs. A view is now valid only if it also shows admissible randomness under which the ciphertext encrypts these counts. Let $\eta$ bound the noise, for all admissible randomness. The counter key is uniform. The proof switches it to a real one, and the tests then hold its secret. Let $\varepsilon_0$ be the cost of this switch, plus that of the locator's key if it has one.

The transactions are the leaves of one public perfect binary tree, padded so that $N=2^h$. A node $\nu$ has $|\nu|$ leaves under it. It has a claimed outflow $b(\nu)$, which is $b_t$ at leaf $t$ and the public total at the root. It also has a ciphertext, whose *phase* $`\mathrm{ph}(\nu)\in\mathbb{Z}_q^l`$ is its decryption before rounding. The root's phase and outflow are always shown, and *opening* a node shows those of its children. Within a mode, a node's own phase and outflow are always the ones that its parent's opening shows. An opened node is *valid* if the children's phases add up to its own modulo $q$, and their outflows add up to its own over $\mathbb{Z}$. At a leaf, a valid view must also carry the ciphertext and the outflow $b_t$ that the parent's opening shows.

Call $\nu$ *good* if $`|\mathrm{ph}(\nu)-\Delta D|_{\infty}\le|\nu|\eta`$ for some integer vector $D$ with all $|D_j|\le a|\nu|$. We take $`2N\eta<\Delta`$ and $(2aN+1)\Delta\le q$, so that nothing wraps and $D=D(\nu)$ is unique. A leaf with a valid view is therefore good, and its $D_j$ is its counter $j$.

**Theorem 28 (no loss in the value range).** Take the hypotheses of Theorem 27, with these counters and this stronger notion of a valid view. Let each mode also show one opening of every node on the paths to its views. Let $\varepsilon$ cover the opened nodes too, and let $\delta$ also bound the probability of acceptance with a given opened node invalid. Put $x=\varepsilon+\delta$. Then the probability of any inflation is

```math
p\le\varepsilon_0+2Nx+2aN(h+1)x+8aN^2x+a\left(N(2\varepsilon+\delta)+N^2(2\varepsilon+\kappa+\delta)\right).
```

*Proof.* Call $\nu$ *bad* if it is not good, or if $b(\nu)>\sum_j2^jD_j(\nu)$. A valid leaf is not bad, and neither is a valid node without a bad child. So we can follow a bad root down the tree, reading each node in the mode of its leftmost leaf. Changing modes costs $\varepsilon$ at the root and $2\varepsilon$ at each right child, and validity costs $\delta$ at each node. Hence the root is bad with probability at most $2Nx$.

Otherwise inflation gives $\sum_j2^jD_j(\mathrm{root})\ge 1$. Let $`j^{*}`$ be the least position with $`D_{j^{*}}(\mathrm{root})\ge 1`$. It is a function of the public data and the key, so every mode can compute it. Put $`D=D_{j^{*}}`$, which we read at any node by rounding and clipping to size $a|\nu|$. Taking expectations over the remaining event, we see that its probability is at most $`\mathbb{E}\,D(\mathrm{root})`$. Moving this to the mode of the leftmost leaf costs $2aN\varepsilon$. Opening a node $\nu$ with children $c$ gives

```math
\mathbb{E}\,D(\nu)\le\sum_c\mathbb{E}\,D(c)+2a|\nu|x+2a|\nu|\Pr[\text{a child is not good}],
```

and the same walk as before bounds that probability by $2|\nu|x$. Sum over the inner nodes, using $\sum|\nu|=Nh$ and $\sum|\nu|^2\le 2N^2$. At a valid leaf, $D=\mathrm{in}-\mathrm{out}$ when each value is replaced by its bit $`j^{*}`$. So the proof of Theorem 27 applies, with $D(t)$ in place of $b_t$ and $V=1$. ∎

At $V=2^{51}$ this saves 48 to 51 bits for an inflation by one unit, depending on which error dominates. It saves 17 to 20 bits at $g=V/2^{20}$, and nothing on the expected amount minted. These are bits of error, not of the attacker's time $T$. With $\kappa=T^2/2^{257}$ as above, $a=g=1$ and $N=2^{30}$, the term in $\kappa$ alone [leaves](../../code/recursion/release-then-absorb/supply_bits.out) 98 bits, against 72 under Theorem 27. With [the quantum bound](../quantum-proofs/quantum-oracle-kit.md) $\kappa=\frac{8}{3}T^3/2^{256}$, it leaves 64 against 47.

The counters are large, because the conditions on $\Delta$ and $q$ force $q>4aN^2\eta$. Take degree 256, entries in $`\{0,\pm1\}`$, the worst-case noise bound and target block size that we used for the locator, no rounding, and $a$ from 2 to 4. A ciphertext needs only $l=51$ coefficients of its last polynomial. At $N=2^{30}$ [we compute](../../code/recursion/release-then-absorb/supply_bits.py) rank 19, $q$ near $2^{76}$ and a ciphertext of 47 kB for each transaction and each node. At $N=2^{20}$ it takes 25 to 26 kB. As with the locator's key, the noise bound fails for at most a fraction $2^{-127}$ of the real keys, which adds to $\varepsilon_0$, and a key that is expanded from a seed needs a programmable oracle that appears in no circuit.

The root's ciphertext stays on chain, hidden under Module-LWE, and the list of assets is fixed with the key. A cut needs the ciphertexts that it removes. An added encryption of zero counts as a leaf, so unbounded rerandomization would wrap around. Is there a form for many blocks under one key, with $N$ counted per block and a loss linear in the number of blocks?

#### Modes from two trees

The hash trees of [Hubáček and Wichs](https://eprint.iacr.org/2014/669) have keys that can be secretly *bound* at one index. The holder of the secret then reads that leaf from the root. So we hash all the views twice, under two such keys, and prove with a batch argument that both trees hold the same valid view at every index. Binding one key at $t$ and the other at $u$ gives mode $(t,u)$. Constructions of this kind are known from [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788) and from [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808).

*Tools.* We take both tools, which exist under LWE, in the form given in Lemma 5 and Section B of [the ranked-records ledger](../systems/ranked-records-ledger.md).

- Binding a uniform tree key at an index costs $\varepsilon_F$. Every opening of a root $rt$ at that index then shows $\mathrm{xt}(rt)$, which the key's secret computes.
- An index batch argument proves that $C(t;\cdot)$ is satisfiable for every $t$. Replacing its reference string by $\mathrm{TGen}(u)$ costs $\varepsilon_i$. Under that string, a proof is accepted with $C(u;\cdot)$ unsatisfiable with probability at most $`\varepsilon_{ss}`$.

*Data.* There are $m$ arrays, and transaction $t$ reads entry $t_j$ of array $j$. For Theorem 27, $m=1$ and the entries are the views. For Theorem 28, $m=h+1$ and the last array holds the views. Array $j\le h$ holds the openings of the nodes at depth $j-1$, with their children's ciphertexts and outflows, and $t_j$ names the ancestor of $t$ there. The root's ciphertext and outflow are ledger data, and tests get phases by decrypting.

The verifier computes a string $\omega$ from the ledger data. True entries pass a circuit $\mathrm{Chk}(\omega,t;e_1,\ldots,e_m)$ of preset size. Let $\delta_R$ bound the probability of finding ledger data, an index $t$ and passing entries with an invalid view or node.

*Construction.* The setup draws $2m$ uniform tree keys and the batch argument's string, independently of all other keys. That string comes from the argument's own generator, against which $\varepsilon_i$ is measured. (Section B.2 of [self-incriminating recursion](self-incriminating-recursion.md) has an instance where it is uniform.) A proof holds the roots $rt_j^1$ and $rt_j^2$ of each array under its two keys, and a batch proof. The circuit $C(t;\cdot)$ takes entries $e_j$ and paths, tests that both roots of array $j$ open to $e_j$ at $t_j$, and tests Chk. The keys and the proof count as public data.

Mode 0 is the real game, with the locator and counter keys switched as above. Mode $(t,u)$ binds the first key of each array at $t_j$, and binds the second at $u_j$ where $u_j\ne t_j$. It shows $\mathrm{xt}$ of the bound roots on acceptance, and $\bot$ otherwise.

**Lemma (modes from two trees).** Put $`\delta_0=\varepsilon_i+\varepsilon_{ss}`$. These modes meet Assumption (modes), and its extension in Theorem 28, with

```math
\delta=\delta_0+\delta_R,\qquad\varepsilon=3m\varepsilon_F+\delta_0.
```

Here $\delta$ covers each named view together with its path, and $\kappa$ is the probability of finding a collision in the ledger's commitments, key fields and types. All errors are for machines that draw the keys and run the attacker, the verifier, $\mathrm{xt}$, Chk and one test, once each.

*Proof.* Take any setting of the keys in which, for each $j$, some key of array $j$ is bound at $u_j$. Let Bad be acceptance while two roots bound at some $u_j$ show different entries, or the entries shown fail $\mathrm{Chk}(\omega,u;\cdot)$. The tree secrets decide Bad, so replacing the batch string by $\mathrm{TGen}(u)$ moves its probability by at most $\varepsilon_i$. Then $C(u;\cdot)$ is satisfiable on acceptance, except with probability $`\varepsilon_{ss}`$. In a satisfying input, $e_j$ is $\mathrm{xt}$ of every root bound at $u_j$, which excludes Bad. So Bad has probability at most $\delta_0$. This gives $\delta$ for either named view, and each node is shown only once.

Next we compare the modes. A test with values in $[0,1]$ is a distinguisher that outputs a bit of that bias. A key whose secret is not used for the output being compared can be bound or freed at cost $\varepsilon_F$, with the reduction drawing all other keys and their secrets. So on public data, modes $t$ and $(t,u)$ are within $m\varepsilon_F$ and $2m\varepsilon_F$ of mode 0. On the entries of $t$, mode $(t,u)$ is within $m\varepsilon_F$ of mode $t$.

For the entries of $u$, take the arrays with $u_j\ne t_j$. Free each first key and bind it at $u_j$, at $2\varepsilon_F$ each. Show the first roots' entries in place of the second roots', which changes the output only on Bad. Then free the second keys, at $\varepsilon_F$ each. We have reached mode $u$. Last, a machine that draws the keys of mode $(t,u)$ outputs any collision that $\kappa$ counts. ∎

At $V=2^{51}$, $N=2^{30}$ and $g=1$, the factor on $\varepsilon_F$ [is about](../../code/recursion/release-then-absorb/supply_bits.out) $a2^{113.6}$ in Theorem 27 and $a2^{69.9}$ in Theorem 28, where $m=31$. So with these modes the counters save under 44 bits on this term. The error $\varepsilon_F$ is itself a multiple of an LWE advantage, plus a statistical term (Lemma 2 of the ranked-records ledger). The proofs of the lemma and of both theorems run the attacker once, so they hold against quantum attackers if the tools do.

Ownership and location remain conditions on the ledger. Tree keys that are expanded from a seed again need a programmable oracle outside the circuits. One prover holds all the views of the whole history, $N$ is fixed at setup, and nothing is hidden or merged. The proof's size is polynomial in the security parameter, $\log N$ and the size of Chk, which must decide the first match over all epochs. If $\omega$ is all the ledger data and Chk tests validity, then $\delta_R=0$ but the proof is not short. If $\omega$ holds the roots of hash trees over those data, then entries also carry paths, and $\delta_R$ is a collision term.

#### When the modes can be rerun

If the reduction can rerun the prover on one fixed history, it can collect views from several runs, and the loss is much smaller.

**Proposition (independent reruns).** Let a classical state fix all statements and owners, and let the modes rerun from it. Let $\varepsilon$ and $\delta$ hold for any target chosen from that state, and let nullifiers be a function of the opening, efficient or not. Then the probability of any inflation is

```math
p\le\varepsilon+\delta+\sqrt{2N\,\mathrm{Adv}_{\mathrm{CR}}},
```

where $`\mathrm{Adv}_{\mathrm{CR}}`$ bounds the probability of finding a collision, of either kind, in $a+1$ reruns.

*Proof.* For a state whose outflows have a positive sum, let $r$ be the least probability, over all $t$, that mode $t$ gives an accepted valid view. For other states let $r=0$. Targeting that $t$ shows that $`\mathbb{E}\,r\ge p-\varepsilon-\delta`$. Valid views of all the transactions, drawn independently, always conflict on some spent opening, or the outflows would sum to at most 0. So running a uniform $t$, and then the owner of each slot that it spends, finds a collision with probability at least $r^2/N$. Average over the states. ∎

The target is an inefficient function of the state, so the keys and the batch argument's string must be drawn after the whole history is fixed. The proposition covers one final proof of all $N$ transactions, and not a chain that is proved block by block.

If the keys and the string are uniform, they can be hashed from the history by a programmable oracle that appears in no circuit. The attacker can then try $Q$ histories. Apply the proposition at each classical query, counting inflation only if the final proof uses that query, and add up: the bound is multiplied by $Q$. Take $N=2^{30}$, $a=2$ and $`\mathrm{Adv}_{\mathrm{CR}}=(3T)^2/2^{257}`$ for the three reruns. The last term then [gives](../../code/recursion/release-then-absorb/supply_bits.out) 110 bits without this factor, and 55 with it at $Q=T$.

### Lemma 29 and Theorem 30: testing integrality with short challenges

Lemma 1 tests the shortness of any vector at all, and in [the four-challenge merge](four-coin-merge-node.md) it spends a whole polynomial of challenge bits on each row. But there we know more. The extracted vector is a fraction with a small denominator, and the norm claims already bound its size over the reals. So it is enough to test that it is integral, and that takes only one more bit for each row. Part C of [the supplement](../short-proofs/release-absorb-proofs.md) has the proofs.

*Setting.* We take Sections E and F of the four-challenge merge. The ring is $R=\mathbb{Z}[X]/(X^{128}+1)$, with conjugation $`*`$, and the modulus $q$ is about $2^{40}$. Columns $s_j\in R^n$ are folded into a response of norm at most $\beta$, by ternary challenges of weight 36 and operator norm at most $\Theta=14$. A *view* of a column is a fraction $s=\bar{z}/\bar{c}$ over the fraction field of $R$. Its numerator has $`|\bar{z}|_2\le 2\beta`$. Its denominator is a difference of two fold challenges, so it is a unit modulo $q$, with operator norm at most $2\Theta$, $`|\bar{c}|_2\le 12`$ and $`|\bar{c}|_1\le\gamma=72`$. We write $\tilde{s}$ for the class of $s$ modulo $q$, which determines $s$ once $`8\Theta\beta<q`$. The *real norm* of $s$ is the norm of its rational coefficients. Each block of rows comes with a norm claim $h$, honestly $`\sum ss^{*}`$, whose size the verifier checks.

The fraction $1/2$ is small as a real number, but modulo an odd $q$ it is $(q+1)/2$, as large as a residue can be. Part (b) below is the same gap for any short denominator. It is known from the range proofs of [Couteau, Klooß, Lin and Reichle](https://eprint.iacr.org/2021/540) and of [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153).

**Lemma 29 (modulus gap).** (a) Take a block inside one column, with $`h+h^{*}=2\sum\tilde{s}\tilde{s}^{*}`$ modulo $q$. Let $h$ pass that merge's norm check, and let its inequality (W2) hold. Then the constant term of $h$ is the squared real norm of the block. For a block of bits, read $2s-\mathsf{J}$ in place of $s$, where $\mathsf{J}$ has all coefficients 1. (b) If $\bar{c}u\in R$ and $`|\bar{c}u|_{\infty}\le\nu`$, then either $u$ is the centered lift of $\tilde{u}$, or

```math
|\tilde{u}|_{\infty}\ge B^{*}=(q-\nu)/\gamma.
```

This is Lemma G of the supplement. In each part, an element of $R$ that vanishes modulo $q$ and is smaller than $q$ must be zero.

*The test.* It has three layers. The first slides one string of random bits along the $n$ tested rows, and so multiplies them by a Toeplitz matrix. If some entry is not integral, then with overwhelming probability one of the resulting sums is not, and by Lemma 29(b) that sum looks huge modulo $q$. The other two layers, which are like those of Lemma 1, find a huge value among these few sums.

Write $`R=\sum_{e<16}X^e\mathbb{Z}[Y]`$ with $Y=X^{16}$, and let $u[e]$ be coordinate $e$ of $u$. The signs $\sigma$ are public prefixes of the Rudin–Shapiro sequence, whose polynomials are small all around the unit circle. The challenge consists of bits $`x_0,\ldots,x_{n+D_0-2}`$, eight polynomials

```math
a'_e=\sum_{t<D_1}\sigma_t(\mathrm{bit}_t-\epsilon_e)T^t,
```

each with its own bits and one more bit $\epsilon_e$, and for each column a polynomial $a_j$ of the same form with $D_2$ terms. For an offset $m$, the output $y$ is computed modulo $q$ and unreduced in $T$:

```math
u_{jt}=\sum_i\sigma_{i+t}\,x_{i+t}\,s_{ji},\qquad w_{je}=\sum_{t<D_0}T^{2t}\left(u_{jt}[2e]+Tu_{jt}[2e+1]\right),\qquad y=m+\sum_{j,e}a_j\,a'_e\,w_{je}.
```

We take $(D_0,D_1,D_2)=(134,213,134)$. With $k$ columns, the challenge then has $n+135k+1845$ bits and the output has $8\cdot 613$ values. The weights still have rank one: each is a factor for the column times a factor for the position within it.

**Theorem 30 (integrality from short challenges).** Fix the views and any offset $m$. Let column $`j^{*}`$ have a tested entry outside $R$, and real norm at most $S$ on the tested rows. The other columns are arbitrary. Let $n\le 1360$, $\tau=2^{17.2}S$ and

```math
12\gamma(\eta+\tau)+2\beta\sqrt{n}<q.
```

Then, at these $D_0$, $D_1$ and $D_2$,

```math
\Pr\left[|y|_{\infty}\le\eta\right]\le 2^{-D_0}+2^{-D_2}+\tfrac{1}{2}(3/2)^{D_2}2^{-D_1}+2^{-140}<2^{-132.7}.
```

This is Theorem V of the supplement. The four terms pay for these events: all the sums $`u_{j^{*}t}`$ are integral; one of the two short layers hides a huge sum, counted as in Lemma 1 with the bits $\epsilon$ held fixed (two terms); and the integral sums before the first fractional one contribute more than $\tau$.

*Use in the merge.* Theorem W′ there shows that the four-challenge merge stays sound with this test and its condition on $q$ in place of Lemma 1 and that merge's condition (W1), where Lemma 29(a) supplies the bound $S$. In the layout computed there, with the value $\tau=2^{16.7}S$ that Theorem V allows for $n\le 1100$, the left side of the condition is $2^{38.1}$ at $q\approx 2^{40}$. With 390 rows and 10 columns, [the challenge takes](../../code/short-proofs/release-absorb-proofs/part_c.out) 3.6 kbit, against 61.6 for two layers of Lemma 1. An honest prover retries with a new nonce until $y$ is short. In exchange the output grows from 1,412 values to 4,904, and a body at its caps from 120 kB (Section H of the four-challenge merge) to 136.

The test covers only the integrality of views, so the first message must hold norm claims for every tested entry. All three layers must also come after the commitments, since the theorem fixes the views first.

### Lemma 31: joint tails

A random projection with entries in $`\{0,\pm1\}`$ rarely shrinks a vector by much, which makes it a test of shortness. When two projections are stacked, the simple analysis lets each be as unlucky as the error allows, and multiplies the losses. But if both come from one oracle call, then being that unlucky twice is far rarer than we need. We bound the whole lower tail of each layer, and then combine the tails.

This test comes from [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397), and from LaBRADOR, by [Beullens and Seiler](https://eprint.iacr.org/2022/1341). In PikkuFold, [Osadnik](https://eprint.iacr.org/2026/1809) proves the tail bound for one dense projection, also modulo $q$, by the Fourier argument that we use below and with the same two extreme cases as in our constants. PikkuFold also stacks projections, until the image is short enough to send in the clear.

*Notation.* A *trit* is 0 with probability $1/2$ and $\pm1$ with probability $1/4$ each. The Mahler measure $M(f)$ of a polynomial is the geometric mean of $|f|$ on the unit circle. For a standard normal $g$, put

```math
\Phi(\tau)=\sup_{s\ge 1}\mathbb{E}\left|\cos(\tau g/\sqrt{s})\right|^{2s},\qquad A_D(w)=\min\left(1,\ \inf_{\tau}e^{2\tau^2w}\Phi(\tau)^D\right).
```

The function $A_D(w)$ will bound the probability that $D$ rows multiply a squared norm by only $w$ or less, where the mean factor is $D/2$. It is never below $2^{-D}$. A *cell* is one integer entry of a vector, and a *bit cell* is one that is meant to hold 0 or 1.

**Lemma 31 (joint tails).**

- (a) *One layer.* Fix $x_j\in\mathbb{R}^m[T]$, not all zero, and an offset $o$. Let $u=o+\sum b_jx_j$, unreduced, where each polynomial $b_j$ has $D$ independent trits as its coefficients. Put $`\mu_j^2=\sum_lM(x_{jl})^2`$ and $\mu^2=\sum_j\mu_j^2$, so that $\mu=|x|$ when the $x_j$ are constants. Then $\Pr[|u|^2\le w\mu^2]\le A_D(w)$.
- (b) *Modulo $q$.* Let the $x_j$ be constants modulo $q$ with $|x|^2>e$, let $`P=we<(q/4)^2`$, and let $u$ have $n_o$ entries. Then $|u\bmod q|^2\le P$ has probability at most $A_D(w)$ plus the *wrap term* $2n_o\exp\left(-q^2/(16(e+4mP))\right)$.
- (c) *Two layers.* Let $u_1=L_1x$ and $u_2=L_2(u_1,v)$ modulo $q$, for layers as in (b) with $D_1$ and $D_2$ rows of independent trits. The further input $v$ is independent of $L_2$ and meets its own trits. Let $|x|^2>E$, and take $P$ and thresholds $e_1>\ldots>e_K$ below $(q/4)^2$. Put $a_0=1$ and $`a_k=A_{D_1}(e_k/E)`$. Then $\Pr[|u_2|^2\le P]$ is at most $`a_K+\sum_{k=0}^{K-1}(a_k-a_{k+1})A_{D_2}(P/e_{k+1})`$, plus the wrap terms of (b).
- (d) *Parity doubles the room.* Let $q$ be odd, let the verifier fix an integer $`0\le S'<q`$, and let $`s_0,\ldots,s_{p-1}`$ be among the bit cells of $x\in\mathbb{Z}^n$. Let $`|x|^2+\sqrt{n}|x|+2^{p+1}<2q`$. If $`\sum_{\mathrm{bits}}x(x-1)=0`$ and $\sum x(x+1)+2\sum 2^ks_k=2S'$ hold modulo $q$, where the sum of $x(x+1)$ leaves out the $s_k$, then both hold over $\mathbb{Z}$.

*Proof.* Parts (a) and (d) are Lemmas O and N in Part D of [the supplement](../short-proofs/release-absorb-proofs.md).

(b) If some entry exceeds $2\sqrt{P}$, then at each of $D$ outputs its trits 0 and $\pm1$ cannot both pass, which gives $2^{-D}$. Otherwise each $|x_j|^2$ is at most $4mP$. Take some of the $x_j$, of total squared norm in $(e,e+4mP]$, and fix the other trits into a centered offset. A trit $b$ has $\mathbb{E}e^{\lambda b}=\cosh^2(\lambda/2)\le e^{\lambda^2/4}$, so by Chernoff's bound the remaining sums stay below $q/4$, except with the wrap term's probability. An output that wraps then has a residue of at least $q/4$, and fails. So a pass modulo $q$ is a pass over $\mathbb{Z}$, where (a) applies with $\mu^2>e$.

(c) Sort $|u_1|^2$ into bins by the thresholds. If it exceeds $e_{k+1}$, then (b) bounds the second layer by $`A_{D_2}(P/e_{k+1})`$, with the trits that meet $v$ fixed into the offset. This bound grows with $k$, so summation by parts puts non-negative weights on the probabilities $\Pr[|u_1|^2\le e_k]$, which (b) bounds by $a_k$. ∎

For dense rows of trits, [note 000005](../../../000005-pq-voprf/writeup/app/construction.tex) proves a bound like (b) in Lean by a periodic Gaussian, with no wrap term. [Note 000001](../../../000001-threshold-ml-dsa/proofs/moulin-unaided-engine.md#3-tools) has the instance with 256 rows, $w=25$, $q\ge 4\sqrt{e}$ and error $2^{-136.6}$. Parts (a) and (c) extend such bounds to polynomial rows and to two layers.

*Constants.* The two extreme cases in $\Phi$, namely $s=1$ and $s\to\infty$, give $(1+e^{-2\tau^2})/2$ and $(1+2\tau^2)^{-1/2}$. At the values of $\tau$ that we use, [we compute in floating point](../../code/short-proofs/release-absorb-proofs/parts_d_e.py) that $\Phi(\tau)$ exceeds the larger of these by at most 0.00006, and we allow 0.00019. The rest follows from this bound. At error $2^{-133}$, one layer of 160, 192 or 256 rows guarantees $w=3.99$, 10.5 or 26.4, against means of 80, 96 and 128. The *loss* is the mean factor divided by the guaranteed one. [Here it is](../../code/recursion/release-then-absorb/joint_tails.py) for two layers, leaving out the wrap terms.

| Rows $D_1$, $D_2$ | Joint bound at $2^{-133}$ | Each layer at $2^{-134}$ |
| --- | --- | --- |
| 256, 256 | 7.5 | 24 |
| 192, 192 | 12.2 | 87 |
| 160, 256 | 23.5 | 103 |

No input from the prover may come between the layers' challenges, or it could search for a lucky layer one at a time. Part (d) bounds a ball centered at $-1/2$ in each cell, and it fails if the prover may send an odd total. The same tails give an $\ell_2$ form of Lemma 1, which is Theorem J in Part D of the supplement.

### Theorem 32: oracle claims resist accumulation

Lemma 20 says that a short merge cannot point to the oracle points of many inputs. Could we build, from a random oracle $G$, another oracle $O$ whose values can be checked without looking at those points? Only if $O$ hardly depends on them. Otherwise a cheater invents its own answers at the points that nobody will look at, and gets a false value of $O$ accepted.

**Setting.** The oracle $G$ is uniform and appears in no circuit, and any reference string is independent of it. Let $O(d)=C^G(d)$ for a public, efficient, deterministic algorithm $C$ that makes at most $q_C$ queries. Fix a recognizable set $K$ of *common* points, and let $Y(d)$ be the points outside $K$ that $C^G(d)$ queries. Let $\nu$ be the probability that resampling $G$ on $Y(d)$ leaves $O(d)$ unchanged. This measures predictability: someone who knows $G$ only on $K$ can make up the other answers, and gets $O(d)$ right with probability $\nu$.

The inputs $d_1,\ldots,d_n$ come from one samplable distribution, independently of $G$ and of each other. Given the reference string, $G$ and $K$, any fixed point lies in $Y(d_i)$ with probability at most $2^{-s}$.

An efficient accumulator maps the $n$ claims $c_i=O(d_i)$ to a string of $L_0+n\sigma$ bits, which includes a binding digest of the claims that does not use the oracle. A deterministic *decider* reads only this string, so it is not shown the $d_i$. It makes $q$ queries, and accepts honest strings except with probability $\gamma$. An efficient attacker has probability at most $e$ of getting a string accepted and opening its digest to claims of which one is false.

**Theorem 32 (oracle claims resist accumulation).** If $s>\log_2q$, then

```math
\sigma+\frac{L_0+1}{n}\ge(1-\gamma-\nu-e)(s-\log_2q)-1.
```

*Proof.* Fix $i$. An attacker runs $C(d_i)$, answering its queries outside $K$ with fresh random values. Let $G'$ be $G$ with those answers overwritten. The attacker computes all the claims and the string under $G'$, so they have the honest distribution. If the decider accepts under $G'$ and misses the overwritten points, then it accepts under $G$, where $c_i$ is false except with probability $\nu$. So an honest check must hit a point of input $i$ with probability at least $1-\gamma-\nu-e$. But by the count in Lemma 20, the expected number of inputs hit is at most $(L_0+n\sigma+1+n)/(s-\log_2q)$. ∎

For example, let the string keep nothing per claim, and take $s=\log_2q+3$, $n\gg L_0$, and small $\gamma$ and $e$. Then $\nu$ must be about $2/3$ or more, so $O$ is mostly predictable, on average over its inputs. The core of this argument appears in the impossibility results of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) for incrementally verifiable computation, and of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) for succinct arguments about a random oracle.

The condition that no point is queried often may look special. But we can arrange it for any algorithm, by learning the popular points first.

**Corollary (every algorithm).** For any $C$, let $K$ be the points queried in $\lambda 2^s$ preliminary runs of $C^G$ on sampled inputs. Then the bound holds with $q_C2^s\exp(-\lambda)$ added to $\gamma$, with $\nu$ taken for this $K$, and with $e$ taken for attackers that make $\lambda q_C2^s$ queries beyond an honest run.

*Proof.* Given those runs, $G$ is uniform outside $K$. At most $q_C2^s$ points are queried with probability above $2^{-s}$, and the runs miss each with probability at most $\exp(-\lambda)$. ∎

So soundness against $Q$ queries lets us take $s=\log_2Q-\log_2(\lambda q_C)$. The proof needs $G$ to be uniform outside $K$, and does not cover a set $K$ that is chosen by reading $G$ freely.

The dependence on $s$ appears to be nearly tight. As a sketch, take $O(d)=h(G(H_w(d)),d)$, for a concrete hash $h$ and a $w$-bit hash $H_w$. An accumulator keeps each $H_w(d_i)$ and proves the rest with a succinct argument. That costs $w$ bits per claim, at $s\approx w$ and $q=n$. We do not know whether a map that is unpredictable from far more than $Q$ points can be merged at $\log_2Q$ bits per claim.

Keeping more bits does not spare the decider its queries.

**Corollary (queries).** For a string of any length, and even if the decider is shown the claims,

```math
q/n\ge 1-\gamma-\nu-e-(n-1)q_C2^{-s-1}.
```

*Proof.* The same attacker gives the same lower bound on hits. Charge the hit on input $i$ to a queried point of $Y(d_i)$. A point that is charged again lies in an earlier $Y(d_j)$, and each pair of these sets meets with probability at most $q_C2^{-s}$. ∎

Now take the low-degree oracles of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383), or the arithmetized oracles of [Chen et al.](https://eprint.iacr.org/2023/587) A low-degree polynomial's value at $d$ can be interpolated from other points on a random line through $d$. So it cannot depend much on answers of $G$ that only $d$ would read.

**Corollary (low-degree oracles).** Let $P^G:\mathbb{F}^m\to\mathbb{F}$ be public, deterministic and stateless, and make $q_C$ queries. Let $O=P$, or, as in an arithmetized oracle, let $P(x,y,z)$ on bits test that $y=O(x)$ and that $z$ is its witness. Suppose that, except with probability $\eta$ over $G$, this test is correct and $P^G$ has total degree at most $D\le|\mathbb{F}|-2$. Then $\nu\ge 1-(D+1)q_C2^{-s}-2\eta$.

*Proof.* Let $a$ be $d$, or in the second case $d$ with its value and witness under $G'$. Take a uniform $v$ and $D+1$ distinct nonzero $t_j$. Each $a+t_jv$ is uniform and independent of $(G',K,d)$, so evaluating $P$ there under $G'$ meets the overwritten points with probability at most $q_C2^{-s}$. If no evaluation does, then $P^G$ and $P^{G'}$ agree at $D+1$ points of the line, and hence at $a$. ∎

Take $D$ polynomial and $K$ sampled as above, which lowers the bound on $\nu$ by $q_C2^s\exp(-\lambda)$, and let $2^s$ be a polynomial well above $(D+1)q_C$. Then any public, stateless realization of such an oracle from a uniform one, with the degree bound met exactly, can be predicted from polynomially many points read before $d$. This limits one way of building the oracles, and leaves the results proved in their models untouched.

**Limits.** Like Lemma 20, the bound on bits is vacuous for small batches. It says nothing against a $C$ that ignores $G$. There are also other ways to vouch for a value, such as having it signed or registering it on a ledger. A signer holds a secret and a ledger holds state, so both fall outside the setting, though registering each challenge costs a further message and a block.

### Theorem 33: few challenges from hashes

With outside challenges, every round of a proof leaves a digest on chain, and a sumcheck has many rounds. For repeated bit circuits, two tricks with polynomials replace the sumchecks, and leave one Merkle root and three or four challenges. Part A of [the supplement](../short-proofs/release-absorb-proofs.md) gives the protocol in full, with its final equation and its masks.

**Setting.** Let $`\mathbb{K}=\mathbb{F}_{2^s}`$, let $\mathbb{F}$ be an extension of degree $c$, and let $\mathbb{F}^{\circ}$ hold its elements of degree $f=sc$ over $`\mathbb{F}_2`$. The prover's *rows* are polynomials $U_i$ over $\mathbb{K}$ of degree below $k=ek_0$. It evaluates them at $n$ nonzero points with distinct $e$-th powers, and one Merkle tree commits to the columns of this table. A row splits into $e$ *strands*, $U=\sum_zX^zU_z(X^e)$, and each strand into $s$ binary *slices*.

The circuit has $m$ AND gates, its *lanes*, each placed at its own point of $\mathbb{K}$ so that we can interpolate across them. They repeat in every slice and at each of $k_0=\rho g$ positions, which stand for $g$ hash calls of $\rho$ rounds. Copy constraints gather bits into words, and affine equations relate the words. (The supplement calls these links and glue.)

The first trick evaluates a weighted sum of strands at a point of $\mathbb{F}$, in one message. The prover sends $\sum_iA_iU_i+\pi(X^e)R$, and the verifier checks this at the opened columns. The *multipliers* $A_i$ are short public polynomials, whose strands take the wanted weights as their values at the point. The row $R$ is a mask, and $\pi$ is the point's minimal polynomial. So when the verifier evaluates the message's last strand at the point, the mask drops out and the weighted sum remains. Binary multipliers commute with slicing, so they give this sum for every slice at once. The message has degree below $k$ plus the degree of $\pi(X^e)$.

The second trick checks all positions at once, through the constant term of $`a(\zeta T)\,b(1/T)`$, which is $\sum_j\zeta^ja_jb_j$. A committed quotient combines the lanes, and the degree tests are added into the same Laurent polynomial $S$. The prover sends $S$ without its constant term, which the verifier fills in by the first trick.

A cheater's table need not come from polynomials of low degree at all. As a test of proximity, the prover sends an early combination of the rows, the *pin*, whose coefficients are short polynomials drawn from seeds. It has degree below $k+r_0$. Suppose that it fits the table on at least $`A^{*}>k+3r_0`$ points. Then, except with probability $\varepsilon_0$ over the seeds, all rows agree there with fractions $P_i/D$ over $\mathbb{K}$, where $\deg D\le r_0$ and $`\deg P_i<k+r_0`$, and these depend only on the rows and those points. This is Theorem 1 of [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md), a relative of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). The degree tests in $S$ then show that the strands that matter are polynomials.

The four challenges are the pin's seeds, nine independent batching values, one evaluation point, and $t$ columns to open, one from each of $t$ equal parts of the table. The form with three challenges draws the first two together. The verifier rejects values of low degree, or that land on a lane's point. In the *base shape*, all lanes form one group and each point has its own message.

**Theorem 33 (few challenges from hashes).** In the base shape, let $`A^{*}`$ also be at least $r_0$ plus the largest degree bound of a message, let $t$ divide $n$, and put $\nu=(s+1)r_0$. An extractor that reads the committed columns, the seeds and the next message has the round errors

```math
\varepsilon_0,\qquad\varepsilon',\qquad\frac{2k_0+6\nu}{|\mathbb{F}^{\circ}|},\qquad\left(\frac{A^{*}-1}{n}\right)^t,
```

where $\varepsilon'|\mathbb{F}^{\circ}|$ is linear in the dimensions of the circuit and in $\rho\nu$. With three challenges, put $\kappa=k+2r_0-1$ and let $`A^{*2}>n\kappa`$. The first two errors are then replaced by $\varepsilon_0+\Lambda\varepsilon'$, where $`\Lambda=n(A^{*}-\kappa)/(A^{*2}-n\kappa)`$.

Suppose further that $e,c\ge 2$, $k_0\ge f+t$, $g>c$ and $e\rho>t$, and that the pin's mask is uniform of degree below $k+r_0$. Then the oracle proof has perfect honest-verifier zero knowledge on challenges that the verifier accepts and at which the unread mask coefficients have full rank on the opened points. Its simulator draws each message uniformly and solves the verifier's equations for the rest. Both tests read only the challenges, and the prover tries the next nonce if either fails.

These are Theorems A1 and A2 of the supplement, which has the proofs. With three challenges the prover pins its fractions after seeing the batching values, but it chooses from a list of at most $\Lambda$.

#### The shapes that we cost

The shapes below split the lanes into two groups, merge the messages for several points, or add mask rows, so none is the base shape. They need more conditions.

- The verifier must reject a merged message whose moduli are not coprime, since a part can no longer be read modulo its own.
- Lane groups need distinct points, and short shapes need further mask rows.
- A merged message scales each part by a cofactor, the product of the other moduli. Its inverse must move into the multiplier before an absorber can share weights.

Whether these shapes hide is open. In any shape, answering twice leaks, so a prover that can be reset must derive its randomness from a secret seed and its whole input, and always take the least valid nonce. Their soundness needs sharper constants.

**Lemma (sharper round errors; a sketch).** Use the notation of Part A of the supplement, with $\rho,\kappa_1,\kappa_2$ for its $R,\kappa,\kappa'$. So $\kappa_1$, $\kappa_2$ and $\theta$ batch the gates, copy constraints and affine equations. Among the other batching values, $r$ combines the lanes, $\zeta$ the positions, and $\eta$ is the point at which the words' slices are read. Let there be $`N_{\mathrm{cl}}`$ classes of copy constraints, and $N_g\ge 1$ affine equations, which are read on strands of width $e$. Let $V$ hold every strand that has a coefficient read at a weight containing $r$, $\kappa_1$, $\kappa_2$ or $\theta$.

Let the $m$ lanes form $n_g$ groups of at most $m_1$, with vanishing polynomials $Z_y$. Each group has its own $n_m$ mask rows per side, at weights $Z_y(r)r^i$ for $`i<n_m`$, and the shared quotient has degree below $m_1+2n_m$ in $r$. For fixed distinct nonzero $c_y\in\mathbb{F}$, group $y$ enters $S$ as

```math
\kappa_1Z_y(r)^{-1}\sum_ub_u\,a_y^u(r,c_y\zeta T)\;b_y^u\big(r,1/(c_yT)\big),
```

and is read at $c_y\zeta p$ and $1/(c_yp)$, where $p$ is the evaluation point. The verifier also rejects if one of these points lies outside $\mathbb{F}^{\circ}$, or if a message's moduli are not pairwise coprime. Let $`A^{*}>k+3r_0`$ be at least $r_0$ plus the largest degree bound of a message. Then the soundness part of Theorem 33 holds with

```math
\varepsilon'=\frac{(\rho+s)r_0+\max\big(|V|,\ \max(m+m_1+2n_m+k_0,\ N_{\mathrm{cl}}+2k_0)+N_g\big)}{|\mathbb{F}^{\circ}|},
```

and with error $\big(2k_0+2(2sn_g+1)r_0\big)/|\mathbb{F}^{\circ}|$ for the evaluation point.

*Proof sketch.* We follow the argument of Part A, with new counts and a step for merged messages. Let $\delta=\deg D\le r_0$. At any width, the strands of $P_i/D$ have a denominator $N$ of degree $\delta$ over $\mathbb{K}$. The slices have as denominator its norm $N_2$ to $`\mathbb{F}_2`$, of degree $s\delta$.

*The batching values.* The values at $\zeta^{\rho}$ need no slices, so poles exclude $\rho r_0$ values of $\zeta$ and $sr_0$ of $\eta$. The pinned fractions decide which of two cases applies, so we pay for the worse one. A strand that fails the degree test costs $|V|$. Otherwise look at the constant term, which the scalings $c_y$ leave unchanged. Times the vanishing polynomial of all lanes, the coefficient of $\kappa_1$ has degree below $m+m_1+2n_m$ in $r$ and below $k_0$ in $\zeta$, and it is nonzero at a lane with a false gate. The coefficient of $\kappa_2$ has degree at most $`N_{\mathrm{cl}}+2k_0`$, and those of the powers of $\theta$ have degree below $k_0$. Fix one nonzero coefficient. Off its zeros, there remains a nonconstant polynomial of degree at most $N_g$ in $\kappa_1,\kappa_2,\theta$.

*The evaluation point.* A strand has degree at most $k_0-1+r_0-\delta$ at infinity. So its numerator over $N$ has degree below $k_0+r_0$, and that of a slice over $N_2$ has degree below $k_0+sr_0$. Multiply the nonzero difference between the prover's $S$ and the true one by $N(T)\prod_yN_2(c_y\zeta T)N_2(1/(c_yT))$. The product is a Laurent polynomial with exponents from $-k_0-sn_gr_0$ to $k_0+(sn_g+1)r_0$. Exclude its roots, and the at most $(2sn_g+1)r_0$ nonzero roots of the multiplier.

*Merged messages.* Take a merged message that equals its true value, and reduce it by one modulus $\pi(X^E)$. The mask and the other parts vanish. The denominator $D$ is a unit, away from the poles. The cofactor is a unit by the verifier's check, whether its inverse is applied on reading or inside the multiplier. The quotient ring is free over $\mathbb{K}[X^E]/\pi(X^E)$ on $1,\ldots,X^{E-1}$, so strands and slices are read as before. ∎

The lemma does not cover shapes with $`k_0<64`$, which read the affine equations at another width.

#### Costs

Take a spend of 288 TurboSHAKE calls, spread evenly over $s=16$ slices, so that $\rho=12$, $g=18$ and $k_0=216$. There are two lane groups and just under $2^{16}$ points, and $|\mathbb{F}|=2^{128}$. [A script](../../code/recursion/release-then-absorb/few_challenges.py) lays out the circuit, evaluates the lemma's errors, and counts bytes and hash calls.

| | Three challenges | Four challenges |
| --- | --- | --- |
| $e$; $r_0$; $t$; $`A^{*}`$ | 8; 107; 44; 11,845 | 7; 178; 26; 3,538 |
| Rows | 442 | 506 |
| Round errors before grinding, in bits | 108.1; 114.2; 108.6 | Over 128; 113.6; 113.5; 109.2 |
| Arities of the five Merkle levels below a layer of $t$ nodes | 4, 4, 4, 5, 5 | 4, 5, 5, 5, 5 |
| Upload | 101 kB | 83 kB |
| Hash calls to absorb | 717 | 561 |

From counts of operations and timed kernels, [we estimate](../../code/recursion/release-then-absorb/few_challenges_times.py) 3.3 and 2.6 ms to absorb the two forms, 225 and 159 ms for the wallet, of which grinding takes 104 and 29, and 0.35 and 0.31 ms per input for a validator. Reaching $2^{-128}$ takes 14 to 20 bits of grinding in a round. With three challenges the seeds, the batching values and the grinding bits must all come from one oracle answer on the whole first query.

What does so short a history guarantee? We evaluate the bound of Theorem 41 for one role at $Q=T$, with an oracle distinct from every other hash, and take Assumption (multicollision level) at the best $k$, which lies between 3 and 10. With three challenges and one truncated digest for each, we estimate that the reduction guarantees 58 bits at 48 bytes on chain. Collisions among 32-byte Merkle nodes then set the limit, and 64 bytes give only 59. With nodes of 42 bytes, 64 bytes give 78 bits, for 905 hash calls and 3.6 ms to absorb. With four challenges, 64 bytes give 51 bits, or 55 with 8 bits of grinding in the first round. These counts are for the proof system alone, and 256-bit hashes inside the statement cap them at 59. The spend also checks a device's challenge hash in its circuit, so spend authority remains heuristic.

The counts suppose, without proof, an absorber that proves the products in the verifier's final equation and keeps nothing more. And the final proof costs as much as the digests do, or more. The cross-prover batcher's batch proof takes 0.17 kB per input at 4,096 inputs, and 0.6 to 0.73 kB at 1,024, or 0.06 kB under a second proof (Appendix C).

Few challenges also mean a larger upload than the 59 kB of [the hash baseline](#the-hash-baseline). A spend of 640 BLAKE3 calls, fewer than that baseline's 826, would take 103 to 128 kB here, and 3.2 to 4.2 ms to absorb. The cross-prover batcher is a closer match. By the script's count, the smallest four-challenge shape is 2 to 10% smaller than the batcher's wallet proof from 224 to 512 hash calls, and 4 to 10% larger at 1,024.

### Theorems 34, 35 and Lemmas 36, 37: advice against work

Rebuilding a proof's weights seems to take a pass over a large public table. How much of that pass can the prover take over? Theorem 34 gives a lower bound for a lone linear checker, by means of a prover that plays honestly for the wrong table. Theorem 35 and Lemma 36 show how a merge can use advice, and Lemma 37 bounds what the challenges themselves cost.

Let $\mathbb{K}$ be a finite field. A proof's *record* holds the identifier of its circuit, its statement and its digests. The *challenge word* $\kappa\in\mathbb{K}^k$ is whatever the verifier computes from the record and the oracle, outside the circuit. The *features* $f\in\mathbb{K}^L$ are fixed functions of the released values, with $f_0=1$. A proof is valid if its link holds and

```math
\langle u(\kappa),f\rangle=0,\qquad\text{where}\quad u_s=\sum_cT[c,s]\,e_c(\kappa).
```

Here $T$ is a table with $S$ nonzero entries. The index $c$ splits into groups, and $e_c$ is a product with one factor for each group. Given the link and the oracle, the results of this section need no computational assumption.

**Theorem 34 (advice times sketch).** Let $T\in\mathbb{K}^D$ be a variable. Draw $\kappa$, $f$ and the prover's own further challenges $\rho$ independently of $T$ and of the checker's hidden randomness $\omega$, which can be sampled and includes all other proofs. Suppose the following.

- The claim is $v=\varphi\cdot T$ with $\varphi=\varphi(\kappa,f)$, and $`\Pr_{\kappa,f}[\varphi\cdot\Delta=0]\le\varepsilon_0`$ for each fixed $\Delta\ne 0$.
- The other sent elements that depend on $T$, and that the checker reads under some $\omega$, form a vector $m=HT\in\mathbb{K}^l$, where $H$ is a function of $(\kappa,f,\rho)$.
- Each check has the form $\beta v+\gamma\cdot m=\Psi\cdot T$, where $\beta$, $\gamma$ and $\Psi$ are functions of $(\kappa,f,\rho,\omega)$. The vector $\Psi$ lies in a space $`W_{\omega}`$ that has dimension at most $c$ and a computable basis.
- The honest prover passes for every $T$, at all values of $(\kappa,f,\rho,\omega)$.

If $`tc<D`$, then an efficient prover passes with a false $v$ with probability at least $1-(l+1)/(t+1)-\varepsilon_0$. So an error below $1/(l+2)-\varepsilon_0$ forces $(l+1)c\ge D$.

*Proof.* The prover imagines $t$ checkers, with randomness $\omega_1,\ldots,\omega_t$. Together they read fewer than $D$ dimensions, so some $\Delta\ne 0$ is orthogonal to all the $`W_{\omega_j}`$. The prover plays honestly for the table $T+\Delta$, which shifts $(v,m)$ by $\delta=(\varphi\cdot\Delta,H\Delta)$. This fools every imagined checker, and we show that the real one is unlikely to test anything new.

Completeness for every $T$ gives $\beta\varphi+\gamma H=\Psi$, so a check passes exactly when $(\beta,\gamma)$ is orthogonal to $\delta$. Fix $(\kappa,f,\rho)$, let $`\omega_{t+1}`$ be the real checker's randomness, and let $U_j\subseteq\mathbb{K}^{l+1}$ be the span of the vectors $(\beta,\gamma)$ under $\omega_j$. Then $U_1,\ldots,U_t$ are orthogonal to $\delta$. At most $l+1$ of the $t+1$ spaces can stick out of the sum of the others, since one protruding vector from each would form an independent set. The spaces are exchangeable, so $`U_{t+1}`$ sticks out with probability at most $(l+1)/(t+1)$. Otherwise the prover passes, and its claim is false unless $\varphi\cdot\Delta=0$. For the last statement take $t=l+1$. ∎

Freivalds' check, in [the section on weights](#weights-advice-against-work), attains the bound. One entry of its advice follows from $v$, so $l+1$ is the number of rows and $c$ is the number of columns.

For the check $\langle u(\kappa),f\rangle$ we have $\varphi=e(\kappa)\otimes f$. If some feature other than $f_0$ is fixed, or is a bit, then $\varepsilon_0\ge 1/2$ and the last bound is vacuous. The theorem also says nothing about an absorber, which can use fast matrix products across a batch. A checker can escape it by probing an encoded table, by holding a commitment to the table, or by one round with a shared challenge. And if $T$ lies over a subfield of index $e$, as a lattice key or a wiring by zeros and ones does, then checks that are linear over the subfield obey only $e^2(l+1)c\ge D$.

In a merge, we split the table's index as $c=(b,c')$, so that $`e_c=e[b]\,e'[c']`$. The advice for proof $i$ is the list of partial sums that leave $b$ free:

```math
h_i[b]=\sum_{c',s}T[b,c',s]\,e'_i[c']\,f_{i,s}.
```

To *contract* $T$ at a point $\beta$ is to evaluate its multilinear extension in $b$ there, which leaves a smaller table indexed by $c'$ and $s$.

Our setting is a merge of a type in the sense of the forking theorem. The merge's first state holds the records of the proofs being merged, and the oracle points of those proofs are its named points of level 0. This makes each $\kappa_i$ a function of the first state and the context. To check its leaves, the merge runs a sumcheck over $i$ and $s$ on the claim $\sum_i\alpha_i\langle u_i,f_i\rangle=0$. Its own messages are visible, and the challenge of the fold comes at the end.

We shall run these rounds on other weights. A *weight rule* gives a table $`W_{i,s}`$ and a value $y$, as functions of the state and the context before the first sumcheck round. The *open merge* for a rule runs the sumcheck on $`\sum W_{i,s}f_{i,s}=y`$. It takes the value $w$ of the multilinear extension of $W$ at the end point from the prover's next message, and reads $W$ nowhere else. It may also have *inserted* rounds, before the sumcheck or between $w$ and the last challenge. Their messages are hashed like the others and bind no item, and only the weight rule reads them or their challenges. The merge itself is the rule $`W_{i,s}=\alpha_iu_{i,s}`$, $y=0$, with $w$ checked directly. We ask three things, which are (Ad1) to (Ad3) in Part F of [the supplement](../short-proofs/release-absorb-proofs.md), in the terms of this page.

1. *Features come first.* Each $f_i$ is a function of record $i$ and of views of items whose binding round is at most that of the challenge $\alpha$, which precedes the sumcheck. $`\mathrm{Up}_i`$ returns $\bot$ if $\langle u_i,f_i\rangle\ne0$, and is otherwise a map $`\mathrm{Up}_i^0`$. For all values of the $\langle u_i,f_i\rangle$ that are not all zero, the $\alpha$ that make the sum vanish have mass at most $`\varepsilon_{\alpha}`$.
2. *Opening reads no weight.* For every weight rule and any inserted rounds, the open merge meets Open and Bind, with the same algorithms and certificates.
3. *Soundness for any weights.* For every weight rule and any inserted rounds, there are bad sets as in the third condition, of the merge's own masses and empty in the inserted rounds. For an opening family of a valid pair, if no challenge is bad and $w$ is the true value, then the claim is true of the views and no $`\mathrm{Up}_i^0`$ returns $\bot$.

**Theorem 35 (uncommitted advice).** Take such a merge. Let each index group of $e$ be a tensor of factors that are affine in $\kappa$, and let the merge's own challenges meet a term of $T$ only as one scalar per equation. Replace the check of the leaves by the following steps, in which rounds run over the full cube of each index and precede the fold's challenge. Terms that do not involve $T$ are sent as one batched sum before step 1, and are joined to the claim again by a challenge drawn after step 1.

1. Sumcheck rounds over $b$ on $\sum\alpha_ie_i[b]h_i[b]$ start from minus the batched sum, and end at a point $\beta$.
2. The absorber contracts $T$ at $\beta$, once per identifier, runs the original merge's rounds on the resulting weights, and sends their value $w$ at the end point.
3. Rounds over $c'$ remove the rest of the table. They start from $w$ less its part for the terms that do not involve $T$, which the verifier evaluates as the original merge does.
4. What is left is a sum, over the proofs, of products of $B$ affine forms in $\kappa_i$. The verifier evaluates it at about $B$ multiplications per proof and term, besides deriving the $\kappa_i$ and making one pass over each identifier's table.

The new merge meets the three conditions of the forking theorem. Each new round adds bad challenges whose density is its degree divided by $|\mathbb{K}|$. The extractor has nothing new to read, a leaf gains no challenge and no on-chain byte, and hiding gains no term. The batch proof grows by the round messages.

*Proof.* The weights of step 2 and the claim at the end of step 1 depend only on the state and the context at that time, so they form a weight rule. The new rounds are inserted rounds, so a valid pair of the new merge is a valid pair of the open merge for this rule, and neighbors are neighbors there. Hence Open and Bind follow from property 2.

For the bad challenges, define the true $h_i$ and all later tables from the views, the records, the context and the earlier challenges. By property 1 they read only views that are bound by the round of $\alpha$. The advice that was actually sent enters none of the verifier's equations. In a new round, the bad set holds the roots of the sent polynomial less the true one, if that is nonzero. For $\alpha$ and for the joining challenge, it holds the values at which nonzero defects cancel. Keep the bad sets of property 3 for this rule. After the first round a bad set may read the whole context. If $\alpha$ is the first challenge, its bad set is a set of pairs $`(\alpha,g|_{\Lambda})`$, and has mass at most $`\varepsilon_{\alpha}`$ at each value of $`g|_{\Lambda}`$, hence also under the product distribution.

Now suppose that no challenge is bad, and go backward. The verifier evaluates the last form itself, so the claims of step 3 are true in every round, and $w$ is true. By property 3 the claim at the start of step 2 is true, and every $`\mathrm{Up}_i^0`$ succeeds. The joining challenge is not bad, so the batched sum and the last claim of step 1 are true, and then so is its first claim. Since $\sum_be[b]h[b]$ is the part of $\langle u,f\rangle$ that involves $T$, this says that $\sum_i\alpha_i\langle u_i,f_i\rangle=0$. As $\alpha$ is not bad, every $`\mathrm{Up}_i`$ succeeds. Finally, advice is a public function of the record and the body, so it can be simulated. ∎

Theorem AT in Part F of the supplement writes out the claims of each step, and has a second form of step 4 that costs the verifier less.

One false piece of advice spoils a whole batch, so the absorber checks its inputs first. So does a *relay*, a peer that passes proofs on. Freivalds' trick makes this cheap.

**Lemma (relay check).** Let $b$ have $\mu$ variables. A relay draws a private uniform $\beta$ once, and contracts $T$ there. It accepts a proof if the check holds when computed from $h$, and if the multilinear extension of $h$ at $\beta$ matches the value computed from the contracted table. In $t$ tries, false advice is accepted with probability at most $t\mu/|\mathbb{K}|$.

*Proof.* False advice differs from the truth by a nonzero multilinear polynomial in $\beta$. Until the first success the sender sees every false try rejected, so a union bound along that one sequence of tries suffices. ∎

A leaked $\beta$ lets bad proofs into that relay's pool, but never onto the chain. Advice can be altered in transit, so its failure must not mark the transaction as bad.

Sparse wiring, in which each entry points to an arbitrary column, needs one more idea. We write the column's number as $d$ digits, so that one large lookup becomes a product of $d$ small ones, as in the one-hot addressing of [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105). The advice is then a sum of products of interpolated polynomials, checked at one random point, as in the fully linear proofs of [Boneh et al.](https://eprint.iacr.org/2019/188) (Sections 4.3 and 4.4). For inner products of arbitrary vectors, which have two factors, they trace this proof to [Aaronson and Wigderson](https://doi.org/10.1145/1490270.1490272), and show by communication complexity that its parameters are essentially optimal.

**Lemma 36 (any one wiring map).** Let $\mathrm{col}$ map the $S$ entries of a table to $[n]$ in any way, let $e(x)$ and $e(y)$ be tensors, and let the claim be

```math
v=\sum_{k<S}\mathrm{val}_k\,e(x)[k]\,e(y)[\mathrm{col}\,k].
```

Write $`e(y)[\mathrm{col}\,k]=\prod_{j\le d}E_j[k]`$, where $E_j[k]$ is the entry of a tensor $e(y_j)$ that digit $j$ of $`\mathrm{col}\,k`$ selects. The lengths of these tensors have product $n$ and mean $A\approx n^{1/d}$. Put $`\mathrm{val}_k`$ into $E_1$. Split $k=(k_1,k_2)$ into parts with $a$ and $b$ values, both powers of two, and split $x$ into $`x_{hi}`$ and $`x_{lo}`$ to match. Interpolate each $E_j$ over the $a$ values of $k_1$, read as points of $\mathbb{K}$. The advice is the polynomial

```math
s(X)=\sum_{k_2}e(x_{lo})[k_2]\prod_jE_j(X,k_2),
```

of degree at most $d(a-1)$, and $`v=\sum_{k_1}e(x_{hi})[k_1]\,s(k_1)`$. For claims $v_i$ of many proofs, fixed before a batching challenge $\alpha$, the absorber proves $\sum\alpha_iv_i$ as follows. A tilde marks a multilinear extension.

1. Rounds over the bits of $k_1$, on $`\sum_i\alpha_ie(x_{hi,i})[k_1]\,s_i(k_1)`$, end at a point $\beta$. Put $`\alpha'_i=\alpha_i\tilde{e}(x_{hi,i})(\beta)`$.
2. The absorber sends $`s^{*}=\sum\alpha'_is_i`$. The verifier checks its degree, and that $`\sum_{k_1}\mathrm{eq}(\beta,k_1)s^{*}(k_1)`$ is the current claim. It draws a fresh point $r$.
3. Rounds over the bits of $k_2$, on $`s^{*}(r)=\sum_i\alpha'_i\sum_{k_2}e(x_{lo,i})[k_2]\prod_jE_{j,i}(r,k_2)`$, end at a point $\zeta$.
4. The verifier's own pass over the wiring gives vectors $m_j$, as long as the $e(y_j)$ and common to all the proofs, with $`\tilde{E}_{j,i}(r,\zeta)=\langle m_j,e(y_{j,i})\rangle`$. The verifier evaluates the last claim from them, at about $2dA$ multiplications per proof.

If some $v_i$ is false, the verifier accepts only after a bad challenge. Besides those for $\alpha$, these have density at most $2/|\mathbb{K}|$ in each round of step 1, $da/|\mathbb{K}|$ at $r$, and $(d+1)/|\mathbb{K}|$ in each round of step 3. The advice has about $da$ elements. The absorber's work per proof is about $bd(A+d+2)$ products in step 3 and $(d+4)a$ before it, so advice times work is about $Sd^2(A+d+2)+d(d+4)a^2$.

*Proof.* The true $s_i$ are functions of the challenge words. Steps 1 and 3 are sumchecks of degrees 2 and $d+1$. If the claim after step 1 is false and the check of step 2 passes, then $`s^{*}`$ differs from the true polynomial, so they agree at $r$ with probability at most $da/|\mathbb{K}|$. For step 4, $`E_{j,i}(r,k_2)`$ is $`\sum_ce(y_{j,i})[c]\,M_j[k_2,c]`$, where $`M_j[k_2,c]`$ adds the Lagrange weights at $r$ of the $k_1$ for which digit $j$ of $`\mathrm{col}(k_1,k_2)`$ is $c$, times $`\mathrm{val}_k`$ if $j=1$. Take for $m_j$ the extension of $M_j$ in $k_2$ at $\zeta$. The absorber computes the $M_j$ once per batch. It spends $bdA$ products per proof on the $`E_{j,i}(r,k_2)`$, and about $bd(d+2)$ on the rounds. If the advice lists values of $s$, the $a$ points $k_1$ among them, then step 1 takes about $4a$ products per proof and the sum $`s^{*}`$ takes $da$. ∎

In a merge with the three properties that Theorem 35 asks for, such a $v$ is one of the weights $u_s$ of a leaf's check, as when a proof ends by evaluating its wiring at two of its own points. The absorber reads each $v_i$ off the advice, at $a$ products, runs the merge's rounds and sends $w$. The part of $w$ that involves the $v_i$ is a sum $\sum\alpha_iv_i$ whose coefficients are already fixed, and steps 1 to 4 prove it as inserted rounds. They start from $w$ less the rest, which the verifier evaluates as in step 3 of Theorem 35. Their bad sets read only the records and the earlier rounds, so the proof of Theorem 35 carries over. Here the batched polynomial does stay on chain, and is as long as one proof's advice.

Take $`\mathbb{K}=\mathbb{F}_{2^{128}}`$, $S=n=2^{18}$ and $d=4$, with digits of 5, 5, 4 and 4 bits, so that $A=24$. With 16 kB of advice ($a=256$) the work per proof [is about](../../code/recursion/release-then-absorb/wiring_costs.py) 125,000 products, and with 64 kB it is about 39,000, against $S=262{,}144$ or more with none. The round at $r$ has error $2^{-118}$ at 16 kB and $2^{-116}$ at 64 kB, as does each try of a relay that checks $s$ at a secret point. The product of advice and work is about $490S$ and $610S$, of which the first term is $480S$. Arbitrary rows as well as columns double the number of factors, and raise that term to about $2200S$. The advice has degree $d$ in the wiring, so Theorem 34 does not apply, but the product is hundreds of times that theorem's bound for $S$ free values. When all the values are 1, a lower bound is an open question.

These counts leave out the absorber's check of its inputs. At a secret point the check takes about $bd(A+1)+da$ products, which raises the work to 228,000 and 69,000. At $r$ itself it adds only $da+bd$, about 5,000, but then false advice is found late and the batch is run again. With additive FFTs, we estimate that the wallet spends $Sd^2(1+\frac{1}{2}\log_2a)$ products on the advice, or 21 and 25 million.

**Lemma 37 (reading the challenges).** Call a coordinate of a challenge *aimable* if, for each of its values, false proofs can be found efficiently, each with a fresh oracle point for that challenge, that are accepted whenever the coordinate takes that value. Let the oracle $G$ appear in no relation, and let merging be complete for every oracle and every accepted proof. If the verifier reads $b$ of the oracle bits that define an aimable coordinate, then about $2^b$ runs of the absorber give a forgery.

*Proof.* Aim at a value, and fix bits that yield it. In each try, let $G'$ be $G$ with these bits written over the coordinate's bits at the try's fresh point, and run the prover and the honest absorber under $G'$. The overwritten bits of $G$ are independent of this run, so they agree with the planted ones on the $b$ that the verifier reads under $G'$ with probability $2^{-b}$. When it does, the verifier sees the same answers under $G$ as under $G'$, and accepts. ∎

Adding up over several coordinates needs their bits to be disjoint. So this is a lower bound for a given way of sampling challenges, and not for the problem.

*Costs.* Let the support of $T$ have $h$ values of $b$, $n_1$ values of $(c',s)$ and $n_2\le n_1$ values of $c'$. Under Theorem 35 the absorber spends about $3h+n_1+n_2$ products per proof on the table, and makes one pass over it per batch, where it would otherwise make a pass for each proof. For a dense table of $2^{20}$ entries and $h=64$ elements of advice, this is at most 33,000 products in place of about a million. A relay spends about $2h+n_1$. The wallet pays for one more pass, to compute the advice.

[Our program](../../code/recursion/release-then-absorb/advice.cpp) runs these steps for batches of 1,024 proofs, on a random table of $2{,}048\times720$ entries modulo a 36-bit prime, with challenges in the extension of degree 4. It has no fold: a hash binds the features, and the last value is compared with them directly. The times are in µs per proof, with AVX-512 IFMA.

| Advice | None | 576 bytes | 4.6 kB |
| --- | --- | --- | --- |
| The absorber's work on the table, including its check of the inputs | 375 | 55 | 31 |
| The same, with the merge's own rounds | 401 | 80 | 57 |
| A relay checking one proof | 450 | 40 | 21 |

The wallet spends 0.41 ms on the advice. The verifier spends 3.5 µs per proof on challenges and 0.8 µs on products, and 1.7 to 1.8 ms on its one pass. The gain is smaller when many circuits each need their own pass.

Part F of [the supplement](../short-proofs/release-absorb-proofs.md) also bounds what a linear batch test can save with no advice.

### Theorems 38, 39 and 40: where recursion stops

If every accepted proof can be explained by one step from accepted children, must it have been derived from base steps? Theorem 38 relates the answer to how far the steps can be walked backward. Theorem 39 shows that, when releases are statistically unlinkable, even a hidden counter rules out cycles of steps such as the identity. Theorem 40 then bounds the walks with a public counter.

A *step system* has headers $x$ and an efficient predicate $\phi(x;x_1,\ldots,x_k;w)$, which says that $x$ follows from the children's headers $x_i$ with the witness $w$. The predicate does not read proofs, and a step with $k=0$ is a *base step*. A scheme for the system has a check, a release algorithm, and a public relation that says which edges from child to parent are *allowed*. It *forgets* within $\varepsilon$ if every release for $x$ is $\varepsilon$-close to one distribution $D(x)$.

**Assumption (one-step extraction).** Any algorithm of time $t$ that prints an accepted proof extends, with the same randomness, to an algorithm of time $t+\tau$ that also prints a step for its header with accepted children, except with probability $\kappa(t)$.

For our closed nodes this is an assumption. The algorithm, and its time $t$, must include all the honest parties. So the assumption serves only for properties like supply integrity, which depend on nobody's secrets.

We model such a property as a *clause*: a set $\mathrm{Bad}$ of headers, with an efficient pointer $J$ that picks one child of a step. Except with probability $e$, a step at a bad header has $k\ge 1$, and the child that $J$ picks is bad. Let $\mathrm{Walk}(t;d,T)$ be the probability of printing a bad header in time $t$, and then $d$ successive steps along $J$ in time $T$.

**Theorem 38 (one step is not enough).**

(a) Under one-step extraction, for every $d$, an algorithm of time $t$ gets a bad header accepted with probability at most $d(\kappa+e)+\mathrm{Walk}(t;d,d\tau)$, with $\kappa$ and $e$ nondecreasing and taken at time $t+d\tau$. Here $\tau$ includes the time of $J$.

(b) Let $C$ be an efficiently decidable set of pairs $(x,u)$. Let an efficient map $\mathrm{Back}$ give, for each pair, a step for $x$ whose children either lie in $C$ or come with accepted proofs that membership in $C$ tests. Take plain recursion over an argument that extracts and hides for every circuit of the needed size. Then some verifier accepts every $x$ of $C$, and yet has the same completeness, hiding and $\kappa$, with $\tau$ longer by the time of $\mathrm{Back}$.

(c) Such a $C$ covers all the headers of any type that has an identity step, or a merge with an empty child. If the type has both a merge and an unmerge, $C$ covers every header that can be merged with one fixed header $B$ that has an accepted proof. This remains so if the header has an encrypted counter that each step raises by adding an encryption of 1, provided that no step reads the counter's opening or key.

*Proof.* (a) Extract $d$ times, following $J$. Unless an extraction or the pointer fails, every header that we meet is bad and no step is a base step. The run is then a walk of $d$ steps.

(b) Modify the verifier on one circuit, that of steps whose children the new verifier $V'$ accepts. On this circuit, $V'$ also accepts the special proof $(\top,u)$ for $x$ whenever $(x,u)\in C$. Given such a proof, the extractor prints $\mathrm{Back}(x,u)$, which is a true witness. Nothing else changes.

(c) For an identity step or an empty merge, $\mathrm{Back}$ stays where it is. For merge and unmerge, write $xB$ for the merge of $x$ and $B$. Then $\mathrm{Back}$ alternates between explaining $x$ as an unmerge, $x\gets(xB,B)$, and $xB$ as a merge, $xB\gets(x,B)$. If there is a counter, it also subtracts an encryption of 1. ∎

The verifier of (b) is contrived, and shows only that the assumption is not enough by itself. Counters that saturate or are bootstrapped lie outside (c), and the ground between a hard walk and an efficient $C$ is open. Whether infinite derivations exist decides nothing: with a random-looking one-way step they exist but long walks should be hard to find, while a counter that falls from $2^{\lambda}$ excludes them and still allows walks of every feasible length. These examples are in Part 5 of [the lattice merge proof](lattice-proof-node.md), whose Theorems 1 and 2 are wider forms of this theorem and the next.

**Theorem 39 (hidden measures collapse).** Let $\rho$ map the finitely many proofs to a well-ordered set. Take an allowed edge that has a witness and valid siblings. Let $\gamma$ bound the probability that an honestly released child is invalid, or that its parent fails to have a larger $\rho$. If the scheme forgets within statistical distance $\varepsilon$ and $`\gamma+2\varepsilon<1/4`$, then the median of $\rho$ under $D(x)$ rises along the edge.

*Proof.* The pair of child and parent is $2\varepsilon$-close to a pair of independent draws from their two distributions. So $\rho$ rises between independent draws with probability above $3/4$. Suppose that the parent's median were at most the child's. With probability at least $1/4$, the parent's draw lies at or below its median and the child's lies at or above its own, and then $\rho$ does not rise. ∎

The inequality is the standard bound for non-transitive dice, and its constant is tight. The median need not be computable, so what follows is only that the allowed steps have no cycle. If all merges of sets up to size $n$ are allowed, the measure also needs at least $n$ values, since a set can be built one element at a time.

We now give the hiding node a public measure. Most useful steps move to a later anchor, a later type of header or a larger set. So we order headers by these three, and call the resulting number $\mathrm{can}(x)$ the header's canonical *rank*. A proof that is shown to others must have a counter fixed by its rank, which leaves the prover no choice with which to tag it.

Ranks are spaced $2^b$ apart, and the values just below a rank leave room for several nodes to be stacked under one header. A proof that is still to be released, for example, travels at a small fixed offset $j$ below its rank. Recall that a release takes two nodes, a blind node that runs the step and a release node that verifies it.

**Theorem 40 (canonical rank).** Keep the hiding node's tests in the circuit, over $`\mathbb{F}_p`$ with $p>2^{42}$. A node's step counter lies in $[0,2^{40})$, and so does its gap over each child's counter, less one. The exception is a release node, which copies the counter of its blind child, and that child is not a release node.

Let the rank $\mathrm{can}(x)$ be a public positive multiple of $2^b$ below $2^{40}$, ordered lexicographically by the index of the header's anchor in the chain, then its type, then its set size. Whoever checks a topmost proof, a final proof or a proof received from the network also tests, outside the circuit, that the counter is $\mathrm{can}(x)-j$. The offset $j$ is fixed by the node's mode, or by the channel over which the proof arrives. Let $j$, plus the number of levels that a prover stacks in private, stay below $2^b$.

Then no walk of extracted steps from such a proof is longer than $2\max\mathrm{can}+4$, and Theorem 5 applies unchanged.

*Proof.* Extracting two levels shows that a child's counter is in range as well as its parent's, so the gap cannot wrap around modulo $p$. Hence counters fall over $\mathbb{Z}$ at every edge but a copy, and two copies never follow each other. Theorem 5 already counts the counter in the public part. ∎

*What is lost.* When all merges are allowed, Theorem 39, under its hypotheses, forces us to give up the identity step, and also the hidden shrinking of a set at one anchor. Forwarding a proof unchanged can replace the identity if its later uses hide, except that it shows which copies are equal (Lemma F of [the lattice merge proof](lattice-proof-node.md)). That pattern can link the provider of a proof to its user, and any mark that a prover leaves lasts until the next release.

A proof merged in public must travel below its rank until it is released. A cut is visible, and since it shrinks the set it has to wait for the next block's anchor. And a step that joined two sync services' proofs over adjacent ranges of epochs would not raise the rank. The rule only bounds walks, and leaves the faults of the nine steps as they are, the double spend through a lift among them.

*Refusals leak.* A prover must decide whether to refuse a hidden child for its counter, and this depends on more than headers. Looking up the child's anchor in the chain leaks, and comparing its counter with the output's own rank turns refusal into an oracle. A prover that skips the lookup cannot test the counter of a proof handed to it in private, and then that counter may show how many levels were stacked below it.

One could set a *threshold*, a public cap on the counters of hidden children. But a single threshold leaves the prover of a child free to choose its counter below the cap. A counter at the cap blocks any later private step, and the choice is a tag that the next prover reads. Thresholds that depend on the child's type might repair this, at the price of refusing heavy sync services and showing how far a wallet lags. Whether they do is open.

Refusals by the test of Lemma 10 are a separate leak, which the padded node addresses with random pads that flatten the spectra, in part (c) of Theorem (padded node). Lemma Wh and Theorem 3 of [the lattice merge proof](lattice-proof-node.md) treat such padding on the hiding node. There names and anchors are recomputed outside the circuit, since freely chosen pads on a set would give a second anchor.

*What the bound is worth.* The depth is at most $2^{41}$. If the type and the set size take 18 of the counter's 40 bits, with the spacing, then 22 bits index about four million anchors. At one anchor per block, they [last](../../code/recursion/release-then-absorb/wiring_costs.out) ten years at 75 s per block, or 3.3 years at 25 s, after which no rank is in range. To get a feeling for the bound, assume that one-step extraction holds with $\tau=2^{27}$ and $\kappa=t\cdot 2^{-134.6}$, where $2^{-134.6}$ is the error of one interactive step. For one path, the term $d\kappa$ of Theorem 38(a) is then

```math
2^{41}\,(t+2^{41}\cdot 2^{27})\,2^{-134.6}=t\cdot 2^{-93.6}+2^{-25.6}.
```

This reaches $1/2$ at $t=2^{92.6}$, but it never falls below $2^{-25.6}$, because even a fast attacker is charged the $2^{68}$ steps of the whole walk. The many targets in a block cost 13 bits or more, which leaves 79 bits and a floor near $2^{-12}$. The floor is $d^2\tau\cdot2^{-134.6}$, so it takes a depth of at most $2^{21}$ to bring it below $2^{-64}$. The count also leaves out the terms for the clause, the lattice problems and the sponge. Nor does it cover balance when an unmerge takes two children, as in the hiding node's nine steps, since there is then no efficient pointer. The bound for that case, Proposition U(i) of [the lattice merge proof](lattice-proof-node.md), takes about $2^{13}d^2$ extractions for sets of $2^{13}$ elements, and at these values is vacuous above depth $2^{20}$.

### Theorem 41 and Proposition 42: linking several parties' releases

A device, a host and a sync service can each release a proof under their own outside challenges, and tie them together by hashes of the values that they share. Is the whole as sound as its parts? The extractor reruns the attacker at each proof separately, and has to make sure that the witness it finds opens the same port that the glue saw. Both results are sketches, and we leave hiding as a conjecture.

The oracle $G$ appears in no relation, and $h$ is a concrete 512-bit hash. Each *role* has a relation $R(x,p;w)$, whose port $p$ travels in the body. It also has an interactive oracle proof that is extractable round by round, with errors $\varepsilon_i$, and is perfectly honest-verifier zero knowledge. The first message has $l$ salted entries, and extraction still works if some of them are erased. Later messages are read in full, and the decision makes no oracle call.

The round digests chain the Merkle roots and a 64-byte digest of $p$, and stay on chain truncated to $\sigma$ bits. Challenge $i$ is $G$ of the role, $x$ and the digests, with $b_i$ bits of grinding. A proof's *first point* is the input of $G$ that gives its first challenge, and the proof is *simulated* if the simulator programmed that point. A straight-line final proof covers all the checks and the glue, which makes no oracle call either. Honest provers derive their randomness by the pad rule below.

In the game, the attacker runs the hosts, the sync services and the absorbers. Corruption is static, and only the devices hold secrets. The challenger runs the devices, and logs each approval, under a key, of a public value $a$ and a hidden one, the *scope*. A win is decided in time at most $T$ from public data, this log and openings that the attacker supplies.

A *signature check* is a clause of a host's relation that counts one key of a note's policy toward a spend, and the checks counted for one spend name distinct keys. Given witnesses, a spend is *unapproved* if one of its counted checks names an honest device's key, with a pair of $a$ and scope that the log does not hold for that key. *Plain data* are the values known without extracting a witness: public data, ports, messages read in full, the log, the attacker's openings and the logged openings of ports.

We leave the ledger itself abstract, and assume that it is sound once the witnesses are in hand.

**Assumption (ledger lemma).** For the roles, the glue, the rules checked outside circuits and the win predicate, there is a deterministic algorithm of time at most $T$ with the following property. Give it

- a winning run, and a body for every accepted proof, such that the glue holds on these bodies;
- for every unsimulated proof, a witness $w$ with $R(x,p;w)$, where $p$ is the port in its body;
- for every simulated proof, which must show the statement and port that the simulator logged, the opening of that port.

If no spend of a note that the win names is unapproved, then it outputs a collision of one of two kinds. The first is a collision of all 512 bits of $h$, among the calls that the relations, the glue, the rules and the win predicate make on witnesses and plain data. The second is a 256-bit collision, of $h$ truncated or of a hash computed outside circuits, $G$ included, among the calls that they make on plain data alone.

The two kinds differ in price. A collision that involves witnesses is found only after many reruns, so it needs a wide hash, while one in plain data is found in a single run. The assumption is meant for ledgers in which values compared through witnesses have 64 bytes, and each 32-byte *name* on chain is the hash of a port. It has to be checked for each ledger. Theorem 5 of [the end-to-end theorem](../systems/end-to-end-theorem.md) is an instance, for supply integrity, single spending and key proofs, given Assumption (consensus) there.

**Theorem 41 (linked releases).** Assume the ledger lemma. Let $\mathcal{W}$ be the work factor for collisions of $h$, and $`\mathcal{W}_k`$ that for finding $k=K+1$ inputs with one truncated digest. Both are against expected time: an algorithm that the proof builds, of expected time $t$, succeeds with probability at most $t$ over the work factor. Take a classical attacker with $Q$ queries and time $T$, where $T$ includes the honest parties, the extractors, the ledger lemma's algorithm and a factor for asking the rounds in order. Put $Q'=Q\sum 2^{-b_i}$ and $M=4(l+1)$, for the largest $l$ of any role, and define the expected times $t_0=T(1+KQ')$ and $t_1=T(1+(M+1)KQ')$.

With $n$ proofs, the probability of a win is at most the sum of the final proof's error, a term for spend authority from Proposition 42, the probability of a 256-bit collision in time $T$, and, at the worst role,

```math
2KQ\sum\varepsilon_i2^{-b_i}+\frac{t_0}{\mathcal{W}_k}+\frac{t_1}{\mathcal{W}}+ne^{-M/8}+\frac{T^2}{2^{\sigma+1}}.
```

*Proof sketch.* We follow Theorems 1, 3 and 4 of [aggregation with outside challenges](native-challenge-aggregation.md) and Lemma 1 of [light wallet proofs](light-wallet-batch-absorber.md), and take the leaf and the final proof from Theorems D1, D2 and E of [the cross-prover batcher](cross-prover-batching.md).

A truncated digest may have several preimages. So at each state where a challenge is about to be drawn, run the race of the forking theorem: rerun until the main run's preimage shows again, or $K$ others have shown. This takes at most $K$ expected reruns per state. In the second case we have $k$ inputs with one digest, which is the second term. In the first, the preimage is among the first $K$ distinct ones on a sequence of reruns that is independent of the challenge.

So we may take it that at most $K$ candidates were fixed before each challenge. Then either a state's mass is below twice the error, which is the first term, or a rerun on the same port yields a new entry of the first message, or a witness, with probability at least $1/2$. There are at most $l$ entries, so $M$ such reruns give a witness except with probability $e^{-M/8}$.

So we extract a witness for every unsimulated proof. Proposition 42 bounds the probability that these witnesses show an unapproved spend. Otherwise apply the ledger lemma, charging its first kind of collision to $t_1/\mathcal{W}$. ∎

The last term pays for two proofs with the same first point. It prices a collision of the truncated digest in a single run at the birthday bound for a random function, which we assume of $h$. A rule that rejects such pairs is no substitute, since whoever can reuse the first point of a victim's proof could then block that proof. The hash $h$ has no key, so a finder can be repeated from scratch until it wins. Hence a bound for strict time gives such work factors at the loss of a constant, by Lemma 1 of [aggregation with outside challenges](native-challenge-aggregation.md).

*Hiding.* A port hides the shared values by hashing them behind a random prefix, its *pad*. A prover that can be reset has to derive its pads and masks with care, since a repeated one can leak what it hides. Our candidate is the following *pad rule*.

1. A prover's randomness is $G$ of its key, fresh bits and its whole input. It takes the least grinding nonce that works.
2. It takes all the pads for one *slot*, a proof's place in the transaction, from one such call. That call has the same fresh bits, a key for the account, the role, the slot, the transaction (its signed digest or its nullifiers) and the prover's input, less those pads and their ports.
3. Pads received from others count as input. A pad that is handed on hides only what the call that made it covered.
4. No call's input, the signed digest included, depends on that call's own pads. So the slots need an acyclic order.

Devices use their own keys, and a host counts as honest only if no corrupt party holds the account's key. We also need $h$ to be a PRF under a secret prefix, as in Section F of [the cross-prover batcher](cross-prover-batching.md).

**Assumption (keyed prefix).** Let $u$ be a uniform 32-byte string. An algorithm of time $T$, with access to $G$, chooses tagged inputs $m$ whose length is fixed by the tag. It tells the answers $`h(u\,\Vert\,m)`$ from those of a uniform function to 512 bits with advantage at most $\delta_h$.

The prefix $u$ is the salt of an unread entry, a pad that no corrupt party holds, or a fresh key with which each proof starts its chain of digests, and each costs one $\delta_h$. For a shorter prefix, the assumption is read at that length. Salts and pads are used only in this way, except that a pad also appears in witnesses, in private messages between honest parties, and in the inputs from which randomness is derived. The key is shown in the body. It serves only to bound the probability that the first point was queried earlier, which a reduction tests before the release.

**Conjecture (hiding and resets).** Under the pad rule and Assumption (keyed prefix), with each salt used once, honest releases can be simulated efficiently from public data, the preimages of the names on chain, the openings that corrupt parties hold, and every port that is not merely equated between honest parties. This and Theorem 41 also hold under resets, up to equality of inputs, except that running again on a received pad repeats its port.

For releases without ports, Theorem 3 of [aggregation with outside challenges](native-challenge-aggregation.md) gives a simulator. The delicate part is the pads that pass between parties. Without clause 3, a prover that is reset with a new pad and the same fresh bits keeps its masks while its port and challenges change, and Theorem K2 applies. It is also open whether every role can satisfy the rule.

*Spend authority.* Rerunning the attacker reruns the honest devices too. If a host's relation verifies a device's signature, the reduction therefore asks for far more signatures than the device would ever make. Part (a) below shows that this can matter, and the other parts are ways around it.

**Proposition 42 (signatures under reruns).** Let each of $N$ devices approve $q_s$ pairs of a public $a$ and a hidden scope of fixed length. In (a) to (c), the signature scheme is stateless, does not call $G$, and is verified in the host's relation.

(a) At error $\delta$, the reruns use about $t_1/(T\delta)$ times as many signatures as the real game. Suppose that the host chooses kilobytes of the message, that ports do not depend on the signature, and also that roots are salted and leaves hide statistically. Then there is a contrived stateless scheme that is secure for $q_0$ signatures, but allows theft after about $q_0/2$. For short messages the question is open.

(b) *A salt from the device.* The device draws an $s$-bit salt $e$, from randomness that covers its key and the scope, and the salt stays on chain. It signs only $G(a,e)$, with all but the first 384 bits XORed with the raw scope. Let $n_a$ count all approvals of one $a$. The term for spend authority is

```math
n_aQ2^{-s}+(Q+Nq_s)Nq_s2^{-384}+\delta,
```

plus $N$ times the advantage of a forger of time $t_1/\delta$ that sees signatures on $q_s$ random messages.

(c) *An encrypted signature.* The signature and its scope are encrypted in a port, with a fresh nonce in the clear, under a key that is bound to the victim's note at 64 bytes and known to the reduction. The relation must imply that the decrypted scope is the check's own, and that the scheme's verifier accepts the decrypted signature on $a$ and that scope. The term is $N$ times the advantage of a chosen-message forger of time $T$.

(d) *A second release.* The device releases its own proof that it knows a uniform 96-byte preimage of its key, which is a full 64-byte value of $h$. That proof is linked to the host's by a port. Assume Conjecture (hiding and resets), with its hypotheses. Then the term consists of the errors of simulation, the PRF and the salts, plus $N(Q+1)2^{-256}$.

*Proof sketch.* (a) The contrived signer also acts as an interactive prover for the leaf, on challenges that the thief relays in its messages, and opens one session late. A forger sees only one ending of each session, so witness indistinguishability guards the key. (b) Give each device a tape of $q_s$ signed uniform strings. In every run, its $j$-th approval programs $G(a,e)$ so that the message is string $j$. The tape is fixed randomness of the machine that is rerun, so the reruns need no further signatures. The value $G(a,e)$ is part of the statement, and its first 384 bits match a string only where the main run programmed it. So an unapproved spend holds a signature on a new message. (c) Decrypt the ports that the final proof's extractor returns, with no rerun. Finding among them a valid signature under an honest key, on a pair that the log does not hold, is a forgery in time $T$. If the extracted witnesses show an unapproved spend, then the relation implies that its port holds such a signature. (d) Simulate the device, so that its secret serves only to compute the key. Given the key, a 768-bit secret is guessed with probability at most $2^{-256}$ on average. This bounds each query to $G$ that might hold it, as the calls that derive the device's randomness do, and the event that the extracted preimage is the device's own. Any other preimage is a collision of $h$, which the term $t_1/\mathcal{W}$ already counts. ∎

The counterexample is of the type that [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) give in their study of extraction beside a signing oracle. In (b), a salt of 24 bytes serves up to $2^{64}$ approvals of one $a$, and one of 32 bytes needs no limit. In (c) hiding is open, and one key reads all the linked signature checks. In (d) soundness rests on hiding, so shorter salts cost bits.

*Costs.* Take a spend with two signature checks. Each proof has the four-challenge form of Section D of [the cross-prover batcher](cross-prover-batching.md), with $l$ near $2^{16}$, 32-byte digests and 16 bits of grinding at the last challenge. Suppose that the host's relation has 112 hash calls and a device's has three. Count bits in the attacker's own time, which also bounds $Q$, and let $T$ be four times that. At $N=2^{30}$, [we compute](../../code/recursion/release-then-absorb/rerun_bits.py) that the bound gives 108 bits under Assumption (multicollision level) with $k=12$, and 61 without it. This takes $\mathcal{W}=2^{254.5}$ and $`\mathcal{W}_2=2^{126.5}`$, and is for (d) without the errors of simulation. Under (c) the host's relation also verifies the signatures. At 2,300 calls, which leaves room for two hash-based ones, a scheme of 256-bit strength gives 105 and 61 bits, and a 128-bit scheme gives 95 under the assumption.

Under (b) the host's relation is of the same size. A bound on forgery from chosen messages also covers random ones. So, as under (c), we take the advantage against a scheme of 256-bit strength to be the forger's time over $2^{256}$. With uniform 32-byte salts and the best $\delta$, this gives 98 bits under the assumption, from a forger of time $2^{224}$, and 61 without it. A 128-bit scheme gives at most 36. Deriving the salts through $G$ from a 32-byte secret that serves nothing else adds $NQ2^{-256}$, which changes none of these figures.

Each proof keeps 128 bytes of digests on chain, so (d) with two devices keeps 384, besides a share of the batch proof. With a hash built on Keccak's permutation, at 12 rounds as in TurboSHAKE, the three proofs take 112 kB to upload and 1,224 hash calls to check. At 24 rounds, as in SHAKE256, they take 132 kB and 1,380 calls. Under (c) there is one proof. At 2,300 calls it keeps 128 bytes, and takes 244 kB and 1,987 calls at 12 rounds, or 356 kB and 2,850 calls at 24. The encrypted signatures in the port come on top, both in the upload and in the calls that hash the port.

*Limits.* Names on chain are visible. The game does not cover burns, or spends in which no signature check counts. The theorem does not provide non-malleability: an attacker could attach new later digests, nonces or a new body to an honest first point, so identifiers must not depend on these. A short form for a cut is an open problem.

### Theorem 43: reading every witness from one run

Can the extractor read witnesses without rerunning anyone? It sees every query to $G$, but a prover commits with a concrete hash, whose calls it cannot see. So let the prover encrypt its witness, and split the key by Shamir's scheme among its committed columns, with the verifier opening one share too few. Each column also carries a tag, which is $G$ of its share. A prover that does not know which tags will be checked must either guess them or compute some that are never opened, and any one of those queries gives the extractor the missing share. Decrypting needs such a share, and in the real system only the prover has one. Reading a witness from oracle queries goes back to the transforms of Pass and of [Fischlin](https://doi.org/10.1007/11535218_10), as [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) recount.

The oracle $G$ appears in no relation, and has disjoint domains for challenges, tags and the final proof. Let $h$ be a concrete hash. A leaf commits to a matrix over a field $\mathbb{B}$, whose *rows* are polynomials evaluated at $n$ points $x_j$, so that *column* $j$ holds their values at $x_j$. The columns lie under one salted Merkle tree. The leaf keeps $r$ chained digests, truncated to $s_i$ bits, with $b_i$ bits of grinding, and opens a set $O$ of $t$ columns.

We assume the following properties, which are modeled on Theorems D1, D2 and E of [the cross-prover batcher](cross-prover-batching.md).

- Outside bad challenges of density $\varepsilon_i$, the rows agree with fractions $P_i/D$ over $\mathbb{B}$ on a set of points that contains $O$, where $\deg D\le u$ and $`\deg P_i<k+u`$. These fractions are fixed before the second challenge and determine a witness. All checks, including those added below, hold on $k+u$ points of that set, and at every point of $O$.
- The oracle proof is perfectly honest-verifier zero knowledge, by solving for its masks in a triangular order.
- A straight-line final proof covers all the checks.
- Every witness has a *core*, from which a witness can be completed.

To this leaf we add tags and a decoder.

1. The first message gains a ciphertext $ct$. The relation also proves that $ct$ is $0^{256}$ followed by the core, masked by a stream of $h$ under a key $K$.
2. Each word of $K$, an element of $\mathbb{B}$, is the coefficient of $X^t$ in an extra *key row* $f_i$, which has degree at most $`t<k`$ and uniform lower coefficients. These rows too are covered by the fractions, and one of the checks is linear and says that these coefficients are the key of step 1. (In the batcher's row proof the bits of a witness are coefficients of rows, so this is a glue equation.) The *share* in column $j$ is their list of values $f(x_j)$, and the column carries the $\tau$-bit tag $G(x,j,f(x_j))$, where $x$ is the statement.
3. To show that the key rows have low degree, the last message adds the polynomial $U'+\sum\lambda_if_i$, of degree at most $t$. The mask $U'$ is uniform over an extension field $\mathbb{F}$, and is committed and covered like the other rows. The $\lambda_i$ are distinct nonconstant monomials, of degree at most $c$, in a second-round challenge over $\mathbb{F}$.
4. The shares at a random subset $C\subseteq O$ of size $R$ stay on chain, and validators recompute their tags. The checks inside the final proof tie these shares and tags, and the last message, to the opened columns.
5. The *decoder* joins each logged tag query outside $O$ to the $t$ opened shares, and tests the resulting key on the zero prefix. It decrypts once, and stops if a second key passes.

The prover derives its randomness from fresh bits, its whole input and a proving key that cannot be computed from the witness or from a viewing key. After that it is deterministic.

Two things could go wrong. The key rows might have too high a degree, or the prover might pass with no useful query. The next two lemmas deal with these in turn.

**Lemma (typing).** Outside a set of challenges of density $c(u+1)/|\mathbb{F}|$, if the check of step 3 passes on $k+u$ points of agreement, then each key row's $P_i/D$ is a polynomial of degree at most $t$. It matches its row at every point of agreement that passes.

*Proof.* Multiplied by $D$, the check is an identity of degree below $k+u$, so it holds over $\mathbb{F}(X)$. Read it modulo the polynomials of degree at most $t$. If some $P_i/D$ is nonzero there, the challenge is a root of a nonzero polynomial of degree at most $c$. The same holds for each of the at most $u$ roots of $D$ at which the column is wrong. ∎

The prover fixes $f$ and the tags before it learns $(O,C)$. It wins the *tag game* if the tags are right on $C$ although it never queries a share of $f$ outside $O$. One strategy is to guess $C$ and compute only those tags. The next lemma bounds every strategy, even a quantum one, by a bound on sums of projectors like that of [Tomamichel, Fehr, Kaniewski and Wehner](https://eprint.iacr.org/2015/277). It treats the oracle's answers as quantum registers in uniform superposition, so that "never queried" becomes "still uniform".

**Lemma (tag game).** Hold the value of $G$ at each of the $n$ inputs $(x,j,f(x_j))$ in a register of $\tau$ qubits, whose uniform state is $\phi$, and let $Y_j$ be the fixed tags. Let the challenge $\rho=(O,C)$, with $C\subseteq O$, have any distribution $\pi$. Let $`A_{\rho}`$ project register $j$ on $Y_j$ for all $j\in C$, let $`B_{\rho}`$ project register $j$ on $\phi$ for all $j\notin O$, and put $`S_{\rho}=A_{\rho}B_{\rho}`$. Let $\psi$ be any unit vector of the registers and the work space that does not depend on $\rho$. Let each $`V_{\rho}`$ be a contraction that is block diagonal in the registers' value basis, as every sequence of queries and other steps is. Put $m(\rho,\rho')=2^{-\tau(|C\setminus O'|+|C'\setminus O|)/2}$. Then

```math
\sum_{\rho}\pi(\rho)\Vert S_{\rho}V_{\rho}\psi\Vert^2\le e=\max_{\rho}\sum_{\rho'}\pi(\rho')\,m(\rho,\rho').
```

For a classical run, take any history that ends before the challenge and fixes $f$ and the tags. Given that history, let the unqueried values be uniform, and let the challenge be independent of them with distribution $\pi$. Then the probability that the tags match on $C$, and that none of the $n$ inputs outside $O$ is ever queried, is at most $e$.

*Proof.* Define the operator $X$ by $`X\psi=(\sqrt{\pi(\rho)}\,S_{\rho}V_{\rho}\psi)_{\rho}`$. The sum is at most $`\Vert X\Vert^2=\Vert XX^{*}\Vert`$, and $`XX^{*}`$ has the blocks $`\sqrt{\pi(\rho)\pi(\rho')}\,S_{\rho}DS_{\rho'}`$, where now $`D=V_{\rho}V_{\rho'}^{*}`$. The contraction $D$ commutes with $`A_{\rho}`$ and $`A_{\rho'}`$, these commute with each other, and $`A_{\rho}`$ and $`B_{\rho}`$ act on disjoint registers. So

```math
S_{\rho}DS_{\rho'}=(B_{\rho}A_{\rho'})D(A_{\rho}B_{\rho'}).
```

On each register $|\langle\phi|Y_j\rangle|=2^{-\tau/2}$, so $`\Vert B_{\rho}A_{\rho'}\Vert=2^{-\tau|C'\setminus O|/2}`$, and likewise for the other factor. Hence $`\Vert S_{\rho}DS_{\rho'}\Vert\le m(\rho,\rho')`$. On a vector whose parts have norms $`a_{\rho}`$, the quadratic form of $`XX^{*}`$ is therefore at most

```math
\sum m(\rho,\rho')\sqrt{\pi(\rho)\pi(\rho')}\,a_{\rho}a_{\rho'}\le\sum m(\rho,\rho')\,\frac{\pi(\rho')a_{\rho}^2+\pi(\rho)a_{\rho'}^2}{2}\le e\sum a_{\rho}^2,
```

since $m$ is symmetric.

For a classical run, let $\psi$ hold the history, with the queried registers at their values and the others in $\phi$. Let $`V_{\rho}`$ be the rest of the run, purified and restricted to those query logs, history included, that have no query outside $O$. On these logs the registers outside $O$ are still in $\phi$, so the probability is $`\Vert A_{\rho}V_{\rho}\psi\Vert^2=\Vert S_{\rho}V_{\rho}\psi\Vert^2`$. ∎

For uniform sets with $t=R$, the bound is exact. Each $`S_{\rho}`$ then projects the registers on one vector $`v_{\rho}`$, with $`\langle v_{\rho}|v_{\rho'}\rangle=m(\rho,\rho')`$, and the state $`\sum\pi(\rho)v_{\rho}/\sqrt{e}`$ attains $e$ with $`V_{\rho}=1`$. For $t>R$ we have $`S_{(O,C)}\ge S_{(C,C)}`$, so the supremum lies between its value at $t=R$ and $e$. With $n=2^{16}$, $t=14$, $R=6$ and 32-bit tags, both are [about $2^{-86.5}$](../../code/recursion/release-then-absorb/rerun_bits.py), which is also the probability of guessing $C$. With one column from each of 14 strata, $e$ is $2^{-84.7}$.

**Theorem 43 (one run).** Take a ledger game with an efficient challenger, which the reduction can run and rewind while holding all its keys. Let the wallets' queries be visible to the reduction, and let neither the signers nor the win predicate call $G$. Let $\mathrm{App}$ be the advantage in this game when witnesses for the accepted statements, except those of honest wallets, are handed over at the end.

Put $`Q'_i=Q2^{-b_i}`$, let the time $T'$ include validation, extraction from the final proof and decoding, and let the Merkle tree have $N$ nodes. Let $`\mathrm{Col}_i`$, $`\mathrm{Col}_{\mathrm{tree}}`$ and $`\mathrm{Col}_{\mathrm{full}}`$ be the advantages, at time $2T'$, of finding a collision in digest $i$, in a node of the tree and in a full output of $h$. Then the advantage of a classical attacker is at most

```math
\mathrm{App}(T')+\sum Q'_i\varepsilon_i+Q'_re+\sum\sqrt{Q'_i\,\mathrm{Col}_i}+\sqrt{Q'_1N\,\mathrm{Col}_{\mathrm{tree}}}+\sqrt{2r^2Q\,\mathrm{Col}_{\mathrm{full}}},
```

plus the final proof's error and the probability of a 256-bit collision. The round errors here include that of Lemma (typing). Classical zero knowledge costs one more PRF step, and the simulator never programs a tag.

*Proof sketch.* If every leaf decodes, hand the witnesses over. This uses one run, so the real signers were used once. Otherwise, name the first leaf that fails. At each state where a challenge is about to be drawn, tabulate the likeliest value at each committed position. Suppose that the run first deviates from the table at a given position with probability $\mu$. Then with probability at least $\mu^2$ it deviates and also clashes with one rerun, which is a collision. Summing by Cauchy–Schwarz gives the square roots. If there is no deviation, the prefix was fixed before each challenge, so either a challenge was bad or the tag game was won. ∎

The decoder tries every logged query, so its speed enters the bound through $T'$.

**Lemma (decoder cost).** Let $K$ have $v$ words, and let the first call of the stream cover the zero prefix. Decode only the first accepted leaf of each statement, which is all that $\mathrm{App}$ needs. Then a logged tag query costs at most one call of $h$, two table lookups, and $v$ multiplications, subtractions and comparisons in $\mathbb{B}$. The first query for each leaf and column adds $O(vt)$ multiplications and one inversion. Each leaf adds one interpolation of $v$ rows on $t$ points, one decryption, one completion and one test of the relation.

*Proof.* Let $I_i$, of degree below $t$, pass through the opened shares of row $i$, and let $`Z=\prod_{o\in O}(X-x_o)`$. The polynomials of degree at most $t$ through these shares are $I_i+K_iZ$, where $K_i$ is the coefficient of $X^t$. A query $(x,j,y)$ belongs to at most one leaf, and if $j\notin O$ it gives $K_i=(y_i-I_i(x_j))/Z(x_j)$. Store $I_i(x_j)$ and $1/Z(x_j)$ at first use, and store for each leaf the first key that passes. ∎

**Assumption (time).** Let $T$ be a strict bound on the time of the attacker, the honest parties and the challenger, with a call of $G$ as the unit. Let validation, and the lemma's costs per leaf and per first query, take at most $T$ in all. Then $T'\le 8T$ with the lemma's decoder.

This is an assumption because the lemma leaves open the time of the final proof's extractor, and the price of a multiplication or a lookup against that of a hash call. Only the bit count uses it. That count charges a collision in an $s$-bit digest at the reduction's time divided by a work factor of about $2^{s/2}$, in the manner of Theorem 41. So it loses at most half a bit when $T'$ doubles, and less while other terms dominate: the instance below has 101.3 bits at $T'=8T$ and 100.3 at $T'=64T$.

*Costs.* We cost one instance, a leaf as in Section D of [the cross-prover batcher](cross-prover-batching.md), for two inputs and two outputs without spend authority. Suppose that the spend takes 60 hash calls and has a core of 4.6 kB, whose encryption adds 35 calls at 136 bytes each. The leaf has $n=2^{16}$, a binary tree of 64-byte nodes, $t=14$, $R=6$, and grinding of 16, 16, 16 and 19 bits. It keeps 199 bytes of digests and six shares of a 32-byte key, or 391 bytes in all, besides a share of the batch proof. At $Q=T$, [we compute](../../code/recursion/release-then-absorb/rerun_bits.py) that the bound gives 101 bits from plain collision resistance, if the final proof has round errors of $2^{-128}$. This leaves out $\mathrm{App}$, and a bound on theft needs the simulator's term as well. The upload is 54 kB and takes 521 hash calls to check if the hash uses TurboSHAKE's 12-round Keccak permutation, or 71 kB and 647 calls with the 24 rounds of SHAKE256.

*Limits.* A single extra opened column reveals the core, and the shares on chain are a covert channel of 192 bytes. The theorem covers one level of merging. Counted without spend authority, Theorem 41 keeps fewer bytes.

Is there a quantum form for supply integrity alone, by [filling a table without state repair](../quantum-proofs/table-filling-extraction.md)? Besides the tag game, it would need to read the final proof against quantum queries. The following lemma does that with a compressed oracle, which keeps a database of the queried points in superposition.

**Lemma (final proof read against quantum queries).** Take a run in the model of Section A of [the quantum ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md), in which all the validators' calls are recorded. Let $Q$ bound the queries plus the recorded calls in the final proof's domain of $G$. Let the final proof have the following format.

- Every oracle value starts with a 256-bit digest. Every input names its kind: a tree's leaf, a tree's node, or a chain call with its shape and step number. The kind fixes at most $m-1$ *slots*, fields that hold a digest. Trees have fixed shapes.
- The transcript is a chain of calls, each with its predecessor's digest in a slot. The first holds all the statements and on-chain data. A round's clear messages and roots lie at or before its last call, whose whole value gives the grinding bits and the challenge, with output blocks bundled by convention (M2) there. Messages after the last challenge are read from the proof.

For every table of $G$ on the domains for challenges and tags, let each prefix of the underlying oracle proof have an exceptional set of values, of density at most $\varepsilon_S$. From every accepted transcript with no exceptional value, let a deterministic decoder return bodies that pass all the covered checks, reading the table only where the validator calls it. Put $`d=\varepsilon_S+mQ2^{-256}<1`$.

Then an extractor that measures the final proof's database once, at the end, leaves the distribution of the run unchanged. It returns such bodies for all accepted final proofs, except with probability at most

```math
\Big(Q\sqrt{2d+4d^2}+\sqrt{Qd/(1-d)}\Big)^2.
```

*Proof.* Sample the other domains first, so that their values are constants. In a database with no two equal digests, read downward from the last call $z$ of a round, along the fixed shape. A slot resolves to the entry of the expected kind with that digest, if there is one, and positions that are not reached get a default value. Call the database bad if two entries have equal digests, or if some such $z$ has a complete chain and a value that is exceptional for the prefix read. The empty database is not bad.

Now add an input $x$ to a database of fewer than $s\le Q$ entries. If it has equal digests, it stays bad. Otherwise, the digests and slots of its entries and the slots of $x$ are at most $ms$ strings. If the new digest is none of them, then no equal digests appear, no reading from an old entry changes, and the reading from $x$ is the one in the old database. So the values that change whether the database is bad have density at most $d$, and Lemma 3 of that page gives the bound.

Recorded calls are entries. So in a database that is not bad, the reading from the last call of an accepted final proof meets the validator's own calls, along the chain and along every opened path. It is therefore an accepted transcript, its prefixes are the readings from the earlier rounds' last calls, and no value is exceptional. The decoder reads the other domains from the recorded calls. ∎

Binary trees, with at most one root per chain call, have $m=3$. Lemmas 5 to 7 of [the cross-prover batcher](cross-prover-batching.md) supply the decoder for its final proof, but for the checks added here it is a hypothesis. The lemma counts queries only, and the time to keep and read the databases would go into $T'$.

### Theorem 44: extraction from nested hash-based batches

Suppose that hash-based proofs are batched, and the batches are batched in turn, all under outside challenges. Each proof's Merkle paths are then checked in its parent's circuit, under a concrete hash, so the extractor cannot find the committed word in a log of oracle queries. It can still work from the top down, reading each level either from the Merkle openings of many reruns or from a symbol, as in Theorem 8.

*Setting.* The random oracle $G$ appears in no relation. Digests and Merkle trees use a hash $h$, for which expected time $\tau$ finds a collision with probability at most $\tau/\mathcal{W}$, or $`\tau/\mathcal{W}_s`$ at the least digest width $s$. The experiment contains all honest parties and can be reset. It makes $Q$ queries in strict time $T$, with honest grinding capped.

A node of level $j$ is an $r$-round public-coin oracle proof about at most $m_j$ lower nodes, one in each *slot*. A message is sent in the clear, under a digest, or as a Merkle tree with $l$ entries, of which $t$ are read. The positions read depend only on the challenges, and the check calls no oracle and rejects erased entries. If round $i$ grinds $b_i$ bits, an answer starts with them, and a *fork point* is a history up to $b_i$ zero bits of such an answer. A rerun starts there and draws the rest of the answer afresh, so it never grinds again for that round. We count $`Q'_i=Q_i2^{-b_i}`$ fork points, where $Q_i$ queries are for round $i$ of the level concerned, and all the $Q_i$ sum to at most $Q$. Three rules tie the nodes together.

- Each answer of $G$ carries a 256-bit *tag*, which goes into the node's next query. A node's *record* holds all that its check reads apart from the body, including its weights, its challenges and its last tag. Its *name* is $G(\text{record})$.
- A leaf's first query holds its type, the hash $G(x)$ of its statement, and the public values that its check reads. A parent's first query holds its type, its level, and the type and name of each slot.
- The verifier recomputes the name of every slot, cut or not, whose record values enter its checks. Barring a guess or a collision, the names, tags and values $G(x)$ that it recomputes were answered before they were used.

Next we say which nodes are to be read. A *top* is a node whose body the final proof opens. In an accepted proof, a top, or a nonempty slot of an active node, is *active* if the verifier also rebuilds its record, for the slot's type, from the first query on. Only leaves are simulated, and the simulator programs a leaf's later queries only after its first. A node is *unsimulated* if its first query was never programmed.

An active top is *needed* if the final proof's straight-line extractor returned a valid body for it. An unsimulated record is needed if its slot is active in some accepted occurrence of a parent's first query, and we keep one such record for each first query. We assign it one such slot and parent query, and read it from that slot of the needed record with that query. Every chain of assigned parents ends at a needed top, and consensus allows at most $\nu$ needed nodes per level. After a guess or a collision as above, or if the extractor fails on an active top, nothing is needed.

*Hypotheses on each node.* We assume two properties.

- *One word.* Unless some challenge is bad, which has density $\varepsilon_i$ in round $i$, an early prefix of an accepted transcript determines one valid word $\omega$. The slices of $\omega$ pass the checks of the named records in all slots not typed as empty, cut or not, and any symbols shown are true of $\omega$.
- *Decoding.* The positions are drawn after that prefix, one from each *stratum* of a partition of the entries. Unless acceptance needs a bad challenge, a set of *clean* positions is fixed before they are drawn, and $\omega$ can be decoded from $a_0+2e$ entries of which $e$ are unclean. Reading an unclean position needs a bad challenge, of density $`\varepsilon'_i`$, that comes no earlier than the positions.

We take these from the proofs of Theorem D1 of [the cross-prover batcher](cross-prover-batching.md) and of Theorem C and Lemma 5 of [its short batch proof](../short-proofs/short-batch-proof.md). Part B of [the supplement](../short-proofs/release-absorb-proofs.md) gives instances, using Lemma 1 and Theorem PP of [the short block proof](../short-proofs/short-block-proof.md). That Lemma 1 rests on Assumption (row form) there.

*Reading a level.* Let $X_j$ be the expected time spent reading level $j$; the final proof costs none, because $T$ counts verifying it and running its extractor on every output, as in Theorem 8. Obtaining the bodies of level $j$ from above costs $`C_j=\sum_{i>j}m_iX_i`$. Write $Q'$ for the number of fork points in the round concerned. The searches for collisions in digests and in Merkle trees take time

```math
t_0=\nu T+\sum Q'_iT+(r+1)C_j,\qquad t_1=\nu T+C_j+(l+1)Q'T+(t+1)C_j,
```

where the last two terms of $t_1$ are summed over the node's trees. A level is read in one of two ways.

**(F) By forking.** Rerun $S$ times from the challenge that draws the positions, and keep a scheduled number of new entries from each rerun, $a_0+2e$ in all, for an $e$ that is fixed with the schedule. Let $\kappa$ bound the probability of falling behind this schedule, counted on the actual strata as in Lemma (miss mass) of the supplement. The time is $X_j=(S+2)(Q'T+C_j)$, so it multiplies from level to level. With $A=\min(S,(a_0+2e)/(e+1))$, the expected number of failures is at most

```math
B_j=\sum Q'_i\varepsilon_i+Q'\kappa+\frac{2t_0}{\mathcal{W}_s}+(1+A)\left(\frac{4t_1}{\mathcal{W}}+\sum Q'_i\varepsilon'_i\right).
```

If further rounds follow that challenge, $`2t_0/\mathcal{W}_s`$ also goes inside the last parentheses.

**(S) By a symbol.** The node shows $\omega a$ in the clear, for a uniform $a\in\mathbb{K}^k$, where $\mathbb{K}$ is the field of the challenges and $\omega$ has $k$ columns. The challenge $a$ comes after the prefix that determines $\omega$, and before a batching challenge. Apply Lemma 7, with $|\mathbb{K}|\ge2k$, $\mu=1/|\mathbb{K}|$ and terms $\alpha_j$ and $\zeta_j$. The time is at most $(3.36k/\alpha_j+6k)Q'T$, with no term for the levels above, and $B_j$ is as before with $A=\kappa=\varepsilon'=0$. This is the lifting property of Theorem 8 for such nodes.

**Theorem 44 (nested batches).** Take trees without cuts, in the setting and under the hypotheses above. Put $\alpha_j=\zeta_j=0$ for a level read by (F), and let $`\Psi_j=m_j\max_{i<j}\Phi_i`$ and $\Phi_j=\alpha_j+(1+\alpha_j)\Psi_j$. In expected time $T+\sum X_j$, an extractor finds a witness for every active unsimulated leaf, one for each first query. It fails with probability at most the final proof's error, plus about $4QT/2^{256}$, plus

```math
\sum_j\left((1+\Phi_j)B_j+(1+\Psi_j)Q'\zeta_j\right).
```

*Proof sketch.* Lemma 7 and the weights of Theorem 8 use only that trials from a fork point draw an independent challenge with its own distribution. That holds for the fork points defined here. It holds beside the simulator too, which is part of the machine that is rerun: a later query carries the tag of the one before, so barring a guess or a collision, no query of an unsimulated node is programmed. At each fork point, take as references the majority preimage of each digest and the likeliest entry at each position. They serve the analysis and are never computed. A run that deviates from them clashes with a checked rerun a half or a quarter of the time, which gives a collision. Reruns that miss the position in question are dropped before the parent is opened, so the parent is opened $t$ times rather than $l$ times. A run that does not deviate agrees with a candidate fixed before the challenge, so the hypotheses apply to it, and Markov's inequality bounds the unclean samples. A node fails only through one of these events, a missed entry or symbol, or a failed parent. The weights of Theorem 8 add these up: a failure is charged for all that it spoils below it, so $\Psi_j$ covers the $\Phi$ of at most $m_j$ children, and is 0 at the leaves. ∎

The definitions allow for cuts, and whether the theorem holds with them is open. [Our count of rewinds for Kilian's protocol](kilian-rewinds.md) applies similar reruns to interactive Merkle-based arguments.

*Costs.* [We evaluate](../../code/recursion/release-then-absorb/rerun_bits.py) the bound at $Q=T$ for two levels, both read by (F): 1,024 leaves that each prove one Merkle path, with no spend authority, under one batch. Leaves and batch have the shapes in Section F of [the short batch proof](../short-proofs/short-batch-proof.md), whose outer proof is the final proof. A leaf reads 16 columns and grinds 16 bits at its last challenge. The batch has 64-byte hash words, reads 224 entries and grinds 20 bits at the positions. It and the final proof have round errors of $2^{-113}$. Then (F) takes about 410 reruns for a leaf and 2,000 for the batch.

A leaf keeps four digests, which must be wide enough for the term $`2t_0/\mathcal{W}_s`$, where $`\mathcal{W}_s=2^{s/2-1}`$. Here $t_0$ is about $11QT$, and a guarantee of 100 bits for the proof system alone takes 52 bytes per digest. With its share of that page's batch proof, a leaf keeps about 270 bytes if the hash uses TurboSHAKE's 12-round permutation, and about 295 with SHAKE256. If the statement's 256-bit hashes are counted, the reduction guarantees 58 bits.

The count takes $\nu=2^{20}$ and $\mathcal{W}=2^{254.5}$ for the trees of both levels, with $e=\varepsilon'=0$ at a leaf and $e$ near 1,200 at the batch. Taking $`\mathcal{W}_s=2^{s/2-1.5}`$, on the scale of that $\mathcal{W}$, still gives 100 bits at 52 bytes. The batch proof is taken at its measured size, which is for digests of 32 bytes.

The bits measure $T$, which includes decoding every accepted final proof. By Section F of the short batch proof, $T$ can then exceed the attacker's own time by up to about ten bits. At $T=2^{10}Q$ both counts fall by five bits, from 100.7 and 57.9 to 95.8 and 53.0 bits of $Q$. Then 100 bits take 55 bytes per digest, or about 280 and 306 bytes per leaf.

Reading by (F) also works on a wallet that answers further position challenges on one Merkle root, so a wallet must not do that.

### Lemma 45: a smaller Module-SIS bound for the padded node

The padded node's soundness proof turns two openings of one commitment into a kernel vector of norm up to $660B$, where $B$ bounds the fold. That figure takes each challenge at its worst complex embedding. Averaging over the embeddings gives a much smaller one, and some multiple of the kernel vector has a norm within twice that average.

*Setting.* Let $R=\mathbb{Z}[X]/(X^{64}+1)$, and write $v_k$ for a vector's length at embedding $k$. Commitments, kernels and units are taken modulo the node's prime $p$. Fix everything in the fold but one column's challenge $c$. A *line* is the set of accepted pairs $(c,z)$, so $`Az=U^{*}+cU`$ under the node's key $A$, with $|c|^2\le L$ and $|z|\le B$. A *loose opening* of $U$ is a pair with $A\bar{z}=\bar{c}U$, and stands for the fraction $\bar{z}/\bar{c}$. We require every loose opening, in the node's relation or outside it, to be exact with norm at most $B$, or else to have a unit $\bar{c}$ with $|\bar{c}|^2\le 4L$ and $|\bar{z}|\le 2B$.

**Lemma 45 (shorter kernel vectors; part (e) is a sketch).**

- (a) *Mean.* Two different openings of one commitment give a nonzero kernel vector whose $v_k$ have mean at most $8\sqrt{L}B$.
- (b) *Balance.* If the mean is at most $G$, then one exact SVP call in dimension 64 finds a nonzero multiple of the vector with norm at most $1.911G$.
- (c) *Cap.* A check that is never switched off enforces $L=170$, with $L$ hashed. The 31 fold challenges of a run are drawn as before, and in the blind node they all pass with probability 0.975, up to the distance $e$ of Lemma 4(a), for every hash and witness.
- (d) *Ruled lines.* Take 128 points of a line, with distinct $c$. Either some $(c_2-c_1)(z_3-z_1)-(c_3-c_1)(z_2-z_1)$ is a short nonzero kernel vector, or 31 of the points are collinear. These include a close pair, whose challenges differ by a unit at $L=170$, and we call its opening *ruled*. If all loose openings are exact or ruled, then the kernel vector, from a triple or from two different openings, has $v_k$ of geometric mean at most $2.812\sqrt{L}B\approx 37B$. Lines with fewer points count as failures.
- (e) *Dual.* Take a Module-LWE instance over $R$, or over a ring containing $R$, with centered i.i.d. secret and error and a sample for each of the key's $2^{11}$ columns. Its *relative noise* is the noise's standard deviation over the modulus, including the error from switching to the key's modulus. There is a reduction from deciding this instance to finding such kernel vectors, which needs their geometric mean times the relative noise to be at most about 0.23. The reduction solves exact closest vector problems in dimension 64, and divides the advantage by 16 to 32.

*Proof.* (a) The vector is $\bar{c}'\bar{z}-\bar{c}\bar{z}'$. A squared norm is the mean of the squared lengths at the embeddings, so Cauchy–Schwarz over $k$ bounds the mean length of each product by $2\sqrt{L}\cdot 2B$.

(b) The vector's multiples form a lattice of dimension 64 inside the kernel. Its rotations are a basis, whose Gram matrix has the eigenvalues $v_k^2$. If the shortest nonzero multiple has norm $\lambda$, then every principal minor of size $m$ is at least $(\lambda^2/\gamma_m)^m$, where $\gamma_m$ is Hermite's constant. Summing the minors gives, for every $t>0$,

```math
\prod_k(1+tv_k^2)\ge 1+\sum_{m=1}^{64}\binom{64}{m}\left(\frac{t\lambda^2}{\gamma_m}\right)^m.
```

From a weighted sum of the logarithms at four values of $t$, [we compute](../../code/recursion/release-then-absorb/kernel_vectors.py) in floating point that $\lambda$ is at most 1.84 times the mean of the $v_k$. So 1.911 holds with some room.

(c) The check adds up weights of the challenge's digits, each at least the digit's square, and an honest prover takes the squares. The blind node meets the conditions of Lemma 4(a), so its challenges are $e$-close to uniform whatever the hash and the witness. A uniform challenge in $`\{-2,\ldots,2\}^{64}`$ has mean squared norm 128, and [we compute](../../code/recursion/release-then-absorb/dual_route.py) that all 31 stay within 170 with probability 0.975.

(d) The combination lies in the kernel, and vanishes exactly when the three points are collinear or the first two coincide. Let $s_k$ and $`s'_k`$ be the standard deviations of the points' $c$ and $z$ at embedding $k$. Their mean squares over $k$ are at most $L$ and $B^2$, so the products $`s_ks'_k`$ have mean at most $\sqrt{L}B$. Draw three points independently and center them. The combination is then a signed sum of the six products $c_iz_j$ with $i\ne j$, and its squared length at $k$ has mean at most $`6(s_ks'_k)^2`$. If no 31 points are collinear, then it is nonzero with probability at least $(1-1/128)(1-30/128)>0.759$. Condition on that event, and apply Jensen's inequality to the mean of $\log v_k$ over $k$. Some triple has geometric mean at most $`\sqrt{6/0.759}<2.812`$ times that of the $`s_ks'_k`$.

Otherwise take $n=31$ collinear points, with $z_i-z_j=(c_i-c_j)\omega$ for one fraction $\omega$, and let $s_k$ and $`s'_k=s_k|\omega|_k`$ now refer to these. At each embedding their challenges are $n$ points in the plane. Spread each over a disk of radius $r$. This gives a distribution of variance $s_k^2+r^2/2$, and among those of given variance the uniform disk has the largest mean of $\log|x-y|$, which is $\log R-1/4$ at radius $R$. Spreading does not lower that mean between different points, because $\log|x|$ is subharmonic. At $r^2=2s_k^2/(n-1)$, this bounds the geometric mean of their distances by $\kappa s_k$, where $\kappa^2=2e^{-1/2}n^{n/(n-1)}/(n-1)$. Averaging over the pairs picks one whose difference $\bar{c}$ has geometric mean over the embeddings at most $\kappa$ times that of the $s_k$. Its field norm is at most $`(\kappa^2L)^{32}<2^{253}<p`$, so it is a unit.

Two ruled openings cross-multiply to $\bar{c}\bar{c}'(\omega-\omega')$. Geometric means multiply, so that of its lengths is at most $\kappa^2$ times that of $`s_kt_k(|\omega|_k+|\omega'|_k)=t_ks'_k+s_kt'_k`$, where $t_k$ and $`t'_k`$ belong to the second line. The arithmetic mean of this is at most $2\sqrt{L}B$, which gives the constant $`2\kappa^2<2.812`$. A ruled opening and an exact one $z$ give $\bar{c}(\omega-z)$, and in the same way the smaller bound $\kappa(1+\sqrt{L})B$.

(e) *A sketch.* We adapt the standard duality between SIS and LWE (see [Peikert's survey](https://eprint.iacr.org/2015/939)), by which someone who is handed a short kernel vector can tell LWE samples from uniform ones. Switch the modulus by rounding to the lattice $E_8$, and hide the rounding behind a random mixing of the key's rows, as in Lemma M+ of [the lattice merge proof](lattice-proof-node.md). Pair the kernel vector with the samples, and scale embedding $k$ of the result so that the noise has unit variance there. The scaled lattice of multiples of the modulus has volume $g^{-n}$, where $n$ is the dimension and $g$ the product in (e). Accept if the result lies within squared distance $un$ of that lattice. LWE samples pass with probability at least $1-1/u$ by Markov's inequality, and uniform ones with at most $g^n$ times the volume of the ball. At $u=16/15$ the first is $1/16$, and [the second](../../code/recursion/release-then-absorb/dual_route.out) stays below $1/32$ up to $g=0.231$ for $n=64$, and $0.234$ for $n=2{,}048$. No radius helps once $g$ nears $1/\sqrt{2\pi e}\approx 0.242$. ∎

*One step.* Take the padded node's one-step soundness, for tables that encode its checks, with the extractor of part (b) of Lemma (reference run) in the lattice merge proof. The setting is interactive and in expected time, the key's seed is programmed, and $B^2=2^{42}-1+5\cdot 2^{37}$ is the node's bound with padding. Lemma 45 then gives two routes, in which only the security proof solves lattice problems.

| Route | Parts used | Runs | Error, besides the digest terms | Assumption |
| --- | --- | --- | --- | --- |
| First | (a) to (c), and a search | 35 | About $2^{-135}$ | Module-SIS at $199.3B$, in place of $660B$ |
| Second | (c) to (e), with ruled openings in the relation | 3,941 | $2^{-134.6}$ | Decision Module-LWE |

In the first route, 199.3 is $1.911\cdot 8\sqrt{170}$. [The search](../../code/recursion/polynomial-oracle-folding/enumerate.cpp) is the one used for the open node, and finds no nonzero element of squared norm at most 729 in a prime ideal above $p$. A difference of capped challenges has squared norm at most 680, so it is zero or a unit. In the second route the extractor collects 128 points on each of 31 lines. Let $m$ be the number of points wanted on a line, the first run's included. The extractor draws challenges without replacement, so they are distinct. If $k\ge m$ of the $5^{64}$ values give a point, it enters the line with probability $k/5^{64}$ and then makes $(m-1)5^{64}/k$ draws on average, so the runs number $4+31\cdot 127$ at $m=128$. Lines with fewer points are entered with probability below $m/5^{64}$, and cost no more. So the error is $2^{-135}+31\cdot128/5^{64}+64725/p$. In the first route only lines with a single point fail, and 1 stands for 128.

The table is for one run, with one draw of the fold challenges. Nonces for the fold cost what part (c) of Lemma (reference run) says.

Because of the cap, some runs of a release restart from their first message. If the hash behaves randomly, a run completes with probability 0.999 when there is no cap (Theorem H″ of the lattice merge proof), and hence [fails](../../code/recursion/release-then-absorb/dual_route.out) with probability 0.026 when the cap applies. We permit 27 runs instead of 16; the probability that all of them fail is below $2^{-142}$. The bounds in that theorem and in Lemma (tail cuts) increase proportionally. Under the node's hiding hypotheses, releases of two inputs sharing one public part are then at distance at most $2^{-129.7}$. If the samplers' tails are cut, the figure becomes $2^{-128.9}$, under that proof's Assumption (samplers).

*Published instances.* After a modulus switch to 21 rows, in the manner of Lemma M+, the first route reaches a Module-SIS instance in Table 7 of [Wang's CauchyFold](https://eprint.iacr.org/2026/2011). The second reaches the decision Ring-LWE instance in Table B.2 of [Jeudy and Sanders](https://eprint.iacr.org/2025/1225), for which they estimate a block size of 581, and we assume that it stays hard with $2^{11}$ ring samples. [A program](../../code/recursion/release-then-absorb/key_switches.py) builds the roundings of both switches at full size and measures their errors. Counting the solver's expected runs and the factor on the advantage, [we compute](../../code/recursion/release-then-absorb/dual_route.out) losses in expected time of $2^{10.7}$, and of $2^{17.5}$ to $2^{18.5}$. These leave out the lattice problems in dimension 64, whose time is added once per solver: one SVP call on the first route, and 32 closest vector calls on the second, where the ring has degree 2,048. Both fits are narrow: at the lemma's constants, they fail if $B$ grows by 2.4% and 3.2% respectively. The second also fails if coordinates are rounded one at a time.

[The core-SVP estimate](../../code/shared/lattice_size.py) gives the first instance a block size of 657, against 638 for SIS in ML-DSA-65. The second instance has a ternary secret, and its 581 is below that set's 624 for LWE. Suppose that these instances are hard only for strict time, so that time $t$ wins with advantage at most $t/\mathcal{W}$. Stop the search for a kernel vector at time $t$. By Markov's inequality this adds its expected time over $t$ to the error, and the factor on the advantage multiplies only $t/\mathcal{W}$. The best $t$ then [bounds](../../code/recursion/release-then-absorb/dual_route.out) the lattice term of the error by $2\sqrt{\mathrm{loss}\cdot T/\mathcal{W}}$ for a prover of time $T$. With $\mathcal{W}=2^{0.292b}$ at block size $b$, this reaches $1/2$ at $T=2^{177}$ on the first route. On the second, at the larger loss, it does so at $2^{147}$, and is $2^{-10.6}$ at $T=2^{128}$.

*Limits.* The second route says nothing at depth, and the first narrows the openings that a recursive extractor must return. Each further level multiplies the runs in every term, and Fiat–Shamir multiplies them by the number of queries. A second fold under the same key needs the same cap and the same $B$. The digests rest on a separate SIS instance, stated by [Dao et al.](https://eprint.iacr.org/2026/1983)

### Theorem 46: comparing counters on fewer edges

A step counter is there to make backward walks end, but many edges need no help with that. A walk can move to a lower type only a few times, and a step that uses up a bounded quantity cannot repeat for ever. So the circuit has to compare counters only on the edges that remain.

*Setting.* Take the model of Theorem 38 over $`\mathbb{F}_p`$, with $p>2^{34}$. A release copies the header and the counter from one child, which is not itself a release. Map the headers to a finite partially ordered set of *strata*, with unclassified headers in the least one. Each stratum has a measure $\mu$ on its headers, a bound $m$, and one set of $c$ integers in $[0,2^{32})$. The parent's constraints alone put every edge to a present child, other than those copies, in one of three classes.

- The edge descends to a lower stratum.
- It keeps the stratum and moves $\mu$. This happens at most $m$ times along a walk whose other edges keep $\mu$.
- It is *compared*. It keeps both, the parent's counter lies in the stratum's set, and the parent's counter minus the child's, less one, lies in $[0,2^{32})$.

Only in the last class does the truth of a constraint depend on the child's counter.

**Theorem 46 (a local counter).** A walk of extracted steps has at most $2\sum(m+1)(c+1)$ nodes, where the sum is over the chain of strata that it visits. If $m=0$ and the stratum is entered only at the root, then $c$ may be replaced by the root's counter plus one.

*Proof.* Drop every release but a final one, which leaves at least half of the nodes. The walk visits each stratum in one piece, since it can only descend. There the moves of $\mu$ split it into at most $m+1$ stretches of compared edges. Along two consecutive compared edges both parents' counters are in range, so the comparison holds over $\mathbb{Z}$ and the counter falls. Hence a stretch has at most $c+1$ nodes. ∎

*An instance.* [The stamp rule](lattice-node-stamp-rule.md) puts this to use in [the lattice-node design](../systems/lattice-node-design.md), where a proof's counter is known as its *rank*. Within that design the rule is optional, and its default profile takes it as given that walks end. Under the rule, proofs of the lower types travel with a counter that is a constant of their type and format. When a proof of the top type is sent over a given channel, the anchor, the expiry and the set size determine its counter. A receiver tests the full header and the exact counters of whatever it is sent. Any verifier of a final proof checks for one terminal constant. When a walk begins at a root whose counter does not exceed that constant, Theorem 1 of the stamp rule limits it to $2^{24.7}$ nodes (counting heights in units of eight blocks). This covers the main steps of the design, but not options that replace them, for example the gap tree of its Appendix E or trees that validators build. Theorem 40's figure for the hiding node was $2^{41}$. The padded node's own types are acyclic only if each of its steps draws its evidence exclusively from published sets.

That page also gives the rules that the design's wallets follow, such as merging only anchors on one chain, and what the rule costs. Under those rules, and barring a collision, a shown counter does not depend on private work, and the added constraints leave room for honest work of the shapes that Assumptions NM and NJ describe (Theorem 2 there). Fee increases lie outside those assumptions, and they and forwarded proofs can still show something of a wallet's state. On a proof from the network, the identity step and cuts must wait for the next anchor, someone who keeps stuffing the proof with junk can renew that wait, and a proof at the terminal constant cannot be built on.

### Hidden children and absence: an open problem

Is there a cheap way to hide a merge's children, or to prove that a nullifier is absent from many epochs, with no oracle inside a circuit? We know none, apart from [registering claims on the ledger](ledger-registered-claims.md). For absence, one idea may help. A key registered on the ledger precedes the ledger's later challenges, so a selectively sound argument should be sound for registered keys. That reduction would lose a factor of queries times keys, and need a programmable oracle, a readable digest of the chain and extractable keys.

### Theorem K1: a contribution verifies alone

Could a holder's message to an absorber be something weaker than a proof? If anyone can supply the rest of the joint proof, then a verifier can do so too, and check the result. So the message is already a proof.

*Setting.* The holder of component $i$ sends one message $o$, for a statement $x$, a port $p$ and a label $\ell$. Its *ancestors* are the messages that precede it. Verification is a stateless public function of the final string and a fixed snapshot of the ledger, and no other honest party or clock takes part. The extractor returns a *derivation* of the output, in which each leaf comes with a witness or a pointer to an honest message.

**Theorem K1 (a contribution verifies alone).**

(a) Let a public algorithm $\mathrm{Cmp}$ sample all the other components, keys included, from $(x,p,\ell)$ and the ancestors of $o$, so that the glue holds. The ancestors can be sampled too, or else they join the statement. Let every valid derivation of the output contain the leaf $(x,p,\ell)$ at component $i$, except with probability $\varepsilon_b$. Let $V(o)$, which also reads the ancestors sent with $o$, run $\mathrm{Cmp}$, absorb, make the final proof and verify it.

Suppose that the joint proof hides $w_i$ from all the others, who may learn $p$, and that derivations can be extracted with error $\varepsilon$ while the messages of $i$ are simulated and all other components are corrupt. Then $(o,V)$ is a zero-knowledge proof for $R_i$ with public ports and tag $\ell$, under the joint proof's setup. It is true-simulation extractable, that is, extractable beside simulated proofs of true statements, with error $\varepsilon+\varepsilon_b$.

(b) Let the joint proof accept no spend whose message $m$ the device has not approved, even if the host is corrupt. Take as the verification key the note, the host's state and the snapshot, and as the signature the device's replies with the host's randomness. This scheme is unforgeable under chosen messages.

*Proof.* (a) Completeness holds because $o$ works for every value of the messages that are not its ancestors. Zero knowledge is hiding against the coalition of all other components. A forger followed by $V$ is an attacker that corrupts those components and sees simulated messages of $i$. Its derivation has the leaf $(x,p,\ell)$, with a witness or a pointer to an honest message. The pointer is excluded, because $(x,p,\ell)$ was never requested.

(b) The verifier reruns the host on the replies, verifies the result, and checks that its message is $m$. A forgery is an accepted spend that was not approved. ∎

If $\mathrm{Cmp}$ needs other parties' secret keys, then (a) gives only a proof for a designated verifier. [Goldreich and Oren](https://doi.org/10.1007/bf00195207) (Journal of Cryptology, 1994) show that one message cannot be zero knowledge for a language outside BPP without a setup. The same goes for a hard relation, so a zero-knowledge release for one needs an oracle or a setup. Witness indistinguishability escapes this.

### Theorem K2: one free party per challenge

A seed-only holder that is sent the same request twice uses the same mask twice. If someone else can change the challenge without changing the request, that party collects several answers under one mask. This is the reset attack of [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022), which we state for a holder that may often refuse to answer.

*Setting.* We say that a holder $P$ is $(k,\theta)$-*leaky* if, when one mask meets $n$ uniform challenges, any $k$ accepted answers give its secret, except with probability $\theta(n)$. A Σ-protocol with challenge set $C$ has $k=2$ and $\theta(n)=n^2/|C|$.

**Theorem K2 (one free party per challenge).** Let $P$ be seed-only and $(k,\theta)$-leaky, with its mask fixed by a request $\mathrm{in}$. Let the host and the corrupt parties resample a later input to the challenge, which has min-entropy $\mu$ given the seed, the oracle $G$ and $\mathrm{in}$. Let nobody, $P$ included, select on the output of $G$. If $P$ answers with probability $g$, then $n=\lceil4k/g\rceil$ resets give the secret with probability at least

```math
g/4-n^2 2^{-\mu}-\theta(n).
```

If $P$ tries $L$ oracle points per run, read $nL$ for $n$ in the last two terms.

*Proof.* By Markov's inequality, with probability at least $g/2$ over $(\mathrm{seed},G,\mathrm{in})$ the conditional rate of success is at least $g/2$. Given these three, reruns are independent and reuse the mask. They reach $k$ successes in at most $2k/g$ expected runs, and so within $4k/g$ runs with probability at least one half. So $k$ answers arrive with probability at least $g/4$. Now drop the conditioning. The oracle points are distinct except with probability $n^2 2^{-\mu}$, distinct points give uniform challenges, and $k$ answers to these fail to give the secret with probability at most $\theta(n)$. Subtract both terms. ∎

*Counting challenges.* Suppose that two such holders, either of which may be corrupt, share a challenge that reads both first messages. One of the two masks is fixed first, so the other holder must be unable to get $k$ different values accepted. [Nick, Ruffing, Seurin and Wuille](https://eprint.iacr.org/2020/1057) ensure this by proving that nonces were derived correctly, and Theorem 22 gives another check. Without such a check, each of $t$ devices needs its own challenge, and so does a host that proves again by Fiat–Shamir. The $t+1$ oracle points may lie on one sequential chain.

Answers made with a trapdoor are not leaky, so they may all answer one point, which must name the set of keys being approved. On the other hand, a host's stored masks or tickets fall under the theorem as soon as its disk can be rolled back.

### Theorem K3: hiding composes

Strangers will merge, cut and replay a release, and the host can ask for it again. Can any of this reveal more than the release does alone? The strangers are the easy part, since whatever they compute from a real release they could compute from a simulated one. Repeated requests need more care. If the holder derives its randomness from everything that it was sent, then an equal request gets an equal reply, and any other request gets masks that look fresh. This is how [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022) protect provers from resets.

*Setting.* Each honest holder makes a release in one touch, possibly after some rejected attempts. An attempt asks the oracle $G$ at $r$ points. An efficient simulator, given the statement and the commitments to ports but no witness, makes the release within distance $\zeta$, together with every point that the released attempt asks. We need four conditions.

1. The prover's randomness is $\mathrm{PRF}(\mathrm{seed};\text{program, parameters, whole input})$, under a key that is independent of all witnesses.
2. Each oracle point contains the attempt's first message. On every input this message has min-entropy $\mu$, given any output that does not release it.
3. The holder validates the attacker's inputs and children, with a verdict that can be computed efficiently from public data.
4. No relation being proved contains $G$.

The simulator learns which whole inputs are equal. An honest holder's seed is never opened. The attacker does not see how many attempts a release took, unless the simulator makes that number too. If attempts are capped, a refusal after the last one is an output that the simulator must also make. Let $q$ count all attempts, rejected ones included, and let $Q$ count the attacker's queries and those that holders make while validating. Write $`\mathrm{Adv}_{\mathrm{links}}`$ for the advantage against the hiding of all the commitments to ports at once, and $`\mathrm{Adv}_{\mathrm{PRF}}`$ for that against the PRF under all the holders' keys at once.

**Theorem K3 (hiding composes).** Under any schedule of merges, cuts and replays, the advantage against hiding is at most

```math
\mathrm{Adv}_{\mathrm{PRF}}+\mathrm{Adv}_{\mathrm{links}}+q\zeta+qr(Q+qr)2^{-\mu}.
```

If the simulator programs nothing, and is $\zeta$-close for every $G$ when it reads its challenges from $G$, then condition 4 is not needed and the last term drops.

*Proof.* Replace the PRF by a random function. An input that was seen before replays the earlier output. For each new input, run the simulator, and program the $r$ points that it outputs with their challenges. This shows only if a point was already defined, or if a point of a rejected attempt is asked later. By condition 2, that has probability at most $(Q+qr)2^{-\mu}$ for each of the $qr$ points. Then use hiding to replace the commitments to ports. Everything that an absorber does is now a computation on simulated objects. ∎

For $k$ independent keys and $N$ commitments, hybrids bound $`\mathrm{Adv}_{\mathrm{PRF}}`$ and $`\mathrm{Adv}_{\mathrm{links}}`$ by $k$ and $N$ times the advantage against one. Let the PRF be an oracle on a uniform 256-bit seed, and let $Q$ count the attacker's queries to it too. Its term is then $k^2/2^{257}$ for equal seeds, plus $kQ/2^{256}$ for classical queries or $4(Q+1)\sqrt{k}/2^{128}$ for quantum ones.

The form without programming gives hiding only, and extraction does not follow from it. It also asks for more than closeness at each fixed challenge, unless $\zeta=0$, because a fixed $G$ can send each first message to a challenge at which it is badly simulated.

The proof needs the output to be a function of the whole input, and an implementation can easily lose this. It may accept any valid grinding nonce, or take an input after its masks are fixed, or suffer a memory fault between deriving a mask and hashing. Each can make one mask meet two challenges, and [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) use such faults against deterministic lattice signatures. Accepting only the least valid nonce mends the first of these, at the price of repeating the search, and the second needs every input to arrive before the masks are derived. Computing everything twice from the input, one run after the other and with no intermediate value shared, and releasing only equal results, keeps a single transient fault in either computation from putting one mask under two challenges, since the other one is then correct. It does not stop [ineffective faults](../signing/aes-proof-signature-faults.md): whether a faulted request releases anything can show a secret bit.

The form for quantum queries is given above, with Theorem 23.

### Theorem K4: one instruction suffices

Which checks does a merge still make once commitments and hashes are idealized away? To find out, we let a trusted party do the folding, through a single instruction called Draw. A prover hands it a polynomial curve that passes through the prover's own witness and its children's points, and gets back a random point of that curve. The checks that Draw makes are the base rule, the link and provenance.

*Setting.* Fix a universal step, a polynomial map $\Phi:\mathbb{F}^M\to\mathbb{F}^m$ of degree $d$, where $\Phi(v)=0$ says that $v$ is a correct execution of an allowed step. The vector $v$ has one slot for the step's output and one for each child's. Let $`\mathcal{V}=\{(v,\Phi(v))\}`$ be the graph of $\Phi$. Proofs are replaced by *tokens*, each a pair of an output $a$ and a point $P$. A token is *valid* if Draw has recorded it and $P$ lies in $\mathcal{V}$.

Draw takes an output $a$, a set $S\subset\mathbb{F}$ and a curve $\gamma(X)=(v(X),e(X))$. The set holds 0 and one further element $s$ for each child $(a_s,P_s)$. The degrees must satisfy $\deg v\le|S|$ and $\deg e\le D=d|S|$. Draw checks three things.

1. *The step and its base rule.* We have $e(0)=0$, and $a$ fills the output slot of $v(0)$. Each child slot that has no element of $S$ holds a reserved value, which $\Phi$ treats as an absent child.
2. *The link.* For each child, $\gamma(s)=P_s$.
3. *Provenance.* Each $(a_s,P_s)$ has been recorded, and $a_s$ fills child slot $s$ of $v(0)$.

It then draws a uniform $\rho\notin S$, reusing the earlier value if the whole input was seen before, and records and returns $(a,\gamma(\rho))$. It keeps $\rho$ to itself. If it showed $\rho$, as in folding with public challenges, the input would need a secret salt.

**Theorem K4 (one instruction suffices).** Given a PRF, a commitment computed inside $\Phi$, and pairwise keys for sums that are not covered, Draw realizes every joint proof whose glue is covered or is a sum, up to equality of whole inputs. A token serves as its own final proof. For $q$ draws and checks of validity, $n$ honest tokens and the largest $S$ used, the error is

```math
\frac{qD}{|\mathbb{F}|-|S|}+\frac{qn}{|\mathbb{F}|^{M}},
```

plus the terms for the PRF and the commitment.

*Proof sketch.* An honest party validates its children, and interpolates its witness $v_0$ and their vectors $v_s$. To mask the result it adds $Z(X)r$, where $`Z=\prod_{s\in S}(X-s)`$ and $r$ is a PRF of $(v_0,\text{all }v_s,a,S)$ under a key independent of the witnesses. It sets $e=\Phi(v(X))$. Since $Z(\rho)\ne 0$, the returned point is uniform in $\mathcal{V}$, and can be simulated without a witness.

For extraction, call a draw *bad* if $\gamma(\rho)\in\mathcal{V}$ although $\Phi(v(X))\ne e(X)$. A nonzero coordinate of the difference has at most $D$ roots, which gives the first term. If no draw is bad, then the whole curve behind an attacker's valid token lies in $\mathcal{V}$. At 0 this says that $\Phi(v_0)=0$, which gives the step's witness. At each $s$ it says that the child is valid. A token may be recorded more than once, so we follow each one to the first draw that recorded it. That draw's children were recorded earlier, so the walk down ends, and it meets at most $q$ distinct draws.

Two attacks on honest tokens remain. To use one that it was never given, the attacker must guess its point, which gives the second term. It could also test a guess at a witness, by submitting the honest party's curve and seeing whether the same point comes back. To rebuild that curve it must guess $\rho$, which succeeds with probability at most $|S|/(|\mathbb{F}|-|S|)$. Such a draw is not bad, and $D\ge|S|$, so the first term covers it.

For covered glue, each port gets a commitment with shared fresh randomness and a common tag, and the party that may know all the ports proves the predicate. For a sum, party $i$ exports $`p_i+\sum_j\pm m_{ij}`$, where the masks $`m_{ij}`$ cancel in pairs. Each is a PRF, under an authenticated key $`k_{ij}`$, of a description of the joint proof that fixes $p_i$. Both parties prove $`m_{ij}`$ against one commitment to $`k_{ij}`$, and range checks keep the sum from wrapping around. ∎

The depth is absent from the bound because the trusted party sees every curve, so nothing has to be rewound. The commitments to ports are public, so a prover can recognize its own contribution later. And a sum leaks the total of the honest ports, whether or not the glue holds.

### Theorem K5 and Lemma K6: no commitment has everything

Shor's algorithm breaks the binding of Pedersen commitments. Could a different group keep all their properties and survive? It could not. If commitments add without limit and have short, unique strings, then committing is a periodic function, and quantum computers find periods.

Results of this kind are known. [Armknecht, Gagliardoni, Katzenbeisser and Peter](https://eprint.iacr.org/2014/029) prove one for encryption that is an exact homomorphism of abelian groups, and [Alamati, Montgomery and Patranabis](https://eprint.iacr.org/2019/608) for one-way functions that are such homomorphisms. The first paper also bounds the probability of sampling a generating set of a subgroup from an arbitrary, unknown distribution, a task close to that of our counting step in part (c). The passage from a semigroup to a group in parts (b) and (c) below is close to the reduction of [Banin and Tsaban](https://eprint.iacr.org/2013/707) from discrete logarithms in a semigroup to those in a group.

*Setting.* Fix the commitment key. An opening consists of a message and a blinding value. Openings form an abelian group $W$, and the message space $\bar{W}$ is $W$ modulo the blinding values. Anyone can compute an integer combination of given openings, with coefficients of polynomial length, and can read off its message and compare two messages. Commitments are written as strings of $\sigma$ bits, which anyone can add by a deterministic algorithm. We consider two forms of addition.

- *Unique strings.* Committing is a publicly computable homomorphism $\varphi:W\to Y$, each commitment has one string, and adding strings adds commitments. The commitment is total, so every preimage under $\varphi$ is a valid opening.
- *A semigroup of strings.* On the strings that have a valid opening, addition is associative and commutative. Openings add without limit: if $w$ opens $h$ and $w'$ opens $h'$, then $w+w'$ opens $h+h'$.

The first form is a case of the second. In parts (a) and (b), $W$ is given by polynomially many generators $e_1,\ldots,e_n$, messages are given by integer vectors over them, the vectors $x$ for which $\sum x_ie_i$ is a blinding value are given by generators too, and $h_i$ is a known string that $e_i$ opens. The algorithms below run in quantum polynomial time, and their quantum steps fail with probability at most $2^{-\lambda}$, for any chosen $\lambda$.

**Theorem K5 (no commitment has everything).**

(a) With unique strings, a quantum algorithm finds generators of $\ker\varphi$, and finds a preimage under $\varphi$ of any commitment. For any two messages $m_0\ne m_1$, it either opens one commitment to both, or tells every commitment to $m_0$ from every commitment to $m_1$. This holds also if openings are valid only for messages in a range that holds $m_0$ and $m_1$, as long as every blinding value is valid.

(b) With a semigroup of strings and $`2^{\sigma}<|\bar{W}|`$, a quantum algorithm opens one string to two different messages.

(c) Take a semigroup of strings, with no generators given and no condition on $|\bar{W}|$. Let an efficient algorithm commit to any message, returning a string and a valid opening with that message. Fix two messages $m_0\ne m_1$ and a number $n$. Then there are two quantum algorithms, each of which commits at most $n+1$ times. One opens a string to two different messages with some probability $\beta$. The other is given a commitment to $m_b$ made by that algorithm, for a uniform bit $b$, and outputs $b$ with some probability $\eta$. They satisfy

```math
\beta+\eta\ge1-\frac{\sigma}{n+1}-2^{-\lambda}.
```

So in (c) the advantages against binding and hiding, $\beta$ and $\eta-1/2$, sum to at least $1/2-\sigma/(n+1)-2^{-\lambda}$, which is nearly $1/2$ once $n$ is much larger than $\sigma$. All the probabilities hold for each key, and so also on average over keys.

*Proof.* All three parts use one procedure, which takes strings $h_1,\ldots,h_k$ that have valid openings and reads only the strings.

The multiples $h_i,2h_i,3h_i,\ldots$ take at most $2^{\sigma}$ values. So from the $2^{\sigma}$-th on they lie in a cycle, of some length $r_i\le2^{\sigma}$. The map $x\mapsto(2^{\sigma}+x)h_i$ is computed by doubling and adding, has period $r_i$, and takes distinct values within a period. Shor's algorithm finds $r_i$. Let $N_i$ be the least multiple of $r_i$ that is at least $2^{\sigma}$. On the cycle, $mh_i$ depends only on $m$ modulo $r_i$, so the cycle is a copy of $`\mathbb{Z}_{r_i}`$ with identity $N_ih_i$. The sums of one element from each cycle therefore form an abelian group $\mathcal{G}$, of order at most $2^{\sigma}$, and

```math
F(x)=\sum_i(x_i+N_i)h_i,\qquad0\le x_i<r_i,
```

is a homomorphism from $`\prod_i\mathbb{Z}_{r_i}`$ onto $\mathcal{G}$. The quantum algorithm for the abelian hidden subgroup problem returns generators of its kernel. Together with $r_i$ times the $i$-th unit vector, for each $i$, they generate the lattice $L\subseteq\mathbb{Z}^k$ of the $x$ whose residues lie in that kernel. Its index is $|\mathcal{G}|\le2^{\sigma}$. Read $F$ on all of $\mathbb{Z}^k$ through residues. If $w_i$ opens $h_i$, then $\sum(x_i+N_i)w_i$ opens $F(x)$ for all integers $x_i\ge0$, since $(x_i+N_i)h_i$ depends only on the residue of $x_i$.

(a) Here $N_ih_i$ is the string of 0, so $L$ is the set of $x$ with $\varphi(\sum x_ie_i)=0$. The $e_i$ generate $W$, so the elements $\sum x_ie_i$, for $x$ among the generators of $L$, generate $\ker\varphi$. To invert a commitment, add its string as $h_{n+1}$. The new lattice holds a vector $(x,-1)$, so the last coordinates of its generators have greatest common divisor 1, and Euclid's algorithm finds such a vector. Then $\sum x_ie_i$ is a preimage. Let $M\subseteq\bar{W}$ be the group of messages of elements of the kernel. Linear algebra over $\mathbb{Z}$ decides membership in $M$, and gives a kernel element with any message in $M$. If $m_1-m_0\in M$, adding such an element to an opening of $m_0$ gives an opening of the same commitment to $m_1$. Otherwise, take a preimage of a commitment to $m_b$. Its message $m$ has $m-m_b\in M$ and $`m-m_{1-b}\notin M`$, which shows $b$.

(b) The $x$ for which $\sum x_ie_i$ has message 0 form a subgroup of index $|\bar{W}|$, which is larger than the index of $L$. So it cannot contain $L$, and it misses some generator $v$. Write $v=v^+-v^-$ with nonnegative parts. Then $F(v^+)=F(v^-)$, and the messages of the two openings above differ by the message of $\sum v_ie_i$, which is not 0.

(c) Draw $n+1$ independent pairs $(h_i,w_i)$, each a commitment to $`m_{b_i}`$ for a uniform bit $b_i$, and run the procedure. Let $g_i\in\mathcal{G}$ be $F$ of the $i$-th unit vector, and say that $i$ *sticks out* if $g_i$ is not in the subgroup generated by the others. If $j$ indices stick out, then adding their elements one at a time gives a chain of $j$ proper inclusions of subgroups, so $2^j\le|\mathcal{G}|$ and $j\le\sigma$. The group $\mathcal{G}$ and the $g_i$ are defined symmetrically in the pairs, which are identically distributed. Hence $n+1$ sticks out with probability at most $\sigma/(n+1)$.

If it does not, $L$ holds a vector $(x,-1)$, which Euclid's algorithm finds as in (a), and we reduce each $x_i$ modulo $r_i$. Then $F(x,0)=F(0,1)$. With $u=\sum_{i\le n+1}N_iw_i$, this string has the openings $\sum_{i\le n}x_iw_i+u$ and $w_{n+1}+u$. The first algorithm makes all the pairs itself and outputs these two openings. The second makes the first $n$ pairs, takes the given commitment as $h_{n+1}$, and outputs 1 if $m_1$ is the message of $\sum_{i\le n}x_iw_i$, and 0 otherwise. The procedure reads only the strings, so the pairs, its failures and $x$ have one joint distribution in both, and a failure is charged once. If that message differs from the message of $w_{n+1}$, the first algorithm wins, and otherwise the second does. ∎

For Pedersen commitments $M$ is the whole message space, and binding fails. For ElGamal encryption with integer blinding values $M=0$, so messages stay bound and the preimage shows them. The theorem leaves room for strings that are randomized when added or that grow, and for additions that are not associative or not commutative. It also allows a commitment that binds only at small multiplicities, which is all that a digest of a set needs.

Lattice commitments escape the theorem because only short vectors are valid openings, so they are not total and their openings add only a few times. This has a second benefit. An Ajtai commitment is a linear function of its own digits, and these are fewer than the entries of its message. So a lattice node can take them as a short witness. A total commitment that is linear over such a ring allows nothing of the kind.

**Lemma K6 (no short linear preimage).** Let $R$ be a commutative ring that is a free module of polynomial rank $d$ over $\mathbb{Z}$ or $`\mathbb{Z}_q`$, with a known table of products. Let openings be the vectors of $R^k\times R^{k'}$, whose first part is the message, and let the commitment key be public before any commitment is made. Let $\varphi:R^k\times R^{k'}\to Y$ and $\Gamma:R^m\to Y$ be $R$-linear, with $`m<k`$. Suppose that whoever makes a commitment can efficiently compute a preimage of it under $\Gamma$. If every preimage under $\varphi$ is a valid opening, then $\varphi$ is not binding: anyone can open the commitment 0 to a nonzero message.

*Proof.* Commit to the unit vectors $e_1,\ldots,e_k$ of the message part, with blinding value 0, and compute $u_i$ with $\Gamma(u_i)=\varphi(e_i,0)$. The condition $\sum x_iu_i=0$ on $x\in R^k$ is a system of $dm$ linear equations in $`dk>dm`$ unknowns. Lift it to $\mathbb{Z}$, and take an integer solution whose entries have no common factor, so that it is nonzero modulo $q$ too. Then $\varphi(x,0)=\Gamma(0)=0$, and by totality both $(x,0)$ and 0 are valid openings of 0. ∎

### Lemma K7: key holders must be trusted

A committee could spare provers the hash. Each prover posts a statement $x$, a first message $a$, and encryptions of its mask $\mu$ and witness $w$. The committee then fixes one challenge $c$ for the batch, and opens each $z=\mu+cw$. One might hope to keep both soundness and privacy even if the whole committee is corrupt. But a committee that can rehearse a round either predicts the challenge or gets two answers under one mask.

*Setting.* Acceptance depends only on $(x,a,c,z)$, and honest proofs are accepted with probability $p$. A batch may hold arbitrary objects, all of which are opened. Differences of distinct challenges are units. There is a samplable statement, either false or with a witness that is hard to find, whose simulated transcript at any given challenge is accepted with probability at least $p-\zeta$.

**Lemma K7 (key holders).** Let $K$ consist of all parties whose randomness enters the encryption key, or enters $c$ other than through posted objects. Let them be classical, corrupt from the setup on, and able to run a round before the real one closes. Then they have a strategy whose probabilities of forging and of outputting an honest prover's witness sum to at least $p-\zeta$.

*Proof.* Take an honest object $v$, and rehearse the batch $`\{v\}`$ to get $`c^{*}`$ and $`\mu+c^{*}w`$. Simulate a transcript $`(a,z^{*})`$ of the hard statement at $`c^{*}`$. Encrypt $`z^{*}`$ as its mask and 0 as its witness, so that it opens to $`z^{*}`$, and post it with $v$. If the challenge is again $`c^{*}`$, then the simulated transcript is a forgery whenever it is accepted. Otherwise we have two points on the line of $v$, which give $w$. ∎

The second outcome breaks privacy when $w$ is hard to find from $x$. A design can escape the hypotheses with a sequential delay that leaves no time to rehearse, or with an outside beacon. It can also admit only objects that come with a proof under their own challenge.

### Lemma K8: a circuit as one integer sum

A verifier usually weights constraints by challenges, so that errors cannot cancel. If every error had the same sign, a plain sum would do. For Boolean circuits we can arrange this, and the sum stays linear in a secret mask. The price is that the mask needs a certificate.

*Setting.* A circuit has $N$ AND gates, and XOR is free. The witness $w$ lists the inputs and the outputs of the AND gates, and the public input $X$ enters only by XOR, so every wire is an affine function of $w$. Encode a gate with inputs $a,b$ and output $c$ as the four bits

```math
(c,\;c+a,\;c+b,\;c+a+b+1)\bmod 2.
```

Together the gates give a word $`E=Mw+t_X\in\mathbb{F}_2^{4N}`$, where $M$ depends only on the circuit. Write $\mathrm{wt}$ for Hamming weight and $\mathrm{viol}(w)$ for the number of violated gates. Take a mask $\rho$ that is uniform in the kernel of the output map's linear part, so that adding it to $w$ changes no output. The words $M\rho$ form a fixed binary code. The prover keeps $R=M\rho$ secret and publishes $d=w+\rho$, from which anyone can compute $D=Md+t_X$.

**Lemma K8 (parity normal form).** We have $`\mathrm{wt}(E)=N+2\,\mathrm{viol}(w)`$. The string $d$ is uniform among those with the same outputs as $w$, and with bits read as integers,

```math
\langle 1-2D,R\rangle+\mathrm{wt}(D)-N=2\,\mathrm{viol}(w).
```

So the circuit can be satisfied with given outputs exactly when the left side vanishes for some $d$ with those outputs and some $R$ in the code. For $k$ proofs with their words $R$ in the code, the left sides sum to zero modulo $q>2kN$ exactly when each of them is zero.

*Proof.* The four triples with $c=ab$ are encoded as the four words of weight 1. Flipping $c$ complements the word, which gives weight 3. Next, $E=D\oplus R$, and $D_j\oplus R_j=D_j+(1-2D_j)R_j$ over $\mathbb{Z}$. Summing over $j$ gives the identity. It holds for any $d$ and $\rho$, with $w=d+\rho$, so each left side lies between 0 and $2N$. ∎

The verifier checks that $d$ has the claimed outputs. The certificate must show exactly that $R$ consists of bits and lies in the code. It does not depend on the witness, and each $R$ can be used once.

The large modulus has a reason. Reusing the letters $d$ and $k$, suppose that $m$ polynomials of degree $d$ over $`\mathbb{F}_{p^k}`$ vanish together at 0 and nowhere else on $`\{0,1\}^N`$. Split them into $km$ components $f$ over $`\mathbb{F}_p`$. Then $\prod(1-f^{p-1})$ is the indicator of 0, which has degree $N$, and hence $kmd(p-1)\ge N$. So in small characteristic, fixed equations of low degree can say that $N$ bits are all zero only if their values take on the order of $N$ bits in all.

### Smaller facts

Here are six more observations, each with a sketch of its argument. Three are about holders and challenges, and three about the size of folds.

**How many touches shared challenges take.** Let $n$ holders answer $r$ shared challenges, so that each sends $r+1$ messages. A holder can send two consecutive messages in one touch only if the challenge between them is drawn during that touch. Touches do not overlap, so each challenge saves a touch for only one holder, and $n(r+1)-r$ are needed. Preprocessed or empty first messages lower the count. Moving first has its own risk. With challenges and answers in a prime field, as for Schnorr, a first mover that shows a single additive nonce falls in concurrent sessions to the ROS attack of [Benhamouda et al.](https://eprint.iacr.org/2020/945)

**What a reused mask reveals.** A seed-only device is as secure as one with state, unless two requests read the same derived value in a way that the stateful device would not allow. Rejections count as reads. For linear replies we can say exactly what leaks. Let the replies be $L_is+M_iw$, with the mask $s$ uniform over a field. Together they are uniform on a coset of the image of the stacked $L_i$. So they reveal $\sum a_iM_iw$ whenever $\sum a_iL_i=0$, and nothing else.

**Bits kept for an own challenge.** Suppose that $\sigma$ kept bits of a proof's digest determine its challenge. A forger can guess those bits, simulate a proof at the resulting challenge, and hope that this proof gives the same bits. Each try wins with probability about $2^{-\sigma}$. Now let provers grind until $g$ further bits of the digest are zero, and let the final proof check those bits, so that they need not be kept. A try then wins with probability about $2^{-\sigma-g}$, so against this forger such grinding saves $g$ kept bits. Grinding on the challenge, as in Theorem 41, does not: the forger reuses one guess that passes, and needs only about $2^g+2^{\sigma}$ tries.

**Folding the lighter child.** In a fold $z_1+cz_2$ over $\mathbb{Z}[X]/(X^d+1)$, only the second child is multiplied by the challenge, so that child should be the lighter one. If the children have the norm bounds $b_1$ and $b_2$, give the result the bound $b$ with $b^2=b_1^2+tb_2^2$. If $c$ has $t/2$ nonzero coefficients, which are random signs, then a try meets this bound with probability at least $1/4$. Now give each leaf the *order* 0, and each node the larger of its children's orders, plus one if they tie. This is the Strahler order, which is 1 for a chain of any length. Putting the child of higher order first gives $b^2\le nt^{\mathrm{ord}}b_0^2$ for $n$ leaves with bound $b_0$, cut leaves included. This bounds honest growth only. Extraction still needs norm checks, and pays for the largest bounds allowed.

**The size of a closed fold.** How small can a proof be, if it must absorb others like itself by folding? Let a step fold $k$ columns, whose entries are independent and fill their allowed ranges, with challenges that act injectively and are independent of the columns. Let the largest column have min-entropy $X$, and let each have a shorter linear commitment, of min-entropy at least $L$ at every level. Given the other columns and the challenges, $z$ determines the largest. So $z$ and the other $k-1$ commitments take at least $X+(k-1)L$ bits, up to a constant, in place of at most $kX$. This saves space only if $X>L$, so a closed merge of two or more proofs has at least $2L$ bits.

The bound rises if every step has to write out all $k$ commitments for the next. By the inequality of arithmetic and geometric means, $S$ bits then fold to at least $2\sqrt{SL}$, which is a saving only above $4L$. So a proof and its own commitment take at least $4L$ bits together, and the proof alone $3L$. For a general commitment, binding at security level $\lambda$ gives us only $L\ge\lambda-1$.

**Other measures of size.** A lattice fold saves space because a sum of short vectors is only a little longer than its terms, and forgets them. Could another notion of "short" do the same? Let one efficient homomorphism of explicit modules collect all the linear checks on the columns $s$. Let the columns be samplable and their commitments $u$ unrounded. The challenges $c$ act injectively, and the image of $c_js_j$ is a function of $(u_j,c_j)$. Suppose that an efficiently computable $T(c,s)$ generates a subgroup that holds every $c_js_j$ and consists of accepted answers. Where the homomorphism is not injective on this subgroup, linear algebra finds two accepted answers with one image. So if binding fails with probability $\mathrm{Adv}$, then except with that probability it is injective there, and $T$, $u$ and $c$ determine $s$. Which case holds depends only on $T$ and $c$. So the entropy that the fold forgets is

```math
H(s\mid z,u,c)\le H(T\mid z,u,c)+\mathrm{Adv}\cdot\log_2|\mathrm{supp}\,s|.
```

For an ultrametric size, such as the degree of a polynomial, the short vectors already form a subgroup. Then $T$ is constant, and a binding fold saves nothing. Matrix rank fails too. If a commitment compresses the matrices of rank at most $t$, then a linear system with more unknowns than equations gives a kernel element of rank at most $2t$, so a fold of two does not bind.

For Hamming weight we have a result about one step over $`\mathbb{F}_2`$. Take $k\ge 2$ columns with at least $m+6$ positions, and linear commitments of $m\ge 180$ bits. At each position let the summands $c_js_j$ be independent, and 1 with probability at most $1/2$, and let $z$ have mean weight at most an integer $B$. Then $z$ and $k-1$ commitments are at least as long as the entropy of the columns given the challenges, unless linear algebra on any $m+6$ positions finds two words of weight at most $B$ with one commitment.

To see this, note that the kernel on $m+6$ positions has dimension at least 6, and the words of any subspace have mean weight at most $(m+6)/2$. A nonzero one of weight at most $2B$ splits into two such words, and a subspace of 64 words includes one unless $63(2B+1)\le32(m+6)$. In that case let $T$ be the union of the summands' supports. At a position in $T$, $z$ is 1 with probability at least $1/2$, so $T$ has mean size at most $2B$. A bound at each position gives $T$ an entropy of at most $0.904$ times its mean size, given $z$ and $c$. Given $T$ as well, $k-1$ summands take at most $(k-1)|T|$ bits and fix the last. So $z$ forgets at most $(k-0.096)2B$ bits, and this is at most $(k-1)m$ once $1.904\cdot2B\le m$, which holds for $m\ge180$. Whether a chain of such folds can save space is an open question.

## Appendix C: baselines and related work

The times on this page come from prototypes on one core, and differ by tens of percent between runs, so ratios between prototypes are rough. [The code folder](../../code/recursion/release-then-absorb) lists the programs that belong to this page alone.

### The hash baseline

This is [the prototype](../../code/shared/cell-prototype) of [the cell design](../systems/cell-design.md), in [its standard mode](../systems/cell-standard-blake3-mode.md), which keeps to BLAKE3's public interface. A spend has 826 hash calls. [Its wallet proof](../../code/shared/cell-prototype/times.out) takes 59 kB and 0.07 s on a Xeon 8375C, absorbing it in a batch of 512 takes 9 ms, and the final proof takes 60 kB. [A tower of hidden Keccak layers](keccak-layer-tower.md) shrinks the 52 kB final proof of a similar design to about 15 kB, at several times the cost in time.

### Lattice recursion

This is [the prototype](../../code/systems/lattice-node-design) of [the lattice-node design](../systems/lattice-node-design.md), which runs a ledger's rules on an edited form of the padded node. A wallet's proof checks spend authority and balance, and travels in a form of 286 kB. [Checking one and merging it](../../code/systems/lattice-node-design/times/tables.out) takes 81 ms, and the final proof is hash-based, at 83 to 85 kB. The circuit computes its challenges with Poseidon.

### Hash recursion

This is the two-to-one merge of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). It proves BLAKE3 calls, supports a table of circuits and ends in a final proof. It hides nothing and carries no sets. In the shape that Section H of that page tabulates, a merge takes 85 kB and, on the Xeon 8375C that we use for both forms here, 0.46 s.

We compare against a form with a higher code rate, which trades bytes for time. [It takes](../../code/recursion/release-then-absorb/hash_recursion_times.out) 115 kB, plus 1 kB for its accumulator, and 0.29 to 0.31 s when both children are merges, and is verified in 10 to 11 ms. In the notation of that section it has $\nu=12$, $n_r=52$, $n_f=512$ and levels $(6,11,70,19)$ and $(5,11,32,17)$. [We compute](../../code/short-proofs/blake3-leaf-proof) that it verifies two proofs of its own shape in 4,055 hash calls. By Theorem 1 there, one merge has a round error of $2^{-128.5}$, which gives no bound for the recursion.

### The cross-prover batcher

[The batcher](cross-prover-batching.md) rests on [a batch prover for Keccak](../short-proofs/batch-keccak-prover.md) that does not commit to the layers inside each call. The figures we quote come from that page and concern what it calls the *row proof*: a 43 kB proof of a Merkle path of 52 calls. The row proof has no spend authority, and its batches cannot be merged. On a Xeon 8488C, batching [needs](../../code/recursion/cross-prover-batching/timings.out) 0.8 ms per proof with TurboSHAKE's 12-round permutation and 1.3 ms with SHAKE256, the screening of inputs included. With 1,024 proofs in the batch, the batch proof amounts to 0.6 to 0.73 kB per proof. With 4,096, and a fourth level of openings, the figure drops to 0.17 kB.

[A second proof](../short-proofs/short-batch-proof.md) shrinks the whole batch proof for 1,024 inputs to 62 kB with 12 rounds, which is 0.06 kB per input, or 88 kB with SHAKE256. Variants outside its theorem take 55.5 and 42 kB (Section G there).

The table gives the bits that the two reductions guarantee, for 1,024 inputs.

| | Batch proof alone | With the second proof |
| --- | --- | --- |
| Proof system alone, under the multicollision assumption | 107 | 107 |
| Proof system alone, from collision resistance | 53 to 57 | 52 |
| Counting 256-bit hashes in the statement | 50 to 52 | 45 to 47 |

These bounds hold for the protocols as specified. Section H of [the batcher's page](cross-prover-batching.md) lists where the prototype departs from them. That its constraints equal the specified checks is tested there, and not proved.

### Related work

Much of this page builds on known techniques. Some sources stand beside the results, and here are the closest of the others.

**Shortness tests.** On scalar entries, Lemma 1 has the same slack as Theorem 2 of [Geng and Plançon](https://eprint.iacr.org/2026/2146), whose test gets its small error by repeating independent tensor-train projections. Section H of [the four-challenge merge](four-coin-merge-node.md) compares the costs. The one-level case of Lemma 2 goes back to the amortized proofs of [Cramer, Damgård and Keller](https://eprint.iacr.org/2015/446) and of [Damgård, Pastro, Smart and Zakarias](https://eprint.iacr.org/2011/535), who also use Toeplitz rows like those of Theorem 30. [Baum and Lyubashevsky](https://eprint.iacr.org/2017/759) amortize such tests over polynomial rings. [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) give structure to random projections, and [Osadnik](https://eprint.iacr.org/2026/1809) stacks them in layers. For the dense projections of Lemma 31, see also [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) and [Jeudy and Sanders](https://eprint.iacr.org/2026/1920). Over $\mathbb{Z}$, the test of Lemma 15 is treated by [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153), [Bünz and Fisch](https://eprint.iacr.org/2022/458), and [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038). The last two have bounds close to the part of Lemma 26 that concerns denominators.

**Lattice folding.** Theorem 3 and Lemma 19 decompose and fold as in LatticeFold and [LatticeFold+](https://eprint.iacr.org/2025/247), by [Boneh and Chen](https://eprint.iacr.org/2024/257), and in Neo, by [Nguyen and Setty](https://eprint.iacr.org/2025/294). Close to Theorem 16 are Lova, by [Fenzi, Knabenhans, Nguyen and Pham](https://eprint.iacr.org/2024/1964), which folds with a single challenge, and the constant-round fold of [Balbás, Nitulescu and Plançon](https://eprint.iacr.org/2026/1317). [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127) build and benchmark a lattice recursion.

Lemma 18 compares answers to one challenge, as [Wang and Fu](https://eprint.iacr.org/2026/1962) do, and singles out an opening much as the out-of-domain samples of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) do. Reading claims modulo a later prime, as in Theorem 17, is done at one level by [Campanelli and Hall-Andersen](https://eprint.iacr.org/2024/1548) for committed integers, and by [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316) for fractions. [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) read a fraction modulo 2.

**Hiding.** Lemma 4 resembles the shifted challenges of [Canetti, Lombardi and Wichs](https://eprint.iacr.org/2018/1248), and [Lindell](https://eprint.iacr.org/2014/710) gives a form of Fiat–Shamir that does not program the oracle. Theorem 5 uses masks and encodings like those of [Xie et al.](https://eprint.iacr.org/2019/317), [Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2020/1183), and [Hwang, Seo and Song](https://eprint.iacr.org/2024/306). [Dall'Ava](https://eprint.iacr.org/2026/1857) builds a blinding lattice fold, and [Bowe et al.](https://eprint.iacr.org/2018/962) hide a proof's children in Zexe.

**Extraction and depth.** [Hoffmann, Klooß and Rupp](https://eprint.iacr.org/2019/944) ask a question like that of Theorem 6 about the runs that an extractor needs. Decoding along lines through one known point, as in Lemma 7, is due to [Sudan, Trevisan and Vadhan](https://doi.org/10.1006/jcss.2000.1730), and [Dodis, Vadhan and Wichs](https://eprint.iacr.org/2009/041) also extract by decoding. The last step of Theorem 8, which repeats and truncates a try, is folklore, and [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) give general tools for extractors that run in expected time. The depth of recursion is studied by [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) for straight-line extractors, and more generally by [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413). Theorem 9 is related to the accumulation schemes of [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499).

Theorems 41 and 44 rewind hash-based proofs much as [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) do, and [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) study what such rewinding must cost. Multicollision resistance is developed as an assumption by [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488). Theorem 43 extracts from tagged values in the manner of [Unruh](https://eprint.iacr.org/2014/587), [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280), and [Rotem and Tessaro](https://eprint.iacr.org/2024/1724). Theorem 23 resembles the non-malleability of Fiat–Shamir proved by [Faust, Kohlweiss, Marson and Venturi](https://eprint.iacr.org/2012/704).

**Hidden queries and local soundness.** Lemma 11 programs every oracle point at once, a technique of [Boneh et al.](https://eprint.iacr.org/2010/428) that [Katsumata, Yamada and Yamakawa](https://eprint.iacr.org/2018/451) apply with LWE. Lemma 12 follows Newman's sampling argument. Theorem 13 is related to the private-verifier compilers of [Kalai, Raz and Rothblum](https://eprint.iacr.org/2013/862) and [Brakerski, Holmgren and Kalai](https://eprint.iacr.org/2016/459). Extraction from folds without rewinding is pursued from hashes by [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166), and, for merges of batch arguments, from LWE by [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236). [Boneh et al.](https://eprint.iacr.org/2019/188) prove a bound of the same shape as Proposition 14 for fully linear proofs.

The tools of Theorem 27 come from [Kalai, Raz and Rothblum](https://eprint.iacr.org/2013/862), [Kalai and Paneth](https://eprint.iacr.org/2015/957), and [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788). [Nassar, Waters and Wu](https://eprint.iacr.org/2023/1967) count in a tree under additive encryption, as Theorem 28 does.

**Challenges.** The counting in Lemma 20 is a standard bound on advice. Theorem 21 resembles results of [Barak, Goldreich, Goldwasser and Lindell](https://eprint.iacr.org/2001/063) on resets, of [Baldimtsi and Lysyanskaya](https://eprint.iacr.org/2012/197) on blind signatures, and of [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) on distributing a prover. Theorem 22 combines known parts, among them opening only after a check, as [Jawurek, Kerschbaum and Orlandi](https://eprint.iacr.org/2013/073) do, and unambiguous proofs, as used by [Choudhuri et al.](https://eprint.iacr.org/2019/549) With every defect equal to 1, Theorem 24 is about homomorphic hashing, for which see [Lewi, Kim, Maykov and Weis](https://eprint.iacr.org/2019/227). [Hanaoka et al.](https://eprint.iacr.org/2020/1484) use an algorithm for $k$ lists against an aggregate signature, in the spirit of Proposition 25. Theorem 33 packs bits in ways known from [Cascudo and Giunta](https://eprint.iacr.org/2021/694) and [Diamond and Posen](https://eprint.iacr.org/2023/1784). It checks products through a constant term, as [Bootle et al.](https://eprint.iacr.org/2016/263) do for arithmetic circuits.

**Weights and the base.** [Bhadauria, Block, Ghosh and Thaler](https://eprint.iacr.org/2025/1698) prove lower bounds of the kind in Theorem 34. Theorem 35 defers claims about a table as Sonic does, and as [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021) do in Halo. [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) give a general framework for accumulating such claims. The walk in Theorem 38(a) goes back to [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095).

**Results K1 to K8.** Theorem K1 and Lemma K6 are folklore. Ways around the first include the universal thresholdizer of [Boneh et al.](https://eprint.iacr.org/2017/956), the reusable two-round computation of [Benhamouda and Lin](https://eprint.iacr.org/2020/221), and the protocol of [Stewart et al.](https://eprint.iacr.org/2018/213) that commits, waits and reveals. The sources of Theorems K2, K3 and K5 stand beside them. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study resets of non-interactive proofs, [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study faults under derived randomness, and [Fallahpour, Fehr and Huang](https://eprint.iacr.org/2025/985) give a tighter quantum bound than Theorem K3 for one round. Theorem K4 idealizes folding as in Nova, by [Kothapalli, Setty and Tzialla](https://eprint.iacr.org/2021/370), and ProtoGalaxy, by [Eagen and Gabizon](https://eprint.iacr.org/2023/1106). Lemma K7 is close to results on untrusted setups by [Groth and Ostrovsky](https://eprint.iacr.org/2006/407) and by [Bellare, Fuchsbauer and Scafuro](https://eprint.iacr.org/2016/372). Lemma K8 resembles the gate encodings of [Groth, Ostrovsky and Sahai](https://eprint.iacr.org/2005/290), the dot-product proofs of [Bitansky et al.](https://eprint.iacr.org/2024/1138), and the proofs with preprocessing of [Kim and Wu](https://eprint.iacr.org/2018/272).

## Appendix D: what is checked in Lean

[Lean](../../lean-index.md) checks algebra and counting, from its standard axioms alone. Facts about oracles, forks, running times and hardness enter as hypotheses, and no quantum step or prototype is covered. So no cryptographic theorem on this page is checked end to end, and a Lean statement may differ in form from the one here.

The first table covers [this page's Lean folder](../../lean/recursion/release-then-absorb), whose README names the theorems.

| Result | Checked | Not checked |
| --- | --- | --- |
| Theorem 6 | The bound for a random prover and adaptive extractors; that in the same game $2^{L-1}$ runs suffice, given two distinct nonzero challenges, and that guessing meets the bound | The PRF step; the reduction to binding |
| Theorem 8 | The weighted induction, the choice of weights and the assembly of the bound, on finite spaces; the last step also for tries of unbounded time, as limits of their cuts; that, for one path of depth 64 and the parameters given after the theorem, the bound stays below 0.9 at $Q=T=2^{84}$; that the hypotheses hold there for an attacker that fails the extraction with probability $2^{-18}$ | Void runs; decoding and lifting, which are hypotheses; hardness, which is assumed of the repeated tries at their stated times |
| Theorem 9 | The steps for one fork point, the tail bound, counting in a forest and the size of Sudan's list | Their assembly; the list's use in the extractor |
| Theorem 24 | The projection, the uniformity of answers, and the error term for an attacker that sees the whole table of $G$ | Gaussian smoothing; that the sum is short and nonzero |
| Theorem K5(c) | The classical part: at most $\sigma$ strings stick out, and the bound on the two probabilities, given the outcome of the quantum steps; that Pedersen commitments meet the hypotheses | The quantum steps; parts (a) and (b) |
| Lemma K8 | The whole statement | The certificate |
| The size of a closed fold | The arithmetic | The step about entropy |
| Other measures of size | The entropy bound for finite distributions; the cases of ultrametric size (for a map injective on the short vectors), matrix rank and Hamming weight | Efficiency; the reduction to binding |

The second table lists steps that are checked in the folders of other pages. These results also stand in some form on those pages, which the folders' READMEs link, and the limits stated for them there apply here too.

| Result and folder | Checked | Not checked |
| --- | --- | --- |
| [Lemma 1](../../lean/recursion/four-coin-merge-node) | The whole statement, for any modulus and signs independent of the bits (`big_entry_pass_rand`); its slacks, errors and second moment (`slacks`, `num2`, `num3`, `moment`) | Fiat–Shamir |
| [Lemma 2, Theorem 3](../../lean/recursion/polynomial-oracle-folding) | The test (`coin_count_single`, `coin_count_strided`); lifting the norm claim (`norm_lifts`); binding of loose openings modulo $p$, given the operator norm (`loose_opening_binds`); the step that commits again (`identity_step`) | The forks; the bound on digits |
| [Lemma 4, Theorem 5](../../lean/recursion/module-sis-closed-merge) | Lemma 4(a), with its hypothesis asked for each value of $\omega$ (`shift_blinder_le`); part of the uniformity of multilinear values (`mle_zero_gauss`); the row sumcheck's mask, weighted by the 12th power of the batching challenge: if the other claims are affine with lower powers, then outside a share $407/p$ of challenges its sum, the coefficients sent and the lane values determine the free cells (`three_lanes_pasta`), and given completeness every accepting transcript is reached (`onto_up`) | Lemma 4(b); the other masks; smoothing; rejection sampling; the theorem |
| [Lemma 7](../../lean/recursion/four-coin-merge-node) | Both of its bounds, on finite spaces over a field (`get_fail_bound'`, `get_trials_bound`) | Challenges of infinite support, such as exact Gaussians; the values of $\mu$; split rings; efficiency |
| [Proposition 14](../../lean/recursion/hidden-queries-lattice-folds) | The bound, over any field (`locality_law_increments`); tightness over large finite fields (`tight_increments`); the inequality for small fields (`small_field`) | The link from the game to a lattice fold |
| [Theorems 16, 17](../../lean/recursion/two-call-lattice-merge) | The algebra of opening, binding and switching sides (`fold_column_diff`, `cross_kernel`, `recompose_switch`); the check of a late opening (`merge_soundness`); coprimality from small denominators (`coprime_of_norm_le`); `local_exactness` | Lemma 15, whose class and point masses are hypotheses; clearing denominators and the norm bound |
| [Lemma 18](../../lean/recursion/four-coin-merge-node) | The interactive lemma from one fixed state, with $\mu$, $\delta$ and $\varepsilon$ as hypotheses (`slope_bound`); the expected runs (`runs_ext`, `runs_red`); the tie to the norm, in the ring of the four-challenge merge (`Short.sub`, `solves_iff`) | Fiat–Shamir; depth |
| [Lemma 19](../../lean/recursion/four-coin-merge-node) | The whole statement (`chained_digits`, `names`) | Its use inside a merge |
