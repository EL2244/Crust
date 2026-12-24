# A nearly depth-free quantum bound for logged proof-carrying data

[Tachyon](../../01-tachyon.md), the proposed next protocol of Zcash, merges the proofs of many payments into one, and a merged proof can be merged again. This is *proof-carrying data*. Suppose that we build it from hashes, and that a quantum attacker hands us a proof merged 64 levels deep. Can we still extract the witness of a payment at the bottom?

We show how to extract one payment, named by any efficient rule, when the verifier keeps a *log* of all the proofs and derives every Fiat–Shamir challenge itself. Each merge writes in the log a random inner product of the data that it discards. A quantum extractor can read that data back with a Fourier transform, so it goes straight to the merge that it needs. Against $q$ queries to a quantum random oracle, the main error is of order $q^2$ times the error of one round of one proof, just as it is without merging. The extractor's slowdown hardly depends on the depth either. The terms for the security of the hash are paid once per level.

This is a feasibility result. It needs two round-by-round hypotheses on the proofs, and the one instance that merges proofs and for which we prove them, with bodies of 2.4 GB, is far too large to use. The reductions are slow, so the bound needs long digests. Extracting one payment also falls short of knowledge soundness for proof-carrying data, which would recover the whole tree jointly, with the predicates that link its levels, for an output of the attacker's choice.

## 1. Introduction

### Merging with a log

The usual way to merge hash-based proofs is to run their Fiat–Shamir verifier inside a circuit. The circuit then computes the very hash that the analysis treats as a random oracle, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random oracle model has no succinct arguments for general computations that call the oracle. [Chapter 7](../../07-recursion.md) explains the difficulty.

A log avoids it. Split each proof in two. The small part, mostly digests of the prover's messages, determines the challenges and stays in the log. The large part, the *body*, holds the messages themselves and the Merkle openings. Once the challenges are known, a body can be checked without the oracle. So a merge proves only that it holds bodies that pass this check, and then discards them. The verifier derives all the challenges from the log, in time linear in its length, and checks the one body that is left at the top.

The proofs form a tree. We call a wallet's proof a *leaf* and a merge proof a *node*. To extract a leaf's witness by rewinding, we would need many bodies of the leaf. Each lies in the witness of its parent, which takes many bodies of the parent to extract, and so on up the tree. That cost is exponential in the depth.

### Reading a word from one symbol

Suppose that a prover holds a $k$-bit string $\Omega$, and answers any challenge $a$ with the single bit $y=\langle a,\Omega\rangle$. A classical extractor needs $k$ answers to learn $\Omega$. A quantum extractor needs one, by the algorithm of [Bernstein and Vazirani](https://doi.org/10.1137/s0097539796300921). It puts $a$ in uniform superposition, runs the prover, multiplies the state by $(-1)^y$, and runs the prover backward. If $\Omega=10$, the challenges $00,01,10,11$ now carry the signs $+,+,-,-$, and a Fourier transform turns that pattern into the state $|10\rangle$.

We make every node such a prover. It lays out its children's bodies as a *word* $\Omega\in K^k$ over a binary field $K$. One of its challenges is a uniform $a\in K^k$, and it logs the *symbol* $y=\langle a,\Omega\rangle$. The extractor simulates the random oracle, so it can keep $a$ in superposition there. Since the symbol is in the log, the extractor can try this *read* on any node directly, however deep the node lies.

### Why the losses add

Why should a node deep in the tree have logged a true symbol? We argue from the top down. The top's body passes its check, so unless one of its challenges was bad, its symbol is the true inner product with a *valid* word, one whose bodies pass their checks. Then a read of the top would return a valid word, and with it a passing body for the next node on the way to our leaf. So that node's symbol is true too, and so on down to the leaf's parent.

The extractor reads only the parent, and the other reads occur only in the analysis. Each read of the parent supplies a body of the leaf, which opens a few positions of the leaf's committed string. The extractor reads again and again, copying the openings into a table until new ones are rare (Lemma 6), and then decodes the witness from the table.

For the top-down argument to work at any depth, each step must lose almost nothing. A plain Fourier transform is not good enough. Over a large field, if the symbol is false for a small fraction $g$ of the challenges, it returns the word with probability about $(1-g)^2\approx 1-2g$, and the loss would double at every level. Our key step (Lemma 7) amplifies the read until it succeeds nearly as often as the symbol is true:

```math
M\preceq E+F+\eta.
```

This is an inequality between operators, so it holds on every state whose accepted path runs through the node. $M$ says that the symbol is true for a given valid word, $E$ says that the read returns some valid word, and $\eta$ can be made tiny if the field is large. The *filter* $F$ picks out lucky states, which were accepted but would hardly ever be accepted again if the challenge were redrawn. An attacker with few queries cannot put much weight on lucky states, even summed over all levels (Lemma 3), and filters also pay for the bad challenges (Lemma 4).

To follow the argument through, the analysis fills such a table for every proof on the path, in a way that makes the state hardly any luckier. We then get one inequality per level, in which the success of the parent's read and the success of the node's own read have opposite signs. Summed along the path, the reads cancel.

### The result

The proofs are interactive oracle proofs (IOPs), compiled with Merkle trees and Fiat–Shamir. A node groups its children in *slots*, with a word and a symbol for each. This allows the proofs under one slot to be *cut* later: dropped from the log, leaving a digest, without proving anything again. Let $\hat{\varepsilon}$ be the number of slots times the round-by-round error, after any *grinding* (a proof of work that makes each try at a challenge cost more).

**Theorem 1 (informal).** Let a quantum experiment take time $T$ and make $q$ oracle queries, the verifier's included. It outputs a log, the body at the top, and a path of at most $d$ nodes above a leaf. Let the IOPs have $r$ rounds, one committed string of length $\ell\ge r^2$, constant arity and a binary field $K$, and let them meet hypotheses (L) and (N) of Section 2. Put $\Lambda=2q+\sqrt{r(d+1)}$. For $`0<\delta\le 1`$, an extractor of the leaf's witness takes time $\tilde{O}(\Lambda Tr\ell\delta^{-5/2})$ with quantum-addressable memory, or about the square of that as a circuit. The probability that the verifier accepts and the extractor finds no witness is at most

```math
1.03\Lambda^2\hat{\varepsilon}+\delta+\frac{2d}{|K|-2}+(d+1)\,\mathrm{Hash}.
```

Here Hash is a sum of $\tilde{O}(r/\delta)$ advantages against the collision resistance of the hash and against its quantum strengthening, collapsing. They belong to explicit programs, up to $\tilde{O}(d)$ times slower than the extractor.

The first term is about $4q^2\hat{\varepsilon}$, and $\delta$ is a slack that we can reduce by spending time. Section 8 has the precise statement. It also shows that, on a chain of nodes that have extractors of their own, we can extract some whole accepted chain over the leaf, at a further cost polynomial in $d$ (Theorem 2).

### The price

The challenge $a$ is as long as the word, and a node's commitment must decode to one word rather than to a list. The extractor must be able to run every party backward, and it destroys the rest of the experiment's output. Our one proved instance that merges proofs, a variant of Ligero, saves the verifier no time, and [its bodies take 2.4 GB](../../code/quantum-proofs/logged-pcd-quantum-bound/ligero_sizes.py). Whether an IOP of FRI type meets (N) is open.

Section 10 [evaluates the bound](../../code/quantum-proofs/logged-pcd-quantum-bound/bound_digits.py) for that instance. For $q=2^{60}$ and $\hat{\varepsilon}=2^{-127}$, the main term is 0.032. With $\delta=1/8$, the extractor takes time $2^{117.5}T$ at depth 1, and $2^{117.9}T$ at depth 1,024. The reductions are slower still, and the hash has to withstand them. At depth 64 and $T=q$, with a random function as a yardstick for the hash, our bound is vacuous for digests shorter than 570 bits. With a sponge on a random permutation as the yardstick, digests and capacity of 576 bits, and names of 272 bits from a random function, it is 0.20. The bound for a whole chain (Theorem 2) is vacuous for digests shorter than 628 bits.

Against classical attackers, [a different node](../recursion/merging-cutting-proofs.md) also gives extraction at any depth.

## 2. Model

$G$ is a quantum random oracle that no relation calls. Three fixed functions do all the other hashing: $`h_{\mathrm{tr}}`$ for Merkle trees, $`h_{\mathrm{dg}}`$ for digests of messages, and $`h_{\mathrm{nm}}`$ for the names of slots. Tuples are encoded injectively, with a tag for each use. Appendix B lists the notation.

### Proofs

We arrange a proof so that everything that depends on the oracle is gathered in a *record*, which the verifier computes from the log. A parent can then check a body against that record with no oracle.

**Definition 1 (proofs).** A *type* is an IOP compiled with Merkle trees and Fiat–Shamir. There are finitely many types, and each is a *leaf* or a *node*. A type fixes $r$ rounds, grinding lengths $b_i$, a string of $\ell$ *columns* over an alphabet $\Sigma$, and $s$ *slots*. It also fixes *native maps* $`\mathrm{Nat}_0,\ldots,\mathrm{Nat}_s`$, the IOP's decision Dn, and all the data in (L) and (N) below. It names the hash keys, which are common to all types. Subscripts omit the type.

A proof $v$ has a *header* $\mathrm{hd}$, which holds its type and a *name* $`\mathrm{nm}_c`$ for each slot $c$. In round $i$ it sends a digest $`\mathrm{dg}_i`$ and a clear part $`\mathrm{cl}_i`$, which includes a nonce. Its *points* are the transcripts so far:

```math
z_1=(\mathrm{hd},\mathrm{dg}_1,\mathrm{cl}_1),\qquad z_i=(z_{i-1},\mathrm{dg}_i,\mathrm{cl}_i).
```

So $z_i$ determines the type, $i$ and $`z_1,\ldots,z_{i-1}`$. The bit string $G(z_i)$ must start with $b_i$ zeros, and the rest of it is the *challenge* $\rho_i$.

- The *record* is $`(z_r,\mathrm{nv}_0,\ldots,\mathrm{nv}_s)`$. The $`\mathrm{nv}_c`$ are *native values*, which the verifier computes outside any circuit. Among other things, $`\mathrm{nv}_0`$ gives the set $\mathrm{pos}\subseteq[\ell]$ of columns to open.
- A *body* consists of messages $m_1,\ldots,m_r$ and the columns at pos, each with its position and its Merkle opening. The message $m_1$ holds the Merkle root and the *ports* $\mathrm{pt}$, the part of the instance that stays out of the log.
- $\mathrm{Check}(\text{record},\text{body})$ tests that $`\mathrm{dg}_i=h_{\mathrm{dg}}(m_i)`$, that the openings are right under $`h_{\mathrm{tr}}`$ in a tree of fixed shape, and that Dn accepts the record, messages and columns. It does not call $G$.

What a slot vouches for is its *content* $R$. In a node, this is a list of its children's records $R_1,R_2,\ldots$, of bounded length. A leaf has one slot, whose content is a statement $x$. For challenges $\rho=(\rho_1,\ldots,\rho_r)$, a record *fits* $(c,R,\rho)$ if $`\mathrm{nv}_0=\mathrm{Nat}_0(z_r,\rho)`$ and $`\mathrm{nv}_c=\mathrm{Nat}_c(z_r,R,\rho)`$.

### The two hypotheses

The hypotheses concern the IOP, one slot at a time. They say that a prover who passes has done what it claims, unless it drew a bad challenge in some round. A *prefix* is what is fixed when challenge $i$ is drawn, including the IOP string $f\in\Sigma^{\ell}$:

```math
\mathrm{pre}_i=(c,R,f,z_i,m_1,\ldots,m_i,\rho_1,\ldots,\rho_{i-1}).
```

Each type has *bad sets* $`B_i(\mathrm{pre}_i)`$ of challenges, of density at most $\varepsilon_i$, which need not be computable. A pair $`(\mathrm{pre}_r,\rho_r)`$ is *good* if no $\rho_i$ is in $`B_i(\mathrm{pre}_i)`$, and Dn accepts these messages and the columns of $f$ at pos, for some record with point $z_r$ that fits $(c,R,\rho)$. The native values of the other slots are left free, which is what allows those slots to be cut.

**(L) Leaf.** For every good pair, an efficient algorithm Ext gives a witness of the leaf's relation: $`\mathrm{Rel}(x,\mathrm{pt};\mathrm{Ext}(\mathrm{pre}_r))`$ holds. This is round-by-round knowledge soundness.

**(N) Node.** Let $K$ be a finite field of characteristic 2, with $|K|\ge 4$.

- In some round $`i^{\circ}<r`$ the challenge is $`\rho_{i^{\circ}}=(a,a')`$, where $a$ ranges over $K^k$. The next clear part $`\mathrm{cl}_{i^{\circ}+1}`$ holds a *symbol* $y_c\in K$ for each slot.
- A *word* $\Omega\in K^k$ has a *slice* $`\mathrm{sl}_n(\Omega)`$ for each child. An efficient predicate, which does not call $G$, says whether $\Omega$ is *valid* for $`(z_{i^{\circ}},c,R)`$. Validity implies $`\mathrm{Check}(R_n,\mathrm{sl}_n(\Omega))=1`$ for all $n$.
- The prefix determines a single word $`\Omega^{*}(\mathrm{pre}_{i^{\circ}})`$, not necessarily efficiently. For every good pair, $`\Omega^{*}`$ is valid and $`y_c=\langle a,\Omega^{*}\rangle`$.

For an example, take three rounds of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), for a circuit that runs Check on the slices (Lemma 8). The prover lays out the wires in rows, encodes each row, and commits to the columns $f$. The challenge $\rho_1$ asks for a random combination $m_2$ of the rows. That fixes how the rows decode, and so fixes $`\Omega^{*}`$. In $\rho_2=(a,a')$, the part $a'$ combines the constraints of slot $c$ into one equation, whose constant term $`\mathrm{nv}_c`$ depends on $R$. The message $m_3$ holds polynomials that must sum to $`\mathrm{nv}_c`$ and to $y_c$. Finally $\rho_3$ picks columns, which $`\mathrm{nv}_0`$ lists with the public weights needed to test them. The log keeps the type, three digests, the nonces and the symbols.

### Logs and paths

The verifier receives an *object*. This is a forest of proofs without bodies, the *log*, together with a body for the *top* of each tree. A proof may occur many times. The verifier rebuilds every record, using $G$. At a *live* slot it reads $x$, or rebuilds $R$ from the children, and computes $`\mathrm{nm}_c=h_{\mathrm{nm}}(R)`$ and $`\mathrm{nv}_c`$. At a *dead* slot, whose subtree was cut, it reads those two values from the log unchecked.

We follow one *path* of live slots, from a leaf to its top. It is written as a string $o$ that lists a depth $d'\le d$, the records of proofs $`v_0,\ldots,v_{d'}`$, a slot $c_j$ and a content $R^j$ for each, indices $`n_1,\ldots,n_{d'}`$, a body, and anything else. Acceptance is any predicate $\mathrm{Acc}(o,G)$ that implies the following.

- **(A1)** $v_0$ is a leaf, the others are nodes, and the record of $`v_{j-1}`$ is entry $n_j$ of $R^j$.
- **(A2)** The name of slot $c_j$ of $v_j$ is $`h_{\mathrm{nm}}(R^j)`$.
- **(A3)** $G$ has the required zero bits at all points of $v_j$, and the record of $v_j$ fits $(c_j,R^j,\rho)$ for the challenges $\rho$ that $G$ gives.
- **(A4)** The body passes Check with the record of the top $`v_{d'}`$.
- **(A5)** The first points of $`v_0,\ldots,v_{d'}`$ are distinct. The verifier tests this.

### The experiment

We hold the random oracle in superposition. Each point $z$ has a register $`\mathsf{C}_z`$, its *cell*, whose basis is the possible values of $G(z)$ and which starts in the uniform state $|+\rangle$. [Zhandry](https://eprint.iacr.org/2018/276) (Lemma 2) shows that this is perfectly indistinguishable from a random $G$. Everything else lives in a register $\mathsf{A}$, which starts in any state independent of $G$ and the hash keys. The whole space is $`\mathsf{A}\otimes\bigotimes_z\mathsf{C}_z`$.

The *experiment* is $`\mathcal{A}=U_q\mathcal{O}U_{q-1}\cdots\mathcal{O}U_0`$, where each $U_t$ acts on $\mathsf{A}$. Call an operator *diagonal* in a register if it commutes with that register's basis projectors. The query $\mathcal{O}$ is diagonal in an address register and in all cells, and at address $z$ it acts only on $`\mathsf{A}\otimes\mathsf{C}_z`$. We write $\phi$ for the final state, $\langle X\rangle$ for $\langle\phi|X|\phi\rangle$, and $[\cdot]$ for the projector on the basis states that satisfy a predicate. A register of $\mathsf{A}$ holds the path $o$, and $\Pi=[\mathrm{Acc}(o,G)]$.

$\mathcal{A}$ contains the attacker, the honest parties, any advice, simulations of any other oracles, and the rule that names the path. All of them are unitaries that we may invert, so there can be no outside challenger. Writing $o$ requires the verifier to rebuild the records. Its queries count, though they are classical and Lemma 9 charges less for those. The queries of Acc do not count.

The tops' bodies may be replaced by a final proof under another oracle. Then $\mathcal{A}$ runs that proof's straight-line extractor, and we add its error. If $\mathcal{A}$ contains a zero-knowledge simulator that reprograms $G$, the simulator keeps the reprogrammed points in $\mathsf{A}$. Paths through such points fail (A3), and we say nothing about them.

**What is extracted.** The extractor runs $\mathcal{A}$ once, and measures $\Pi$, the leaf's first point and $x$. These have their real joint distribution with the keys, and with any event that we put into Acc. It then works on the remaining state, destroying the rest of the output. It returns a preimage $m_1$ of $`\mathrm{dg}_1`$, and a *witness* for $x$ and the ports in $m_1$.

### Collapsing

A quantum attacker can hold a superposition of preimages of one digest. A hash is *collapsing* if no efficient attacker can tell whether that superposition has been measured ([Unruh](https://eprint.iacr.org/2015/361), Definition 22). In the game, a *first stage* outputs a state, a register $\mathsf{B}$ and a classical digest, such that measuring $\mathsf{B}$ gives a preimage of the digest with probability 1. In Game 1, $\mathsf{B}$ is measured in the computational basis, and in Game 2 it is left alone. A *second stage* gets the state and $\mathsf{B}$, and outputs a bit. The advantage is the absolute difference between the two probabilities of a 1.

Our proofs build finitely many such programs, and finitely many collision finders. $\mathrm{Clp}(h;T',T'')$ is the largest advantage of those programs against $h$, and $\mathrm{Col}(h;T')$ is the largest probability that one of those finders gives a collision. $T'$ bounds the strict time and memory of a finder or a first stage, and $T''$ those of a second stage. We keep the stages apart because, against an ideal hash, a long second stage is worth much less than a long first one (Section 10). The theorems take these numbers as parameters, and assume nothing else about the hashes. When a program "keeps a branch", it outputs a fixed preimage and the bit 0 on the other branches.

Hash keys are drawn first in every experiment, and are a classical input of all circuits. A game draws the key of its own hash, as in [Unruh's keyed definition](https://eprint.iacr.org/2016/508) (Definition 7). The other keys are either the same key or independent ones, which the program draws. (L) and (N) must hold for every key, with the same sizes and the same $\varepsilon_i$. Clp, Col, Pr and $\mathbf{E}$ include the mean over keys, as does $\langle\cdot\rangle$ in a bound with Clp. We may take this mean because the proofs use only signed differences of probabilities, and use them linearly. If $`h_{\mathrm{nm}}`$ is an independent random function, it counts as a key that is only queried, and outside its own games it is simulated like $G$.

Each program gets the experiment's circuits and one copy of its initial state, both fixed before the keys. For a keyless hash this advice could hold a collision, and then the bounds can be vacuous.

### Time

Every operation that we use is a $U_t$, the query $\mathcal{O}$, an inverse of these, a reversible classical gate, an exact one-qubit gate, or an operation on one cell named by a register. A long cell, such as one that holds $a$, may be split into blocks, and an operation on it then counts one step for each block. There are far too many cells to store them all. But $|+\rangle$ is 0 in the Fourier basis, and after $T'$ steps at most $T'$ blocks are nonzero, so we store only those. This is Zhandry's *compressed oracle*; see also Appendix B of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280).

We assume an exact, uniquely represented quantum dictionary with unit-cost find, insert and erase, both for the cells and for the boxes of Section 5 (compare [Bernstein, Jeffery, Lange and Meurer](https://eprint.iacr.org/2013/199)). Given exact controlled rotations, Lemma 17 of [the page on encrypted witnesses](../recursion/registered-escrow-leaves.md) builds such a store at polylogarithmic cost per bit of an entry. So all our times, including their linearity in $\ell$, are for machines with quantum-addressable memory. With sorted lists in its place, time $T'$ becomes a plain circuit of $\tilde{O}(T^{\prime 2})$ gates on $\tilde{O}(T')$ qubits, both multiplied by the length of an entry.

$T$ bounds the time of one controlled run of $\mathcal{A}$, of Acc, Check, validity, Rel and Ext, and of key generation. It also bounds the sizes of a cell and of $\mathsf{A}$.

An *effect* is an operator with $0\preceq X\preceq 1$. It describes a test that accepts a unit vector $\chi$ with probability $\langle\chi|X|\chi\rangle$. The effect is *realized* in time $T'$ if $`X=\iota_0^{*}Y\iota_0`$, where $\iota_0$ adds *clean* ancillas $|0\rangle$, the star is the adjoint, and $Y$ is a projector that can be measured coherently in time $T'$.

## 3. Tools

We often need to separate the states on which a test almost never succeeds from the rest. If the test has effect $X$, we use the soft threshold $\tau(X+\tau)^{-1}$. On an eigenvector with success probability $\sigma$, its value is $\tau/(\sigma+\tau)$, which is near 1 for $\sigma\ll\tau$ and near 0 for $\sigma\gg\tau$. This threshold is the optimum of a ridge regression, so we can bound it from either side by exhibiting one vector, without knowing any eigenvalues.

**Lemma 1 (ridge identity).** Let $S$ be a linear map, $\tau>0$ and $`F=\tau(SS^{*}+\tau)^{-1}`$. For every vector $\chi$,

```math
\langle\chi|F|\chi\rangle=\min_{\xi}\ \Vert\chi-S\xi\Vert^2+\tau\Vert\xi\Vert^2=\max_{\chi'}\ 2\mathrm{Re}\langle\chi'|\chi\rangle-\Vert\chi'\Vert^2-\Vert S^{*}\chi'\Vert^2/\tau.
```

If $`X\succeq SS^{*}`$, then $\tau(X+\tau)^{-1}\preceq F$.

*Proof.* The first function is convex, with zero gradient at $`\xi=S^{*}F\chi/\tau`$. There $\chi-S\xi=F\chi$, and the value is $\langle F\chi|F^{-1}|F\chi\rangle=\langle\chi|F|\chi\rangle$. Completing the square turns the second function into $\langle\chi|F|\chi\rangle-\Vert F^{-1/2}(\chi'-F\chi)\Vert^2$. The last claim holds because inversion reverses the order of positive definite operators. ∎

To measure the threshold we use the rotation of Grover's algorithm. Let $\iota$ be an isometry and $Y$ a projector on its target space, and put $`X=\iota^{*}Y\iota`$ and $`\mathrm{Rot}=(2\iota\iota^{*}-1)(1-2Y)`$. Let $\chi$ be a unit eigenvector of $X$ with eigenvalue $\sigma=\sin^2\theta$, where $0\le\theta\le\pi/2$. By Jordan's lemma, the span of $\iota\chi$ and $Y\iota\chi$ is invariant under $`\iota\iota^{*}`$ and $Y$, Rot rotates it by $2\theta$, and orthogonal eigenvectors give orthogonal spans.

A *call* is one controlled use of Rot, or one measurement of $Y$ or of $`\iota\iota^{*}`$. A procedure made of calls acts on each span with amplitudes that depend only on $\sigma$. We need two such procedures. Test detects that $\sigma$ is small, and Search reaches $Y$ when it is not.

**Lemma 2 (two procedures).** Let $\tau>0$, let $C\ge 1$ be an integer, and put $F=\tau(X+\tau)^{-1}$. Each procedure starts in the image of $\iota$.

- **(a) Test** makes at most $1+3/\sqrt{\tau}$ calls, and accepts with an effect $\tilde{F}$ such that $F\preceq\tilde{F}\preceq 1.03F$.
- **(b) Search** makes at most $\sqrt{2C/\tau}+2C+1$ calls. It is a unitary $W$ with clean ancillas, followed by a measurement of $Y$. It *fails*, by giving the outcome 0, with an effect at most $F+(3/4)^C$.

The proof is in Appendix A. A third procedure, Lemma 2(c), estimates $\sigma$. It is needed for Lemma 6, and is in Section 1 of [the supplement](logged-pcd-quantum-lemmas.md).

## 4. Forks, bad challenges and names

A classical forking argument rewinds the attacker to the query that fixed a challenge, and redraws the challenge. A quantum attacker has no such query, since every query may touch every point a little. So we rewind to a random time, and ask whether the challenge's cell is uniform there.

To see what this measures, take a deterministic attacker that asks for one challenge, and is accepted if the challenge lies in a set of density $p$. Take the accepted part of its final state, and rewind it to before the query. The cell is now a uniform superposition over that set, and so it passes a test for the uniform state with probability $p$. That is exactly the probability of being accepted again with a fresh challenge. We call an accepted state lucky if it almost never passes this test.

### The filter

Let $`A_t=U_q\mathcal{O}\cdots U_{t+1}\mathcal{O}`$ be the run from time $t$ to the end. For $0\le t\le q$, the operator $X$ in the *frame* of time $t$ is $`X^{(t)}=A_tXA_t^{*}`$: rewind to time $t$, apply $X$, and run forward again. A function of the values of cells commutes with every $A_t$.

Fix a point $z$ with $b$ grinding bits. Let $P$ project $`\mathsf{C}_z`$ on $|+\rangle$, let $\bar{P}$ project it on the uniform state over the values that start with $b$ zeros, and put $Z=[G(z)\text{ starts with }b\text{ zeros}]$. Then $ZP=\bar{P}ZP$ and $\Vert ZP\Vert^2=2^{-b}$.

A *site* is a point together with the use that the path makes of it. A path *shows* two kinds. Its *test sites* are the pairs $(z_i,c_j)$, for the points $z_i$ of each $v_j$. Each node $v_j$ also has a *read site* $`(z_{i^{\circ}},c_j,n_j,c_{j-1})`$, which Section 7 will use to read its word. In bounds, $r$ and $\ell$ are maxima over the types, so a path shows at most $\bar{r}=r(d+1)$ sites of each kind.

For a site $\beta$ at $z$, let $`\mathrm{Sh}_{\beta}=[o\text{ shows }\beta]`$, which is a projector on $\mathsf{A}$, and put $`\Pi_{\beta}=\Pi\,\mathrm{Sh}_{\beta}`$. Let $`s_{\beta}`$ be the number of sites of its kind at $z$. This is $s$ for test sites, and the number of triples $(c,n,c')$ for read sites. Fix $\tau_0>0$, and put

```math
\Lambda=2q+\sqrt{\bar{r}},\qquad w_t=\frac{1_{t>0}+1_{t<q}+\sqrt{\bar{r}}\,1_{t=q}}{\Lambda},\qquad\tau_{\beta}=\frac{2^b\tau_0}{s_{\beta}},
```

```math
S_{\beta}(\xi_0,\ldots,\xi_q)=\Pi_{\beta}\sum_t\sqrt{w_t}\,\bar{P}^{(t)}\xi_t,\qquad F_{\beta}=\tau_{\beta}(S_{\beta}S_{\beta}^{*}+\tau_{\beta})^{-1}\Pi_{\beta}.
```

The weights $w_t$ sum to 1, and $`S_{\beta}S_{\beta}^{*}=\sum_tw_t\Pi_{\beta}\bar{P}^{(t)}\Pi_{\beta}`$ is the test that we described, with time $t$ chosen with probability $w_t$. The *filter* $`F_{\beta}`$ is its soft threshold. It is near 1 on lucky states, and small where the test passes with probability well above $`\tau_{\beta}`$.

We can measure the filter, nearly exactly. With $|w\rangle=\sum_t\sqrt{w_t}|t\rangle$, take $\iota\chi=\chi\otimes|w\rangle$ on the image of $`\Pi_{\beta}`$, and $Y=\sum_t\bar{P}^{(t)}\otimes|t\rangle\langle t|$. Then $`\iota^{*}Y\iota=S_{\beta}S_{\beta}^{*}`$, a call costs $O(T)$, and Test gives an effect $`\tilde{F}_{\beta}`$ between $`F_{\beta}`$ and $`1.03F_{\beta}`$. Like all effects below, it is extended by zero outside its subspace. It is diagonal in every cell except $`\mathsf{C}_z`$, and it never uses the initial state.

Two lemmas make the filter useful. The first says that lucky states are rare.

**Lemma 3 (forks).** Summed over the sites of one kind, $`\sum_{\beta}\langle F_{\beta}\rangle\le\tau_0\Lambda^2`$.

*Proof.* By Lemma 1, it is enough to write $`\Pi_{\beta}\phi`$ as $`S_{\beta}\xi`$ for a short $\xi$. The cell starts uniform, and only a query to $z$ can change that, so we telescope over the queries, as in the measure-and-reprogram technique of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282).

Fix $\beta$ at $z$. For $1\le t\le q$, let $I_t=[\text{address}=z]^{(t-1)}$, which says that query $t$ asks $z$. Put $I_0=0$ and $`I_{q+1}=\mathrm{Sh}_{\beta}`$. Since $U_t$ commutes with $P$, we have $`P^{(t-1)}-P^{(t)}=(P-\mathcal{O}^{*}P\mathcal{O})^{(t-1)}`$. This vanishes at other addresses, so it equals its product with $I_t$. Also $P^{(0)}\phi=\phi$, and $`\Pi_{\beta}P^{(q)}=\Pi_{\beta}P^{(q)}\mathrm{Sh}_{\beta}`$ because $`\mathrm{Sh}_{\beta}`$ acts on $\mathsf{A}$. Therefore

```math
\Pi_{\beta}\phi=\Pi_{\beta}\Big(P^{(q)}+\sum_{t=1}^q(P^{(t-1)}-P^{(t)})\Big)\phi=\Pi_{\beta}\sum_{t=0}^qP^{(t)}(I_{t+1}-I_t)\phi.
```

By (A3), $`\Pi_{\beta}=\Pi_{\beta}Z`$. So $`\Pi_{\beta}\phi=S_{\beta}\xi`$ with $`\xi_t=w_t^{-1/2}(ZP)^{(t)}(I_{t+1}-I_t)\phi`$. Apply $\Vert\psi-\psi'\Vert^2/(g+g')\le\Vert\psi\Vert^2/g+\Vert\psi'\Vert^2/g'$, with $g$ and $g'$ the parts of $w_t$, to get

```math
\Vert\xi\Vert^2\le 2^{-b}\Lambda\Big(2\sum_{t=1}^q\langle I_t\rangle+\langle\mathrm{Sh}_{\beta}\rangle/\sqrt{\bar{r}}\Big).
```

Lemma 1 gives $`\langle F_{\beta}\rangle\le\tau_{\beta}\Vert\xi\Vert^2`$. Now sum over the $`s_{\beta}`$ sites at $z$, and over all $z$. For each $t$ the $\langle I_t\rangle$ sum to at most 1, and $`\sum_{\beta}\mathrm{Sh}_{\beta}\preceq\bar{r}`$. The total is at most $\tau_0\Lambda(2q+\sqrt{\bar{r}})$. ∎

This is why the main error hardly depends on the depth: all levels draw on the same $q$ queries. It matters that a site does not record its level $j$, which would multiply $`s_{\beta}`$, and with it the main error, by $d+1$.

The second lemma says that a state whose challenge lies in a small set must be lucky.

**Lemma 4 (bad challenge).** Let $\beta$ be a site at $z$, and let the projector $D$ say that the challenge in $`\mathsf{C}_z`$ lies in a given set of density at most $\varepsilon$. Then $`D\Pi_{\beta}\preceq(1+\varepsilon/\tau_{\beta})F_{\beta}`$.

*Proof.* $D$ commutes with $`\Pi_{\beta}`$ and with every $A_t$, so $`\Vert DS_{\beta}\Vert^2\le\sum_tw_t\Vert D\bar{P}D\Vert\le\varepsilon`$. For $`\chi=\Pi_{\beta}\chi`$ and any $\xi$, it follows that $`\Vert D\chi\Vert\le\Vert\chi-S_{\beta}\xi\Vert+\sqrt{\varepsilon}\Vert\xi\Vert`$. By Cauchy–Schwarz, the square of this is at most $`(1+\varepsilon/\tau_{\beta})(\Vert\chi-S_{\beta}\xi\Vert^2+\tau_{\beta}\Vert\xi\Vert^2)`$. Minimize over $\xi$ by Lemma 1. ∎

Put $`\hat{\varepsilon}=\max s\,2^{-b_i}\varepsilon_i`$, over all types and rounds, and $\alpha=1+\hat{\varepsilon}/\tau_0$. At a test site of round $i$, we have $`1+\varepsilon_i/\tau_{\beta}\le\alpha`$. If each test site had one bad set, fixed in advance, the two lemmas would bound the probability of an accepted path with a bad challenge by $\alpha\tau_0\Lambda^2=(\hat{\varepsilon}+\tau_0)\Lambda^2$. Up to the factor 1.03 from Test, $\hat{\varepsilon}\Lambda^2$ is the main term of Theorem 1. The rest goes into the slack: we will take $\tau_0$ of order $\delta/\Lambda^2$, and a smaller $\tau_0$ makes Test slower.

Our bad sets, however, depend on data hidden behind hashes, which we learn only later. The virtue of the filter is that it does not depend on the set.

### Names

The first hidden datum is the content $R$ of a slot, of which the point holds only a hash. We will measure it, and collapsing shows that this hardly raises the filters.

An *item* $u=(z_1,c,R)$ is a proof's first point, a slot and a content. Put

```math
\Pi_u=\Pi\,[\text{some }v_j\text{ has first point }z_1,\ c_j=c,\ R^j=R].
```

By (A5) this $v_j$ is unique, and we call it $v$. As $\beta=(z_i,c)$ ranges over the test sites of round $i$ whose point extends $z_1$, the projectors $`\Pi_u\Pi_{\beta}`$ are orthogonal, with sum $\Pi_u$. The item's filter for round $i$ is the sum $`F_{u,i}=\sum_{\beta}\Pi_u\tilde{F}_{\beta}\Pi_u`$ over these sites. To realize it, copy the bit $\Pi_u$ and then $\beta$ to ancillas, and run Test controlled on the copy. One circuit serves all sites. Fix the integer $C$ of Search, and let

```math
T_1=O\big(T(C+(C/\min_{\beta}\tau_{\beta})^{1/2})\big),
```

which is time enough for a few Tests and Searches.

**Lemma 5 (names).** $`\sum_{u,i}\langle F_{u,i}\rangle\le 1.03\tau_0\Lambda^2+\bar{r}\,\mathrm{Clp}(h_{\mathrm{nm}};4T,T_1)`$.

*Proof.* We build a collapsing game. The first stage runs $\mathcal{A}$, adds a uniform superposition over the $\bar{r}$ pairs $(j,i)$, and keeps the branch where $\Pi$ holds and $v_j$ has a round $i$. It computes the site $\beta$ of that round. By (A5), $\beta$ and $o$ determine $(j,i)$, so it can erase the pair. It then measures $\beta$, which leaves the state $`\Pi_{\beta}\phi/\sqrt{\bar{r}}`$. Finally it copies the content of the slot to $\mathsf{B}$. By (A2), this is a preimage of the name in the point of $\beta$. All this takes one run of $\mathcal{A}$, a coherent test of Acc and some copying, within time $4T$.

The second stage erases the copy and runs Test. It accepts with probability $`\sum\langle F_{u,i}\rangle/\bar{r}`$ in Game 1, and $`\sum\langle\tilde{F}_{\beta}\rangle/\bar{r}`$ in Game 2. Lemma 3 bounds the second sum by $1.03\tau_0\Lambda^2$. ∎

## 5. Filling a table

Bad sets also depend on the messages and on the whole string $f$, but one body opens only a few columns of $f$. A classical extractor would rerun the prover, copying the opened columns into a table, until a further run rarely opens anything new. A quantum extractor has to take more care. Collapsing lets it measure the value at a known position unnoticed, but learning which positions were opened disturbs the state. That could turn an ordinary state into a lucky one, and our bound on the filters would be lost.

We do not try to restore the state. Instead we collect everything that we want to keep small in one operator, the *energy*, and fill the table in a way that barely raises its mean.

**Setting.** Some program has produced classical *outcomes* and a state, of total weight at most 1, and everything below may depend on the outcomes. A *history* lists all the outcomes of a program. $\mathbf{E}$ sums over histories by weight, and inside it $\langle\cdot\rangle$ is taken in the normalized state of the history.

- An *energy* is an operator $H$ such that $H/\nu$ is an effect realized in time $T_1$, for a number $\nu\ge 1$.
- A *supply* is a way to get openings from the state. It is an isometry $\iota$ on a subspace, with mutually orthogonal projectors $`V_{\omega}`$ on its target space, one for each result $\omega$. It is applied and measured coherently in time $T_1$. The sum $V$ of the $`V_{\omega}`$ need not be 1, since a supply may fail. Its circuit first copies the test for the subspace to a bit, which every $`V_{\omega}`$ requires to be set. So if $X$ sums the $`V_{\omega}`$ over a set of results that we can test in time $T_1$, the effect $`\check{X}=\iota^{*}X\iota`$ is realized, extended by zero.
- There are $N$ *places*, and each $\omega$ *opens* at most $N'\le N$ of them. Its value $\omega[p]$ at place $p$ is a *chain* of preimages under hashes $h_1,h_2,\ldots$, in one fixed order, like a Merkle path read from the root. The first digest is fixed by $p$ and the outcomes, and each later one by $p$ and the link before it.
- A *table* $\mathrm{tb}$ fills some of the places. $V^{\mathrm{tb}}$ is the sum of the $`V_{\omega}`$ whose opened places are all filled.

So $\check{V}-\check{V}^{\mathrm{tb}}$ is the effect that the supply succeeds and opens a place that the table lacks.

**Lemma 6 (fill).** Let $`0<\zeta\le 1`$ and $`J=\lceil\log_{5/4}(2N'/\zeta)\rceil`$. There is a procedure Fill, of time $O((\nu+2)J^2N\zeta^{-1}T_1)$, that either *stops* with no output, or outputs a state and a table of values $\omega[p]$. It satisfies

```math
\mathbf{E}\big[1_{\text{stop}}+1_{\text{no stop}}\langle H+\check{V}-\check{V}^{\mathrm{tb}}\rangle_{\text{after}}\big]\le\mathbf{E}\big[\langle H\rangle_{\text{before}}+\zeta\big]+\frac{J}{2}\sum_j\mathrm{Clp}(h_j),
```

where the last term takes the largest $J$ over the outcomes. The first stage of each game runs the program and part of Fill, and the second stage takes time of the order of $1/J$ times that of Fill. Until it stops, Fill preserves every subspace that is invariant under $H$ and all the $`\check{V}_{\omega}`$.

With $H=0$, this is the classical guarantee: up to the hash terms, the probability that Fill stops or that the next opening goes outside the table is at most $\zeta$. With a general $H$, that probability and the energy afterward are together bounded by the energy before, with the same error.

*Proof sketch.* Add to the energy a small penalty $\mu$ for each empty place that the supply opens, up to a total of 1. Give each empty place a register, its *box*, and add a weak term that swaps "empty" in the box with the value opened there. Now run phase estimation on this total energy. That conserves its mean, and leaves nearly an eigenvector.

If a place has only one possible value, the eigenvalue equation gives "empty" and "filled" equal weight in the part of an eigenvector that opens it. If it has several, a Test built from the eigenvalue equation either shows that "empty" has at most about twice the weight of "filled", or tells measured values from unmeasured ones, which is a collapsing advantage. So measuring the boxes removes a constant fraction of the penalty. That pays for multiplying $\mu$ by $5/4$.

Call this an *epoch*. Then $J$ epochs raise $\mu$ from $\zeta/2N'$, where the penalty is at most $\zeta/2$, to 1, where it is $\check{V}-\check{V}^{\mathrm{tb}}$. In each epoch, one estimation at precision about $\zeta/JN$ serves all the places, so the time is linear in $N$. The full proof is in Section 1 of [the supplement](logged-pcd-quantum-lemmas.md). ∎

### The places of a proof

We will run Fill once for each round $i$ of a proof, after measuring its point $z_i$. Each result $\omega$ of the supply gives a record with that point, and a body that passes Check with it.

In a round $i\ge 2$ there is one place, with value $m_i$. In round 1, place 0 has value $m_1$, and place $p\in[\ell]$ has the chain that runs from $m_1$ down the Merkle opening to column $p$. In a balanced tree this chain has $\bar{\ell}=\lceil\log_2\ell\rceil+1$ links after $m_1$. Each column has its own chain, so we need not require that the openings in one body agree with each other. Two different values at one place give a hash collision, at the first link where they differ. The table defines an IOP string $f$, with the recorded columns where it has them and a default elsewhere.

Give round 1 the accuracy $\zeta/2$, and each other round $\zeta/2r$. With $`J=\lceil\log_{5/4}(4r(\max|\mathrm{pos}|+1)/\zeta)\rceil`$, the Fills of one proof take time

```math
T_2(\zeta)=O(\nu J^2(\ell+r^2)\zeta^{-1}T_1).
```

We can now define what each level pays to the hashes. In this sum, the first two advantages are taken at times $T_2(\zeta)$ and $T_2(\zeta)/J$, and the collision terms at time $T_2(\zeta)$:

```math
\mathrm{Hash}(\zeta)=\frac{J}{2}\big(r\,\mathrm{Clp}(h_{\mathrm{dg}})+\bar{\ell}\,\mathrm{Clp}(h_{\mathrm{tr}})\big)+\mathrm{Col}(h_{\mathrm{dg}})+\mathrm{Col}(h_{\mathrm{tr}})+\nu\,\mathrm{Clp}(h_{\mathrm{nm}};4T,T_1).
```

The first two advantages come from Lemma 6. Their programs follow the extraction run of Section 6 or 8, at any level, as far as some epoch, where they hand over a link, and then run Test. The collision finders follow that run to its end, and then measure the supply and compare the result with the table. The programs for names run $\mathcal{A}$, hand over a content and run Test, as in Lemma 5, so their first stage is short.

### Later strings

An IOP of FRI type commits to strings in later rounds too, and our results extend to that format. Let each round $i$ send a string $f_i$ of length $\ell_i$, with its Merkle root in $m_i$. The prefix $`\mathrm{pre}_i`$ holds $f_1,\ldots,f_i$, so $`\Omega^{*}`$ sees only $`f_1,\ldots,f_{i^{\circ}}`$. Dn chooses its positions one by one, from the record, the messages and the columns read so far. A body opens exactly the columns that Dn reads, and in a good pair Dn must accept on $f_1,\ldots,f_r$.

Give every round places like those of round 1, starting from $`\mathrm{dg}_i`$, and the accuracy $\zeta/r$. The Fill of round $i$ still makes $`\mathrm{pre}_i`$ classical, and Dn reads the same values from the tables as from any body that agrees with them. So all the proofs below still hold. In $T_2$, replace $\ell+r^2$ by $r(\sum\ell_i+r)$. In Hash, replace $\bar{\ell}$ by $r\bar{\ell}$. Take $|\mathrm{pos}|$ and $\bar{\ell}$ to be maxima over the strings. The time in Section 1 then gains a factor $r$, with $\ell$ the total length.

## 6. Extracting from a single proof

We start at depth 0, where the leaf is its own top and its body is in the output. The extractor takes the rounds in order. In each it first fills the table, which fixes the prefix and with it the bad set, and only then measures the challenge. If no challenge is bad, and some passing body lies wholly within the finished table, then (L) gives a witness.

To pay for bad challenges, we set aside a budget at the start: $\alpha$ times the filter of each round. Lemma 5 bounds this budget. We carry it through each Fill as part of the energy, so it hardly grows (Lemma 6), and we spend a round's share when we measure that round's challenge (Lemma 4).

**Proposition 1 (depth 0).** Let $d=0$, assume (L), and put $\nu=1+r\alpha$. An extractor of time $T_2(\zeta)$ has

```math
\Pr[\Pi,\ \text{no witness}]\le 1.03\Lambda^2(\hat{\varepsilon}+\tau_0)+\zeta+\mathrm{Hash}(\zeta).
```

*Proof.* Run $\mathcal{A}$, and measure $\Pi$ and the item $u=(z_1,1,x)$. All the operators below preserve the image of $\Pi_u$, so we work there. The supply just looks at the output: $\iota=1$ and $`V_{\omega}=\Pi_u[o\text{ holds the record and body }\omega]`$. These pass Check by (A4). Let $`V_{<i}`$ be the sum of the $`V_{\omega}`$ whose opened places in the rounds before $i$ are all filled, so that $`V_{<1}=1`$. The energy for round $i$ is

```math
H_i=(1-V_{<i})+\alpha\sum_{i'\ge i}F_{u,i'}.
```

Its first term says that the body opens a place that the earlier rounds left empty, and its second is the unspent budget. To realize $H_i/\nu$, choose one summand in superposition, with amplitude $(\text{coefficient}/\nu)^{1/2}$.

*The run.* For $i=1,\ldots,r$:

1. Run Fill with the energy $H_i$, taking as the supply those $\omega$ in $`V_{<i}`$ that have the measured point $z_i$.
2. Measure the cell at $z_i$.
3. Measure $`z_{i+1}`$, or the whole record if $i=r$.

Then output $m_1$ and $`\mathrm{Ext}(\mathrm{pre}_r)`$.

*Invariance.* Fill must not undo an earlier measurement, and the measurements must not disturb the remaining budget. Let $`\mathcal{K}_i`$ be the subspace where everything measured outside Fill before round $i$ has its measured value: the points $z_1,\ldots,z_i$, and the cells at $`z_1,\ldots,z_{i-1}`$. It is invariant under each $`V_{\omega}`$, and those with another $z_i$ vanish on it. It is also invariant under $`F_{u,i'}`$ for $i'\ge i$. That filter is block diagonal in $`z_{i'}`$, which determines $z_i$, and each block is diagonal in every cell but its own. So Fill stays in $`\mathcal{K}_i`$, and there the two measurements of round $i$ commute with $`H_{i+1}`$.

*The potential.* After the Fill of round $i$, we count the energy as $`H'_i=H_i+V_{<i}-V_{<i+1}`$, which is the operator that Lemma 6 bounds. The prefix $`\mathrm{pre}_i`$ is now classical, so we can put $`D_i=[\rho_i\in B_i(\mathrm{pre}_i)]`$. If the table lacks a message, then $`V_{<i+1}=0`$ on $`\mathcal{K}_i`$, and we take the bad sets to be empty. The $D_i$ occur only in the analysis, and no program has to decide them.

The *potential* $\Psi$ is the probability that a Fill has stopped, plus the probabilities of the $D_i$ of past rounds, plus the mean energy. By Lemma 6, the Fills together raise it by at most $\zeta$ and the first term of Hash. On $`\mathcal{K}_i`$, only the site $(z_i,1)$ contributes to $`F_{u,i}`$, so Lemma 4, compressed to $`\mathcal{K}_i`$, gives

```math
D_i+H_{i+1}\preceq\alpha F_{u,i}+H_{i+1}=H'_i.
```

Hence the measurements do not raise $\Psi$.

*The end.* Let $`V_{\ne}`$ be the part of $`V_{<r+1}`$ whose bodies differ from some entry of the table. Such a body gives a collision, so the mean of $`V_{\ne}`$ is at most the two Col terms. Now take a history with no stop and no $D_i$. Its measured record fits the challenges, by (A3). If $`V_{<r+1}\ne V_{\ne}`$ on $`\mathcal{K}_{r+1}`$, then some body passes Check and agrees with the table at every place that it opens. So $`(\mathrm{pre}_r,\rho_r)`$ is good, and Ext gives a witness by (L). Otherwise $`H_{r+1}+V_{\ne}=1`$ there, and we have paid for the whole weight of the history.

So $`\Pr[\Pi,\ \text{no witness}]`$ is at most the final $\Psi$ plus the Col terms. The first $\Psi$ is $`\alpha\sum_{u,i}\langle F_{u,i}\rangle`$, which Lemma 5 bounds. ∎

The order in which the attacker made its queries plays no role. The run fixes $m_i$ before it looks at $\rho_i$, and the filter certifies that $\rho_i$ is fresh.

## 7. Reading a word from one symbol

Below the top, the output holds no bodies. A body is a slice of the parent's word, of which we have only the symbol. We now turn the read of Section 1 into a supply of such words.

Over $K$, the sign $(-1)^y$ becomes $(-1)^{\mathrm{tr}(\gamma y)}$, where $`\mathrm{tr}:K\to\mathbb{F}_2`$ is the trace and $\gamma\in K$ is a nonzero multiplier. If the symbol is true for a valid word $\Omega$, this phase shifts the Fourier value of $a$ by $\gamma\Omega$. So wherever the filter's test would have found the cell uniform, with Fourier value 0, we now find $\gamma\Omega$. Search amplifies that event, and seldom fails unless the state is lucky.

Where the symbol is false, the phase is off by a sign whose mean over $\gamma$ is $-1/(|K|-1)$. So we keep $\gamma$ in superposition throughout one Search. Over a large field, the part of the state with a false symbol then costs little more than its own weight, where a plain Fourier transform can lose about twice that.

### Labels

A read site says where to read. We also need the slot's content, to test that a word is valid, and the item of the proof whose body we are after. So a *read label* $\lambda=(\beta,R,R')$ adds to a read site $\beta=(z,c,n,c')$ the contents $R=R^j$ and $R'=R^{j-1}$. Think of it as one edge of the path, joining two items.

- Its *owner* is the item $(z_1,c,R)$, with $z_1$ taken from $z$.
- Its *record* is $R_n$, and its *child* is the item $`(z'_1,c',R')`$, with $`z'_1`$ taken from $R_n$. We require $`z'_1\ne z_1`$.

A *top label* lists the record, slot and content of the top. Its child is the top's item, and it has no owner. For either kind, put $`\Pi_{\lambda}=\Pi\,[o\text{ shows }\lambda]`$. The $`\Pi_{\lambda}`$ with child $u$ are orthogonal, with sum $\Pi_u$. If $u$ belongs to a node, so are those with owner $u$.

Reads have their own filters. Let $F_u^{\circ}$ be the sum of $`\Pi_{\lambda}\tilde{F}_{\beta}\Pi_{\lambda}`$ over the labels that $u$ owns. Then

```math
\sum_u\langle F_u^{\circ}\rangle\le 1.03\tau_0\Lambda^2+2d\,\mathrm{Clp}(h_{\mathrm{nm}};4T,T_1).
```

The proof is that of Lemma 5, with a superposition over $1\le j\le d$ and with two games. The first is for $R$. The second, with $R$ already measured, is for $R'$, whose name is in $R_n$.

### The read

**Lemma 7 (read).** Let $\lambda$ be a read label, and put $\eta=(3/4)^C+2/(|K|-2)$. There is a supply $`\iota_{\lambda},V_{\lambda,\Omega}`$ on the image of $`\Pi_{\lambda}`$, whose results are the words $\Omega$ valid for $(z,c,R)$, and which is diagonal in every cell but $`\mathsf{C}_z`$. Let $`E_{\lambda}=\iota_{\lambda}^{*}\sum_{\Omega}V_{\lambda,\Omega}\,\iota_{\lambda}`$ be the effect that it succeeds. Let $y$ be the owner's symbol $y_c$ in $o$, and let $a$ be taken from $`\mathsf{C}_z`$. For every valid $\Omega$, with $M=[y=\langle a,\Omega\rangle]$,

```math
M\Pi_{\lambda}\preceq E_{\lambda}+\Pi_{\lambda}F_{\beta}\Pi_{\lambda}+\eta\,\Pi_{\lambda}.
```

The read may return a valid word other than $\Omega$. That is just as good, since all we want is a body that passes Check.

*Proof.* Put $\varkappa=|K|-1$, and $\mathrm{ph}(g)=(-1)^{\mathrm{tr}(g)}$ for a $K$-valued function $g$ of basis states. Let $P_a\succeq\bar{P}$ project the $a$-part of $`\mathsf{C}_z`$ on the uniform state. We apply the phase, and add registers for the multiplier and the time:

```math
\iota_{\lambda}\chi=\varkappa^{-1/2}\sum_{\gamma\ne 0}\mathrm{ph}(\gamma y)\chi\otimes|\gamma\rangle|w\rangle.
```

The events that we look for are

```math
Q_{\Omega}=\sum_{\gamma\ne 0,\,t}\mathrm{ph}(\gamma\langle a,\Omega\rangle)P_a^{(t)}\mathrm{ph}(\gamma\langle a,\Omega\rangle)\otimes|\gamma,t\rangle\langle\gamma,t|.
```

The phase here is a function of the cell, so it commutes with $A_t$. Thus $`Q_{\Omega}`$ says that, at time $t$, the Fourier value of $a$ is $\gamma\Omega$. The trace form is nondegenerate, so the $`Q_{\Omega}`$ are mutually orthogonal projectors. To measure them, rewind, transform $a$, divide by $\gamma$ and test validity. Let $W$ be Search for $`\iota_{\lambda}`$, $`Y=\sum_{\text{valid}}Q_{\Omega}`$ and $`\tau=\tau_{\beta}`$. The supply has $`V_{\lambda,\Omega}=W^{*}Q_{\Omega}W`$, and its $`\iota_{\lambda}`$ also adds the ancillas of $W$. Every part is diagonal in the other cells.

Now fix a valid $\Omega$. Put $`S=\Pi_{\lambda}S_{\beta}`$, and let $`\mathrm{ph}_{\gamma}=\mathrm{ph}(\gamma(y+\langle a,\Omega\rangle))`$ be the sign by which our phase is off. It commutes with $`\Pi_{\lambda}`$. Then

```math
\iota_{\lambda}^{*}Y\iota_{\lambda}\succeq\iota_{\lambda}^{*}Q_{\Omega}\iota_{\lambda}\succeq\varkappa^{-1}\sum_{\gamma\ne 0}\mathrm{ph}_{\gamma}SS^{*}\mathrm{ph}_{\gamma}=\tilde{S}\tilde{S}^{*},\qquad\text{where}\quad\tilde{S}\xi'=\varkappa^{-1/2}\sum_{\gamma\ne 0}\mathrm{ph}_{\gamma}S\xi'_{\gamma}.
```

By Lemmas 2(b) and 1, for a unit vector $`\chi=\Pi_{\lambda}\chi`$ and any $\xi'$, the read fails with probability

```math
\langle\chi|1-E_{\lambda}|\chi\rangle\le\Vert\chi-\tilde{S}\xi'\Vert^2+\tau\Vert\xi'\Vert^2+(3/4)^C.
```

We borrow $\xi'$ from the filter. Let $\xi$ attain the minimum in Lemma 1 for $\chi$ and $`S_{\beta}`$, and put $`\psi=\chi-S\xi=\Pi_{\lambda}(\chi-S_{\beta}\xi)`$. Then $`\Vert\psi\Vert^2+\tau\Vert\xi\Vert^2\le\langle\chi|F_{\beta}|\chi\rangle`$. Take $`\xi'_{\gamma}=\varkappa^{-1/2}\xi`$ for every $\gamma$, so that $\Vert\xi'\Vert=\Vert\xi\Vert$. The mean of the signs is $`\varkappa^{-1}\sum_{\gamma\ne 0}\mathrm{ph}_{\gamma}=M-(1-M)/\varkappa`$, and hence

```math
\chi-\tilde{S}\xi'=M\psi+(1-M)\big((1+\varkappa^{-1})\chi-\varkappa^{-1}\psi\big).
```

The two parts are orthogonal. By Cauchy–Schwarz with weights $1-\varkappa^{-2}$ and $\varkappa^{-2}$, the second has squared norm at most $\frac{\varkappa+1}{\varkappa-1}\Vert(1-M)\chi\Vert^2+\Vert(1-M)\psi\Vert^2$. Since $\frac{\varkappa+1}{\varkappa-1}=1+\frac{2}{|K|-2}$, we get $`\langle\chi|1-E_{\lambda}|\chi\rangle\le\langle\chi|1-M+F_{\beta}|\chi\rangle+\eta`$. ∎

## 8. Extracting at any depth

Imagine first that the hashes are injective, so that a proof's digests determine its messages and its string. Take a leaf $v_0$ under two nodes, $v_1$ and the top $v_2$. Let $e_j$ be the probability that the path is accepted and a read of $v_j$ succeeds. Whenever a passing body for a node exists, (N) says that one of its challenges is bad or its symbol is true for a valid word. Lemma 4 charges the first case to filters, and Lemma 7 turns the second into a successful read. The top has a passing body by (A4), and $v_1$ has one whenever the read of $v_2$ succeeds. This suggests

```math
\Pr[\Pi]\le e_2+(\text{filters of }v_2)+\eta,\qquad e_2\le e_1+(\text{filters of }v_1)+\eta.
```

Section 6, with the read of $v_1$ as its supply, should then bound $e_1$ by the probability of finding a witness, plus the leaf's errors. When we add these inequalities, $e_2$ and $e_1$ cancel.

Real hashes compress, so a digest does not determine a prefix. Fill takes the place of injectivity, by fixing one prefix in its table. It also disturbs the state, so we give each level a branch of its own, and start all the branches from the same final state $\phi$.

**Theorem 1 (one leaf).** Assume (L) and (N). Let $\tau_0>0$, $C\ge 1$, $`0<\zeta'\le\zeta\le 1`$ and $\nu=3+r\alpha$, and let $\eta$ be as in Lemma 7. An extractor of time $T_2(\zeta)$ has

```math
\Pr[\Pi,\ \text{no witness}]\le 1.03\Lambda^2(\hat{\varepsilon}+2\tau_0)+\zeta+d(\eta+\zeta')+(d+1)\,\mathrm{Hash}(\zeta').
```

The extractor reads only the leaf's parent and fills only the leaf's table, at accuracy $\zeta$. The $d$ nodes need the finer accuracy $\zeta'$, but their tables are filled only by the programs behind Hash. That is why depth slows the reductions and hardly slows the extractor.

To get the form in Section 1 for $d\ge 1$, take $\tau_0=\delta/(7\Lambda^2)$, $\zeta=\delta/3$, $\zeta'=\delta/(3d)$ and $(3/4)^C\le\delta/(30d)$. Then $\nu=O(r/\delta)$ if $\Lambda^2\hat{\varepsilon}\le 1$, and otherwise the bound is vacuous. For the time, we assume $r^2\le\ell$ and treat as constants the $`s_{\beta}`$, through which the arity enters.

Asymptotically, let the keyed hashes be collapsing against polynomial circuits with the advice of Section 2. They are then also collision resistant, as in Lemma 24 of [Unruh](https://eprint.iacr.org/2015/361). If $d$, $T$, $\ell$ and the $`s_{\beta}`$ are polynomial, and $\hat{\varepsilon}$ and $1/|K|$ are negligible, then for every inverse polynomial $\delta$ the error is at most $\delta$ plus a negligible term. The instance of Lemma 8 has such parameters.

*Proof.* *Choosing a level.* Run $\mathcal{A}$, add a uniform superposition over $0\le j\le d$, and keep the branch where $\Pi$ holds and $j\le d'$. Compute the item $u$ of $v_j$, erase $j$ by (A5), and measure $u$. This leaves the state $\Pi_u\phi/\sqrt{d+1}$. Continue with the run below, at accuracy $\zeta$ for a leaf and $\zeta'$ for a node. Leaf items come from $j=0$, so on them this program is the extractor, with weight $1/(d+1)$. On node items it serves only to prove an inequality.

*The supply.* Fix the item $u=(z_1,c,R)$ of a proof $v$, and work in the image of $\Pi_u$. The body of $v$ comes from its parent's read, or from the output if $v$ is the top. For a top label, let $`\iota_{\lambda}`$ add clean ancillas, and put $`V_{\lambda,\text{body}}=\Pi_{\lambda}[o\text{ holds this body}]`$ and $`E_{\lambda}=\Pi_{\lambda}`$. Now combine the labels with child $u$, writing no label outside the image of $\Pi_u$:

```math
\iota=\sum_{\lambda}|\lambda\rangle\otimes\iota_{\lambda}\Pi_{\lambda},\qquad V_{(\lambda,\Omega)}=|\lambda\rangle\langle\lambda|\otimes V_{\lambda,\Omega}.
```

Each result $\omega=(\lambda,\Omega)$ gives the record of $\lambda$, which is that of $v$ by (A1), and the body $`\mathrm{sl}_n(\Omega)`$. They pass Check by validity, or by (A4) at a top. Let $E_u^{\uparrow}$ be the sum of the $`E_{\lambda}`$ with child $u$, and $E_u^{\circ}$ the sum of those with owner $u$. So $`E_u^{\uparrow}=\check{V}_{<1}`$ says that a body of $v$ arrives from above, and $E_u^{\circ}$ says that the read of $v$ itself succeeds.

*The run* is that of Section 6, with these energies, in which the term with $E_u^{\circ}+F_u^{\circ}$ is for nodes only:

```math
H_i=(1-\check{V}_{<i})+\alpha\sum_{i'\ge i}F_{u,i'}+1_{i\le i^{\circ}}(E_u^{\circ}+F_u^{\circ}),\qquad H'_i=H_i+\check{V}_{<i}-\check{V}_{<i+1}.
```

A failure of the parent's read costs energy, and so does a *success* of the node's own read. The new term is a budget for a true symbol, which we will pay for as if it were a bad challenge.

*Invariance.* Each $`\check{V}_{\omega}`$ lives on the image of $`\Pi_{\lambda}`$, where the record of $v$ is fixed. It is diagonal in the cells of $v$, because the parent's point extends a first point other than $z_1$. The effects $E_u^{\circ}$ and $F_u^{\circ}$ are block diagonal in $`z_{i^{\circ}}`$, and diagonal in every cell but the one at that point. So the argument of Section 6 applies.

*The potential.* For a node, if no message is missing and $`\Omega^{*}=\Omega^{*}(\mathrm{pre}_{i^{\circ}})`$ is valid, enlarge $`D_{i^{\circ}}`$ by the event $`y_c=\langle a,\Omega^{*}\rangle`$. The two measurements of that round decide this event, since $y_c$ is in $`z_{i^{\circ}+1}`$. Sum Lemma 7 over the labels at $`z_{i^{\circ}}`$ that $u$ owns. Together with Lemma 4, this gives on $`\mathcal{K}_i`$

```math
D_i\preceq\alpha F_{u,i}+1_{i=i^{\circ}}(E_u^{\circ}+F_u^{\circ}+\eta).
```

So $`D_i+H_{i+1}\preceq H'_i+1_{i=i^{\circ}}\eta`$, and $\Psi$ grows only by the errors of Lemma 6, and by $\eta$ on node items.

*The end.* Take a history with no stop and no $D_i$. If $`\check{V}_{<r+1}\ne\check{V}_{\ne}`$ on $`\mathcal{K}_{r+1}`$, then $`(\mathrm{pre}_r,\rho_r)`$ is good, as in Section 6. For a leaf, Ext then gives a witness. For a node this case cannot occur: by (N), $`\Omega^{*}`$ would be valid and the symbol true, so $`D_{i^{\circ}}`$ would have held. In the remaining case, $`H_{r+1}+\check{V}_{\ne}=1`$.

*The reads cancel.* So the total weight of all histories is at most the probability of a witness, plus the final $\Psi$ and the Col terms. Bound the final $\Psi$ by the first $\Psi$ and its growth, and multiply by $d+1$:

```math
\sum_u\langle\Pi_u\rangle\le\Pr[\text{witness}]+\sum_u\langle\Pi_u-E_u^{\uparrow}\rangle+\sum_u\langle E_u^{\circ}\rangle+\Gamma.
```

Here $\Pr[\text{witness}]$ is the extractor's success probability, and $\Gamma$ collects the filters $`\alpha\sum\langle F_{u,i}\rangle+\sum\langle F_u^{\circ}\rangle`$ and the errors. Leaf items weigh at most 1 in all, and node items at most $d$. So by Lemma 5 and its form for read labels, $\Gamma$ is at most the claimed bound.

Each read label has one owner and one child, and each path has one top. Therefore $\sum_u\langle E_u^{\uparrow}\rangle=\langle\Pi\rangle+\sum_u\langle E_u^{\circ}\rangle$, and all that remains of the inequality is $\langle\Pi\rangle\le\Pr[\text{witness}]+\Gamma$. ∎

The proof looks at nothing off the path, so other proofs may be reused or cut. The extractor's state stays in the image of $\Pi_u$, so a final measurement gives, beside the witness, a path $o$ with $\mathrm{Acc}(o,G)=1$. Here $G$ is the final content of the cells, which have been redrawn along the path. This $o$ has the leaf's real item, but the rest of it need not have its real distribution.

### Extracting a word

If all we want is a valid word, the extractor needs no table.

**Corollary 1 (one read).** Let $v_0$ be a node too. Give it the read site $`(z_{i^{\circ}},c_0,0,0)`$, and labels $(\beta,R)$ that have no child. Measure $\Pi$, this label, and the $`V_{\lambda,\Omega}`$, which takes one Search. The probability of $\Pi$ without a valid word is at most the bound of Theorem 1 for $\zeta=\zeta'$, plus $\eta$.

*Proof.* Repeat the count with $d+1$ nodes and read sites, $2(d+1)$ games for their labels, and a larger $`s_{\beta}`$. No history ends with a witness. But $\sum_u\langle E_u^{\circ}\rangle$ now also contains the success of the read of $v_0$, which nothing cancels. ∎

A leaf that has its ports in the clear and logs a symbol of its witness is such a node, provided that it meets (N) with Rel as validity. Its witness then comes out in a single read. Hypothesis (L) alone is not enough, since it lets the witness depend on the challenge $a$. A prover that could choose among witnesses after seeing $a$ might keep its symbol at 0, and leave nothing to read.

### Extracting a whole chain

To extract at every level in one run, we must fill one table after another on the same state. We can do this from the leaf upward, by putting the filters of all the higher levels into the energy. Each Fill then keeps those filters small, and while they are small the next read still works. We need the way down from a node to be determined, as it is in a chain of proofs, where each node has one child.

**Theorem 2 (a whole chain).** Assume (L) and (N), and the following.

- Nodes too have an efficient Ext. On good pairs it gives a valid word $\Omega$ that meets a predicate of $(z_r,c,R,\mathrm{pt},\Omega)$, which can be tested in time $T$.
- The step down, $`(n_j,c_{j-1})`$, is a function of the item of $v_j$.

Put $\nu=2+(d+1)(r\alpha+1)$, and multiply $T_2$ by $d+2$. Let $\mathrm{err}$ be $\eta+\zeta+\mathrm{Hash}(\zeta)$, without the last term of Hash. An extractor of time $T_2(\zeta)$ outputs a path $o$ with $\mathrm{Acc}(o,G)=1$ for the final content $G$ of the cells, a message $m_1$ for each $v_j$, the leaf's witness, and such a word for every node of the path. The slices along the path and the top's body contain these $m_1$. The probability that $\Pi$ holds and the extractor fails is at most

```math
1.03\Lambda^2(\hat{\varepsilon}+2\tau_0)+\frac{1}{2}(d+2)^2\,\mathrm{err}+(d+1)\nu\,\mathrm{Clp}(h_{\mathrm{nm}};4T,T_1).
```

Only the leaf's item keeps its real distribution: $o$ is some accepted path over it, which need not be the named one.

*Proof.* Extend each item and label by all the contents below it, with distinct first points. An item now has a level, though a site still does not. Since the way down is determined, names lead from a site to all these contents in turn, so Lemma 5 holds with $d+1$ games for each Test.

*Reads work while the filters are small.* Put $`\bar{\Pi}_j=\Pi[d'\ge j]`$. Let $`\bar{E}_j`$, $`\bar{E}_j^{\circ}`$ and $`\bar{F}_j`$ be the sums of $E_u^{\uparrow}$, $E_u^{\circ}$ and $`\alpha\sum_iF_{u,i}+F_u^{\circ}`$ over the items of level $j$. A label whose child has level $j-1$ either is a top label or has its owner at level $j$. So $`\bar{\Pi}_{j-1}-\bar{E}_{j-1}=\bar{\Pi}_j-\bar{E}_j^{\circ}`$, and $`\bar{E}_d=\bar{\Pi}_d`$.

The run for a node in Theorem 1 used only operator inequalities and Lemma 6, so it applies to the output of any program. It gives $`\mathbf{E}\langle\bar{\Pi}_j-\bar{E}_j^{\circ}\rangle\le\mathbf{E}\langle\bar{\Pi}_j-\bar{E}_j+\bar{F}_j\rangle+\mathrm{err}`$. Add these over the levels above $j$, and write $`\bar{F}_{>j}=\sum_{j'>j}\bar{F}_{j'}`$:

```math
\mathbf{E}\langle\bar{\Pi}_j-\bar{E}_j\rangle\le\mathbf{E}\langle\bar{F}_{>j}\rangle+(d-j)\,\mathrm{err}.\qquad(\dagger)
```

*The extractor.* For $j=0,1,\ldots$, measure $`\bar{\Pi}_j`$. If it does not hold, measure $o$ and end. Otherwise measure the item of $v_j$, and do the run with the $D_i$ of Section 6 and the energy

```math
H_i=(\check{V}_{<1}-\check{V}_{<i})+\alpha\sum_{i'\ge i}F_{u,i'}+\bar{F}_{>j}.
```

Then test the output of Ext, counting a missing $m_1$ as a failure. An item above level $j$ determines the items and records below it, so $`\bar{F}_{>j}`$ commutes with all these measurements.

*The count.* At each level, the Fills and $`\langle\check{V}_{\ne}\rangle`$ cost at most $\mathrm{err}$. If the test passes, the potential $`\langle\bar{F}_{>j}\rangle`$ is left for the next level. If it fails with no $D_i$, then $`\check{V}_{<r+1}=\check{V}_{\ne}`$, so at the end of that history

```math
1=(1-\bar{E}_j)+(\check{V}_{<1}-\check{V}_{<r+1})+\check{V}_{\ne}.
```

Sum the right side over all the histories that fail the test. The middle term is part of their energy, and the last is already paid. Failing the test is a decidable event, so we may apply (†) to the program that keeps these histories. This bounds the first term by the rest of their energy, plus $`(d-j)\,\mathrm{err}`$.

The potential starts at no more than $`\sum_j\langle\bar{F}_j\rangle`$, so Lemma 5 is needed only once, at the start. It gives the first and last terms of the bound. The levels add $(d+1)(d+2)/2$ times $\mathrm{err}$. Finally, a slice or the top's body passes Check with the record of $v_j$, so its first message either equals the recorded $m_1$ or collides with it. That costs one more $\mathrm{err}$. ∎

A slack of $\delta$ needs $\zeta\approx\delta/d^2$. With the larger $\nu$ and the factor $d+2$, this makes the extractor about $d^4$ times slower than that of Theorem 1, and the programs against $`h_{\mathrm{dg}}`$ and $`h_{\mathrm{tr}}`$ are as slow as it is. Their advantages and the field term are paid about $d/2$ times as often as in Theorem 1, and the term for names about $d$ times as often.

With each step's local data in its word, the theorem extracts a whole computation of polynomial length. Because the path is redrawn, the computation's output must be fixed in advance or tested by Acc itself. A verdict that Acc merely reads from $\mathsf{A}$ will not do, so we get no soundness for an output that the attacker chooses adaptively. In a tree, the way down would have to be part of each site, and $s$ would grow to the number of possible ways.

## 9. An instance, and two refinements

The three lemmas here are proved in Sections 2 to 4 of [the supplement](logged-pcd-quantum-lemmas.md). The first shows that the hypotheses of Theorem 1 can be met by a node large enough to merge nodes like itself, as unbounded depth requires.

**Lemma 8 (an instance).** A three-round variant of Ligero over a field of $2^{\kappa}$ elements, with $k_1$ rows, rate $1/8$ and $k_2$ opened columns, meets Definition 1, (N) and (L) for every hash key and every leaf relation whose circuit fits a slot, with $i^{\circ}=2$, an efficient $`\Omega^{*}`$, and

```math
\varepsilon_1=k_1\ell/|K|,\qquad\varepsilon_2=1/|K|,\qquad\varepsilon_3=(5/8)^{k_2}.
```

Let the hashes have $w$-bit digests and circuits of at most $\gamma(L'+w)$ AND gates on $L'$ bits, and let there be at most $\ell/8$ ports and $w\log_2\ell\le\kappa\ell/8$. If $\ell$ is a power of two with $c(1+\gamma)\kappa k_2\le\ell\le|K|$, for a constant $c$ that depends only on the numbers of slots and of children in a slot, then for some $k_1\le\ell/8$ a node can check bodies of its own size. An efficient Acc tests (A1) to (A5), and honest provers then pass it at every depth.

A node has room for its children because the native values carry the wiring, so Check grows as the square root of the circuit. But the instance is impractical. With two children, a Keccak sponge and round errors of $2^{-128}$ after grinding, [a body takes 2.4 GB](../../code/quantum-proofs/logged-pcd-quantum-bound/ligero_sizes.py), and the verifier's work for one entry of the log exceeds the circuit's $2^{40.5}$ wires. An IOP of FRI type, with later strings and a challenge that selects one word from the list of decodings, should give short bodies. Proving (N) for one is an open problem. The node of [our classical construction](../recursion/merging-cutting-proofs.md) is not an instance: it takes the inner product with a matrix of rank one, and each of its queries quotes part of the previous answer.

Many of the experiment's queries, such as the verifier's, are classical. Such a query leaves its address behind, so we can rewind straight to it, and it costs linearly rather than quadratically.

**Lemma 9 (classical queries).** Give each query a flag and an address register of its own, in which that query and all later operations are diagonal. The query is *classical* if its flag is set, and it then uses this address. Suppose that on $\phi$ at most $q_c$ flags are set and at most $q$ are unset. Then, with other frames, Lemmas 3 to 7, Proposition 1, Corollary 1 and both theorems hold with $\Lambda=2q+\sqrt{q_c+\bar{r}}$.

Each call of Test or Search rewinds a whole run. The *clock* is a register that spreads the state over about $2\sqrt{q}$ checkpoints of the run, so that a call has to rewind only the segment between two of them.

**Lemma 10 (clock).** Let $d\ge 1$ and $`0<\delta\le 1`$, and let $q$ count all queries. Let Acc test (A1) to (A5) itself, and let $T_0$ bound the time of Acc, of validity and of an operation on a cell. Assume that the run splits into $n=\lceil 2\sqrt{q}+\sqrt{\bar{r}}\rceil$ segments of at most $2q/n+1$ queries, and that a segment named by a register runs in time $O(T/n)$. If $`q\ge 1250\,rd^2\cdot 2^{\max b_i/2}/\delta`$, then Theorem 1 holds with $`T_1=\tilde{O}((\sqrt{q}\,T+qT_0)/\sqrt{\delta})`$ and the error

```math
1.07\Lambda^2\hat{\varepsilon}+\delta+\frac{5d}{|K|-1}+(d+1)\,\mathrm{Hash}\Big(\frac{\delta}{4d}\Big).
```

## 10. Numbers and limits

### Two worked examples

To see what the bound costs, we [evaluate it](../../code/quantum-proofs/logged-pcd-quantum-bound/bound_digits.py) for $q=2^{60}$ queries, depth $d=64$ and slack $\delta=1/8$. A proof has $s=2$ slots, grinds 16 bits in round $i^{\circ}$ and 10 in the others, and has $\hat{\varepsilon}=2^{-127}$.

- The *instance* of Lemma 8, with one child in each slot, has $r=3$ rounds, $\ell=2^{25}$ columns, of which it opens 175, and four read sites at a point.
- A *short proof* shows what an IOP of FRI type would give if it met (N). Its parameters are illustrative and fit no proved instance: $r=6$ rounds, $\ell=2^{15}$ columns, of which it opens 32, and six read sites at a point.

We use the constants of the proofs, with each round's own $J$. A call counts as four runs, or as $8(T/n+T_0)$ with the clock, where we take $T_0=T/n$.

| | The instance | A short proof | A short proof, with the clock |
|-|-|-|-|
| Main term of the error | 0.032 | 0.032 | 0.033 |
| $\nu$ and $J$ | 11.25 and 68 | 19.5 and 63 | 24 and 65 |
| One read | $2^{62.0}T$ | $2^{62.2}T$ | $2^{43.3}T$ |
| $T_1$ | $2^{65.3}T$ | $2^{65.5}T$ | $2^{46.0}T$ |
| The extractor | $2^{117.8}T$ | $2^{107.7}T$ | $2^{89.3}T$ |
| The reductions, with up to as much memory | $2^{124.3}T$ | $2^{115.3}T$ | $2^{96.0}T$ |

Of the extractor's $2^{117.8}$, the factor $\Lambda r\ell\delta^{-5/2}$ of Section 1 accounts for $2^{95.1}$, and constants and logarithms for the rest. A whole chain takes $2^{141.7}T$ with these dimensions, or $2^{131.7}T$ for the short proof, by Theorem 2 with $\zeta=\delta/(d+2)^2$.

If the witness is then used against an assumption, such as the secrecy of a key, that assumption has to withstand the extractor. At $T=q$ the extractor takes time $2^{177.8}$ for the instance, and $2^{167.7}$ or $2^{149.3}$ for the short proof. Grover search finds a 256-bit key in about $2^{128}$ evaluations, so at these parameters extraction shows that a witness exists, but not that the attacker knew such a key.

For the instance, the native values of one proof take $2^{48.6}$ field products. So $T=2^{60}$ leaves room for the verifier to rebuild a log of about $2^{11}$ proofs, and for Acc to check a path in $2^{54.6}$ steps. This counts a call of a hash or a field product as one step. A product takes $2^{14.7}$ AND gates by the schoolbook rule, so in gates Acc alone takes about $2^{69}$, more than $T$. The digest lengths below depend only on the number of calls of a hash.

The clock divides the run into about $2^{31}$ segments, and its constants take back $2^{12}$ of that gain. Its figures need $T_0\le 2^{-31}T$, which at $T=q$ allows $2^{29}$ steps for checking a path. It does not help the instance, whose reductions it would slow by a factor of $2^6$.

### How long must the digests be?

The hashes have to withstand the reductions, which at $T=q$ take time $2^{184.3}$ for the instance, and $2^{175.3}$ or $2^{155.9}$ for the short proof. As a yardstick, we use bounds for a random function with $w$-bit outputs, counting one query for each step. For $`h_{\mathrm{dg}}`$ and $`h_{\mathrm{tr}}`$ this is a heuristic, since the relations evaluate them. No relation evaluates $`h_{\mathrm{nm}}`$, so it can be a random function.

Lemma Y of [the page on segments](quantum-ledger-reductions-segments.md) bounds the probability of a collision by about $\frac{4}{3}T^{\prime 3}/2^w$, which is tight up to the constant (see the account by [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360)). It bounds the collapsing advantage by

```math
\big(2(T'+2)^3+68(T''+1)^2\big)/2^w.
```

The games against $`h_{\mathrm{dg}}`$ and $`h_{\mathrm{tr}}`$ spend nearly all their time in the first stage, so their advantage is about twice the cube. In $`(d+1)\,\mathrm{Hash}`$ their coefficients sum to $2^{16.0}$ for the instance and $2^{15.5}$ for the short proof, and each doubling costs one more bit. The games for names have a first stage of only $4T=2^{62}$, so what counts is the square of $T_1$, with a coefficient of $2^{9.5}$ to $2^{10.6}$.

| Digest bits at which | The instance | A short proof | With the clock |
|-|-|-|-|
| the reductions have time to find a collision | 553 | 526 | 468 |
| the terms for $`h_{\mathrm{dg}}`$ and $`h_{\mathrm{tr}}`$ fall to 1 | 570 | 543 | 485 |
| they fall to $\delta$ | 573 | 546 | 488 |
| the term for names falls to $\delta$ | 270 | 271 | 232 |

[Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the advantage against a random function by $1251t^3/2^w$, for $t$ queries in all. That bound would add about 10 bits to the middle rows, and more than 100 to the last. For a sponge on a random permutation whose capacity equals the digest length, Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md) adds about one bit to the middle rows. With that bound, digests and capacity of 576 bits and names of 272 bits, the whole error for the instance is $0.032+0.125+0.024+0.018$, or 0.20.

The table is for Theorem 1. For a whole chain (Theorem 2) with the dimensions of the instance, the programs against $`h_{\mathrm{dg}}`$ and $`h_{\mathrm{tr}}`$ take time $2^{201.7}$, and their coefficients sum to $2^{21.3}$. That bound is vacuous for digests shorter than 628 bits or names of at most 272. Its terms fall to $\delta$ at 631 bits for digests and 276 for names, or at 600 and 277 for the short proof.

These lengths are the price of our slow reductions. By the same yardstick, the attacker's own $2^{60}$ steps find collisions only up to about 180 bits.

With $\hat{\varepsilon}=2^{-127}$, the main term reaches 1 at $q=2^{62.5}$, short of the $2^{64}$ at which [profile P1](../../conventions.md#profiles-p1-and-p2) aims. To keep the error at 0.20 for $q=T=2^{64}$, the instance can take $\hat{\varepsilon}=2^{-135}$, digests and capacity of 600 bits, names of 288 bits and bodies of 3.0 GB. A smaller error is costly too. At $q=T=2^{60}$, let $\hat{\varepsilon}$ shrink in proportion to $\delta$. Then the terms for $`h_{\mathrm{dg}}`$ and $`h_{\mathrm{tr}}`$ fall to $\delta$ at 617 bits for $\delta=2^{-10}$, and at 677 bits for $\delta=2^{-20}$.

### Limits and open problems

**Naming the leaf.** We extract along one path, and both Acc and the rule that names the path must be efficient. For soundness we would like to name a leaf that has no witness, and guessing one multiplies every term by the number of leaves. Here is a sketch of a better rule. Let each leaf encrypt its witness and prove that it did so. Arrange that the experiment can decrypt without rewinding, because it holds a trapdoor or can recover the key from the queries to an oracle that it simulates. Name the first leaf whose ciphertext does not decrypt to a witness. [Our lossy key wrap](../delivery/lossy-key-wrap.md), of 3,008 bytes, is a candidate for carrying the key. [The page on encrypted witnesses](../recursion/registered-escrow-leaves.md) develops the idea for one level of merging, and a tree is open.

**Ports.** Theorem 1 returns the leaf's ports, but does not tie them to anything higher in the tree. The exception is an efficient invariant that is fixed in advance and passed to all the records, since Dn can test it.

**The long challenge.** The cell that holds $a$ may consist of blocks $G(z,1),G(z,2),\ldots$. Hashing $z$ first would need an indifferentiability argument, like Theorem 4 of [Zhandry](https://eprint.iacr.org/2018/276), which our theorems do not include. Nor do they cover a low-rank matrix in place of $a$.

**Tightness.** We conjecture that the main term is tight up to a constant when bad challenges can be recognized, because the success probability of Grover search also grows as $q^2$. [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282) show in this way that the loss of order $q^2$ in the Fiat–Shamir transformation of a three-move proof is optimal, up to a small constant factor. Whether the factor $d+1$ on the hash terms, or the factor $\ell$ in the time, is needed is open.

**A whole ledger.** Ruling out double spends, or bounding the total value, takes the witnesses of several leaves jointly, while the theorems extract one. Also open are adaptive outputs, extraction while the game is still running, the extractor of the final proof, zero knowledge, and simulation extractability, which [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study for proof-carrying data.

## 11. Related work, Lean and tests

**Deep recursion.** [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) (Remark 5.3) explain why nested extractors limit proof-carrying data to constant depth. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that straight-line extraction removes the limit, and analyze, classically, a non-succinct scheme that logs all its oracle queries and answers. Their theorem also covers the signed oracle of [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html), who introduced proof-carrying data. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) prove barriers to incremental proofs from random oracles, under conditions such as zero knowledge, when the state passed on and the verifier are succinct. A log escapes them, since it grows with the steps and its verifier reads all of it. Our split of a proof resembles the split accumulation of [Bünz et al.](https://eprint.iacr.org/2020/1618), whose accumulation verifier sees only the short part of each input. They run that verifier in the circuit, whereas our circuit checks the long part. Against classical attackers, [Chen et al.](https://eprint.iacr.org/2023/587) use an arithmetized oracle that relations may call, and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/2086) reach unbounded depth in the algebraic group model. [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) extract one path, as we do, using rate-1 batch arguments from LWE. They need no oracle and no log, and they fix the depth and the path's indices in the setup.

**One proof.** The compilation of IOPs with Merkle trees and Fiat–Shamir is due to [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). The technique behind Lemma 3 goes back to [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2019/190). When the Merkle trees are built from the oracle, [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) (Theorem 2) lose a factor of order $q^2$ on the round-by-round error, and openings kept in the log need no rewinding. Proposition 1 has a fixed hash instead, a setting that [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) treat classically. [Unruh](https://eprint.iacr.org/2016/508) and [Zhandry](https://eprint.iacr.org/2022/678) construct collapsing hashes. [Cojocaru, Garay and Song](https://eprint.iacr.org/2023/798) bound search with a mixture of classical and quantum queries, the setting of Lemma 9.

**Quantum rewinding.** [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) rewind interactive arguments by estimating the prover's success and repairing its state. For one round, their Theorem 5.1 takes expected time about linear in the number of transcripts. [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) and [Chiesa et al.](https://eprint.iacr.org/2025/947) carry state repair to many rounds, and [Gunn, Ju, Ma and Zhandry](https://eprint.iacr.org/2022/1358) adapt it to an extractor that swaps openings into registers. Our filter regularizes the pseudoinverse of [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543) (Lemma 7.1).

**Quantum algorithms.** The read amplifies the quantum Goldreich–Levin algorithm of [Adcock and Cleve](https://arxiv.org/abs/quant-ph/0108095), in the form given by [Coladangelo, Liu, Liu and Zhandry](https://eprint.iacr.org/2021/946) (Lemma B.12). Search follows [Boyer, Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9605034), and Test follows the effective spectral gaps of [Lee et al.](https://arxiv.org/abs/1011.3020) The clock follows the electric networks of [Belovs](https://arxiv.org/abs/1302.3143) and the interpolated walks of [Krovi et al.](https://arxiv.org/abs/1002.2419)

**In these notes.** A variant of Lemma 6 gives [quantum rewinding for interactive arguments](quantum-kilian-rewinding.md). Other pages give [the same filling for one Fiat–Shamir proof, with a test of order $\sqrt{q}$ runs](table-filling-extraction.md), and analyze [merges that leave openings on chain](keeled-merges-quantum-game.md) against quantum provers.

**Lean.** [The Lean development](../../lean/quantum-proofs/logged-pcd-quantum-bound/README.md) proves the inequalities of Lemmas 1 to 7, 9 and 10. It also proves the bounds of Proposition 1, Corollary 1 and both theorems, including their forms with later strings and classical queries, for explicit extractors, collision finders and games. The initial state is pure, and only the basic form of Theorem 1 takes the mean over keys. The proof format enters through abstract properties. These are derived from a concrete form of Definition 1, except that we match by hand its encoding, later strings, and the additions of Corollary 1 and Theorem 2. A chain of nodes that forward the leaf's body meets all the hypotheses at every depth, with $\hat{\varepsilon}=\max(2^{-t},1/|K|)$ for $t$ opened columns. It meets (L) and (N) for all hashes. At $d=64$, $q\le 2^{60}$, $\hat{\varepsilon}=2^{-127}$ and $\delta=1/8$ its error is at most 0.16 plus the hash terms. These vanish for digests that hold the whole string and names that list all the records below them, and Lean leaves them as parameters for hashes that compress. A variant whose nodes skip the leaf's check accepts a false statement with probability 1.

For Lemma 8, Lean proves Theorem 6.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), the round errors, and (L) and (N) for a system of Ligero types, given that wires which meet the constraints are a witness in a leaf, and hold slices that pass Check in a node. It models neither circuits nor time. So that property of the circuit, the size of the instance, and all our running times rest on the written proofs.

**Tests.** [Simulations on small random provers](../../code/quantum-proofs/logged-pcd-quantum-bound/README.md) found no violation of Lemmas 3, 4, 7 or 9, or of Lemma 6 with $\iota=1$. A program builds the circuit of Lemma 8 at toy dimensions, and confirms the counts behind its sizes.

## Appendix A. Proof of Lemma 2

Fix an eigenvector $\chi$, with eigenvalue $\sigma=\sin^2\theta$. Its plane has unit vectors $\psi_0$ in the kernel of $Y$ and $\psi_1$ in the image, with $`\iota\chi=\cos\theta\,\psi_0+\sin\theta\,\psi_1`$. On this plane Rot has the eigenvalues $\exp(\pm 2\mathrm{i}\theta)$, and $\iota\chi$ has equal weight on the two eigenvectors. For $`\sigma\in\{0,1\}`$ the plane is a line, and the same formulas hold. Preparing given amplitudes on $n$ basis vectors takes $O(n)$ gates, and preparing uniform ones takes polylogarithmically many.

**(a)** Test is phase estimation with a geometric window, which asks whether the phase is 0. Let $\mu\in(0,1)$ solve $(1-\mu)^2=4\mu\tau$, and let $n$ be least with $\mu^n\le\exp(-5)$. Prepare a register in the state proportional to $`\sum_{j<n}\mu^{j/2}|j\rangle`$, apply $\mathrm{Rot}^j$, and accept if the register is still in that state. With $g=\exp(2\mathrm{i}\theta)$, this has probability

```math
\Big|\frac{1-\mu}{1-\mu g}\Big|^2\,\Big|\frac{1-\mu^ng^n}{1-\mu^n}\Big|^2
```

on either eigenvector of Rot. The first factor is $\tau/(\tau+\sigma)$, since $|1-\mu g|^2=(1-\mu)^2+4\mu\sigma$. The second lies between 1 and $`\coth^2(5/2)<1.03`$. Since $`\ln(1/\mu)=2\,\mathrm{arsinh}\sqrt{\tau}`$, the number of calls is $`n-1<2.5/\mathrm{arsinh}\sqrt{\tau}\le 1+3/\sqrt{\tau}`$.

**(b)** Search is Grover's algorithm with a random number of steps, tried $C$ times. Let $n=\lceil\sqrt{2/(C\tau)}\rceil$. In each try, $W$ copies the bit $Y$ to an ancilla and, if it is 0, applies $\mathrm{Rot}^j$, with $j$ uniform over $1,\ldots,n$ in a new register. After a 0 the state is $\psi_0$, and $\mathrm{Rot}^j\psi_0=\cos(2j\theta)\psi_0+\sin(2j\theta)\psi_1$. So Search fails with probability $(1-\sigma)(1-g)^C$, where now

```math
g=\frac{1}{n}\sum_{j=1}^n\sin^2(2j\theta)=\frac{1}{2}+\frac{1}{4n}-\frac{\sin((4n+2)\theta)}{4n\sin 2\theta}.
```

If $n\sin 2\theta\ge 1$, then $g\ge 1/4$, and the failure is at most $(3/4)^C$. Otherwise put $\theta'=\min(\theta,\pi/2-\theta)$ and $\sigma'=\sin^2\theta'$. Then $`2n\theta'<\pi/2`$, so $|\sin 2j\theta|\ge(4j/\pi)\sin\theta'$ and $g\ge n^2\sigma'/2\ge\sigma'/(C\tau)$. Hence $(1-g)^C\le 1/(1+Cg)\le\tau/(\tau+\sigma')$. If $\sigma'=\sigma$, we are done. If $\sigma'=1-\sigma$, the failure is at most $\sigma'\tau/(\tau+\sigma')\le\tau/(\tau+\sigma)$. ∎

## Appendix B. Notation

Other letters are local to a statement or a proof.

| Symbols | Meaning | Section |
|-|-|-|
| $i,r$; $j,d$; $c,s$; $t,q$; $p,\ell$ | round; level; slot; time; position, each with its bound | 2, 5 |
| $z_i,\rho_i,m_i,f,R,o$ | point, challenge, message, string, content, path | 2 |
| $a,i^{\circ},\Omega,y_c$; $M$ | long challenge, its round, word, symbol; the symbol is true | 2, 7 |
| $\beta,u,\lambda$; $`\Pi_{\beta},\Pi_u,\Pi_{\lambda}`$ | site, item, label; the path is accepted and shows it | 4, 7 |
| $`\bar{r},\Lambda,\hat{\varepsilon},s_{\beta}`$ | $r(d+1)$, $2q+\sqrt{\bar{r}}$, slots times round error after grinding, sites at a point | 4 |
| $F,\tilde{F},\tau_0,\alpha$ | filter, its Test, scale of the thresholds, $1+\hat{\varepsilon}/\tau_0$ | 4 |
| $`V_{\omega},V_{<i},V_{\ne}`$; $\check{V}$ | supply, its part within the table, its part that differs from the table; $`\iota^{*}V\iota`$ | 5, 6 |
| $H_i,\nu,\Psi,D_i,J$ | energy, its scale, potential, event paid for, epochs of Fill | 5, 6 |
| $E^{\uparrow},E^{\circ}$ | success of the parent's read, and of a node's own | 8 |
| $\eta,\zeta,\delta$ | error of a read, error of Fill, total slack | 7, 5, 1 |
| $T,T_0,T_1,T_2$ | time of a run, a path check, one effect, all the Fills of a proof | 2, 9, 4, 5 |
