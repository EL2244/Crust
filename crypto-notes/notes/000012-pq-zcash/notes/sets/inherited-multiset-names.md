# Naming multisets with lattice commitments: inheritance, seals and late fingerprints

Tachyon, the proposed next protocol for Zcash, refers to a multiset of thousands of values by one 32-byte Pedersen commitment. Inside its recursive proofs it merges such multisets, splits them, and shows that a value is present or absent ([Chapter 5](../../05-sets.md)). Can a lattice commitment do the same job?

The obstacle is shortness. An Ajtai commitment $As \bmod q$ binds only short vectors $s$, and checking the range of every coefficient is expensive. [A companion page](../recursion/accumulator-only-ranging.md) avoids most of these checks by testing only a random combination of many vectors, and it hashes each commitment down to a 32-byte *name*. But there a malicious prover can give one multiset many names, and the main security proofs rewind the prover and cover only classical attackers. Here we give one construction for each of these two problems, and a third for opening a very large set at many places.

**Inherited names** (Section B). Commit to the list of elements itself, and let every operation only move its entries. If the inputs are correctly encoded and the output is shown to be a rearrangement of them, then the output is correctly encoded too, with no range check on it. A multiset, written as a sorted list, then has exactly one name. We prove this from Module-SIS, SIS and collision resistance, assuming that a witness can be extracted from every step of the recursion (Theorem 2). For a single interactive step and a classical attacker, we also prove the extraction (Theorems 1 and 1′).

**The in/out seal** (Section C). As on the companion page, record operations as hashes, and check a batch of them later at one random point, in a *seal*. This seal opens its new names before the point is drawn and its old names afterward. The security proof hides a second point in the commitment key, which turns each commitment into an encryption of one value. So the proof never rewinds, covers quantum attackers and loses nothing with the depth of the recursion (Theorem 3). It assumes Module-LWE, SIS and a random oracle, and it idealizes the recursive proof system in which the seals run. If that system's round error, its bound on the chance that one try in any round lets a false claim through, is $2^{-128}$, and its error grows with the queries as in Lemma 2, the bound lasts to about $2^{62}$ quantum queries. Names are not unique in this construction.

**Late fingerprints** (Section D). Take a Merkle tree whose hash function is a lattice commitment. Many paths can be checked together by opening one random combination of their nodes at each level. The levels must then be tied together, and sending each path's nodes would undo the saving. We send only a short fingerprint of each node, under a random function drawn after the combination below it is fixed. If validators built the tree and the queried positions are public, this is sound under Module-SIS, against quantum attackers too (Theorem 4). With a random oracle and the parameters of Section E.3, the query terms of the bound last to about $2^{62}$ quantum queries, or $2^{126}$ with two repetitions and longer digests (Theorem 5).

That tree is the one from which [Cini, Malavolta, Nguyen and Wee](https://eprint.iacr.org/2024/281) build polynomial commitments. It also serves in the multi-signatures of [Fleischhacker, Simkin and Zhang](https://eprint.iacr.org/2022/694) and of [Fleischhacker, Herold, Simkin and Zhang](https://eprint.iacr.org/2023/1820), and in the vector commitments of [Tas and Boneh](https://eprint.iacr.org/2023/1830). [Srinivasan et al.](https://eprint.iacr.org/2021/599) and [Wang, Yiu, Zhao and Jiang](https://eprint.iacr.org/2024/027) aggregate the openings of other vector commitments.

## What they cost

We count proving work in *units*. One unit is the cost of one BLAKE3 compression in a circuit, which we take to be 14 kbit of committed data. Section E counts units and bytes from the layouts, with allowances for the recursive verifier's work. It estimates times from prototypes of the main kernels, on one core. A *fast prover* is one that takes 4.4–7.6 µs per hash call.

| Task | Here | For comparison |
|-|-|-|
| A union with up to 8,192 elements under inherited names, inside a step that runs anyway | 296 units, 24–25 ms | at 8,192 elements, 8,200–12,300 units, or 36–93 ms on a fast prover, to rehash both inputs and the output as sorted Merkle trees |
| The same, in a step of its own | 110–123 ms | as above |
| One name in a seal of 100 typical sets | 47 units and 4.0–5.6 ms, and 13 ms to create the name | 30 units and 2.5–4.5 ms in a batch of 224, or 39 units and 3.0–5.2 ms in a batch of 56, and 2.7 ms to create the name, under the companion page's seal, whose proof rewinds |
| One operation or claim on worst-case sets, in a small seal of its own, which is all that Proposition 14 promises | 2,400 units, 0.2–0.3 s | |
| One path to a public position in a tree of $2^{28}$ keys of 128 bits, in a batch of 64, 256 or 1,024 | 13.6, 3.9 or 1.4 kB | 0.70, 0.63 or 0.57 kB in a Merkle multiproof |

Hashes remain strong rivals. A step has room for one union, so inherited names beat rehashing on a fast prover only where the step has other work to do. [Carrying set polynomials through a hash-based proof](row-carry-set-polynomials.md) checks a union for what we compute as 136–206 units and 17–29 ms at the margin, without a fast prover, though also without unique names. To show only that one element is present, a sorted ternary Merkle tree takes 9 hash calls (Section E.1), far fewer units than either of the first two constructions. Late fingerprints give longer proofs than a Merkle multiproof. What they save is hash calls in a large batch, which would matter inside another proof. The theorems do not cover that use, and the margin in time is thin (Section E.3).

We do not prove that any of the three constructions hides its contents. The companion page asks for everything at once: unique names, soundness on any graph of operations and hiding, within 50 units and 2.5 ms per name, between *strangers* who share no secret or session. That remains open.

## A. Notation and tools

Elements are 256-bit strings, and a named multiset has at most $n=2^{13}$ of them. The bracket $[\cdot]$ is 1 if its condition holds and 0 otherwise, and $\Vert\cdot\Vert$ is the Euclidean norm of all coefficients. Other letters are local to their lettered section.

$\mathrm{MSIS}(A,\beta)$ is the task of finding a nonzero integral kernel vector of norm at most $`\beta<q`$, for a uniform matrix $A$ or its normal form $(A\Vert I)$. All the matrices on this page may be a reference string. They may also be expanded from a fixed seed by an oracle that is separate from the hash $H$ and is never called in a circuit. A reduction then sets that oracle's outputs at the seed before any query, which loses nothing, even against quantum attackers.

We use two standard facts about a finite field $K$. First, take a nonzero polynomial, with negative exponents allowed, whose exponents span $D_i$ in variable $i$. It is defined and vanishes at a uniform point with probability at most $\sum D_i/|K|$. For an ordinary polynomial of total degree $D$, the probability is also at most $D/|K|$. Second, in a sumcheck of $\nu$ rounds and degree $D$ for a fixed polynomial, a false sum ends in a true final value with probability at most $D\nu/|K|$.

### Rewinding

Section B reruns a prover in two ways. It changes one challenge until the prover succeeds again, which gives an opening. And it repeats a whole extraction, to see whether the same data come out. In the following standard lemma, $\mathcal{S}$ is the set of challenges on which the prover succeeds, and a key is the extracted data.

**Lemma 1 (line and repeat).** (a) Let $c$ be uniform in a finite set $\mathcal{C}\supseteq\mathcal{S}$. If $c\in\mathcal{S}$, draw other points without replacement until one lies in $\mathcal{S}$. The expected number of draws is at most 1, and the search is entered and fails with probability at most $1/|\mathcal{C}|$.

(b) Let $Z_0,Z_1,\ldots$ be independent, identically distributed trials, each showing nothing or a *key*. If $Z_0$ shows a key, read further trials up to the first $Z_J$ that shows one. The expected cost of these is at most that of one trial, and $Z_0,Z_J$ show the same key with probability at most $`\max_{\varsigma}\Pr[Z_0\text{ shows }\varsigma]`$.

These are proved as Lemmas 3 and 4 of [the companion page](../recursion/accumulator-only-ranging.md).

### Bad challenges from a random oracle

Sections C and D derive their challenges by hashing. Whether a challenge is bad will depend on data that the hash input only points to, such as the contents of a Merkle tree. The next lemma bounds the probability that an attacker ever finds a bad challenge of this kind.

Let $H$ be a random oracle with long outputs. The first $L$ bits of an output are its *digest*, and the rest supply challenges. If a long output is made of blocks $H(x,i)$, they count as one output, and a query to one block costs one query. (In a quantum query, the other blocks are added to registers in uniform superposition, which they leave unchanged.) An input has at most $\mathsf{a}$ typed fields that hold digests, its *pointers*.

A *log* $\mathcal{D}$ is a finite set of entries $(x,H(x))$. We write $\mathcal{D}\downarrow x$ for everything that can be reached from $x$ by following pointers. That is the least set of entries of $\mathcal{D}$ that contains every entry whose digest is a pointer of $x$ or of an input in the set. Let $\mathrm{Bad}(x,\mathcal{E})$ be any family of sets of outputs, independent of $H$, each of mass at most $\varepsilon$. A log is *marked* if two entries share a digest, or some entry $(x,y)$ has $y\in\mathrm{Bad}(x,\mathcal{D}\downarrow x)$.

A quantum attacker has no list of queries. Its place is taken by the database of [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, which simulates $H$ by keeping a superposition of logs.

**Lemma 2 (bad challenges).** Put $\varepsilon'=\varepsilon+(\mathsf{a}+1)Q/2^L$.

(a) The log of $Q$ classical queries is marked with probability at most $Q\varepsilon'$.

(b) The compressed database, measured after $Q$ quantum queries, is marked with probability at most $6Q^2\varepsilon'$.

(c) Suppose that a $Q$-query quantum algorithm wins only when it outputs $\mathsf{k}$ true entries of $H$ such that every log containing them is marked. Then it wins with probability at most $(\sqrt{6Q^2\varepsilon'}+\sqrt{\mathsf{k}/2^L})^2$.

*Proof.* Add an entry $(x,y)$, with $x$ new and $y$ uniform, to a log of fewer than $Q$ entries. Except with probability $(\mathsf{a}+1)Q/2^L$, the digest of $y$ is neither an earlier digest nor a pointer of $x$ or of an earlier input. Then no set $\mathcal{D}\downarrow x'$ changes. So a marked log stays marked, and an unmarked one becomes marked only if $y\in\mathrm{Bad}(x,\mathcal{D}\downarrow x)$. Thus one entry flips the property, in either direction, with probability at most $\varepsilon'$.

Part (a) is now a union bound. Part (b) follows from Lemmas 5.9 and 5.10 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). They bound the probability by $6Q^2$ times the largest probability that a new entry flips the property, over all logs of fewer than $Q$ entries. Both directions count, because a quantum query can also remove or replace an entry. Part (c) adds Zhandry's Lemma 5, as they restate it. ∎

### The length of a random combination

Sections C and D also need to know that a random combination of vectors is rarely much longer than average. This is the standard tail bound for a quadratic form of a subgaussian vector.

**Lemma 3 (quadratic tails).** Let the random vector $r\in\mathbb{R}^N$ satisfy $`\mathbb{E}\,\mathrm{e}^{\langle w,r\rangle}\le\mathrm{e}^{\sigma^2\Vert w\Vert^2/2}`$ for all $w$, and let $M^{\top}M$ have eigenvalues $\lambda_i$. For $\theta\ge 0$, as long as the factors are positive,

```math
\mathbb{E}\,\mathrm{e}^{\theta\Vert Mr\Vert^2}\le\prod(1-2\theta\sigma^2\lambda_i)^{-1/2}.
```

If $\sigma^2\sum\lambda_i\le\mathsf{T}$ and every $\sigma^2\lambda_i\le\mu\mathsf{T}$, then $\Vert Mr\Vert^2\le\mathsf{T}(1+2\sqrt{\mu x}+2\mu x)$ except with probability $\mathrm{e}^{-x}$.

*Proof.* For a standard normal vector $\mathsf{g}$, we have $`\mathrm{e}^{\theta\Vert Mr\Vert^2}=\mathbb{E}_{\mathsf{g}}\mathrm{e}^{\sqrt{2\theta}\langle\mathsf{g},Mr\rangle}`$. Averaging over $r$ and then over $\mathsf{g}$ gives the first claim. Since $-\frac{1}{2}\ln(1-2u)\le u+u^2/(1-2u)$, the logarithm of the product is at most $\theta\mathsf{T}+v\theta^2/(1-c\theta)$, with $v=\mu\mathsf{T}^2$ and $c=2\mu\mathsf{T}$. Apply Markov's inequality at $\theta=\sqrt{x}/(\sqrt{v}+c\sqrt{x})$, where $v\theta^2/(1-c\theta)-\theta(2\sqrt{vx}+cx)=-x$. ∎

## B. Unique names by inheritance

How can one multiset have many names? The companion page commits to the digits of a polynomial that encodes the multiset, and checks only the polynomial. Many digit vectors spell the same polynomial, just as 23 is both $2\cdot 10+3$ and $1\cdot 10+13$. Each has its own commitment, and so its own name. To rule this out directly, we would have to check the range of every digit.

Instead we never compute new digits at all. Take the sorted lists $L=(2,7)$ and $R=(5,9)$, whose union is $O=(2,5,7,9)$. The prover commits to $O$ and to the pattern $\sigma=(1,0,1,0)$, which says which positions came from $L$. The verifier then draws two field elements, $\eta$ and $a$. The first compresses each position to a *fingerprint* $\phi$, the polynomial in $\eta$ whose coefficients are that position's digits. The second weights the positions. Following the pattern, the verifier checks

```math
\phi(O_0)+a\,\phi(O_2)=\phi(L_0)+a\,\phi(L_1),\qquad\phi(O_1)+a^{-1}\phi(O_3)=\phi(R_0)+a^{-1}\phi(R_1).
```

In each equation, every digit on a side has a monomial in $a$ and $\eta$ to itself. So, except with small probability, $O$ holds the digits of $L$ and $R$, one for one. If those were the standard digits, then so are these. The output *inherits* its encoding.

Range checks remain only on smaller things: an element that enters for the first time, a few digits per position to show that a list is sorted or correctly split, and the digits of the name.

### B.1 The underlying fold

Our checks run inside the folding scheme of Section C of [the companion page](../recursion/accumulator-only-ranging.md), and we restate what we use. A *step* of that scheme commits to $k$ vectors, checks conditions on them by sumcheck, and replaces them by one random combination $z$, the *accumulator*. Among the vectors are the digits of the accumulators of two earlier steps, its *children*. So the steps form a tree, and only the accumulator at the root is checked directly, by the *decider*.

**Algebra.** Let $R=\mathbb{Z}[X]/(X^{162}+X^{81}+1)$ and $q=4^{18}-347$, a prime. Both $R_q=R/qR$ and $F=R/2R$ are fields, and $K$ is the field of $q^4$ elements. The matrix $A$ is uniform over $R_q$, with rank 8 and width $n'=2048$. It commits to a *column*, a vector of $n'$ ring elements. We call the ring elements *rows*, and the 162 coefficients of each its *cells*. The multilinear extension of a column is $`\mathrm{ev}_r(s)=\sum_j\mathrm{eq}(r,j)s[j]`$, where $\mathrm{eq}(r,j)=\prod_i(r_ij_i+(1-r_i)(1-j_i))$.

A step folds $k$ columns $s_i$, with commitments $C_i$, in three classes.

- Class $\mathcal{Q}$ is range-checked, either to $`\{-1,0,1,2\}`$ or to bits. A *base-4 digit* is such a cell plus 1.
- Class $\mathcal{B}$ is read modulo 2. Hash circuits live on such parities.
- Class $\mathcal{U}$ has no range check and is read modulo $q$. Our lists live here.

**Openings.** Each column has its own challenge $c_i$, and $z=\sum c_is_i$. An extractor varies one $c_i$ along a *line* of at least $2^{140}$ values, keeping everything else fixed. Two points of a line differ by a unit $\bar{c}$ with $\Vert\bar{c}x\Vert\le 1.6181\Vert\bar{c}\Vert_1\Vert x\Vert$, and $\Vert\bar{c}\Vert_1\le 64$ in class $\mathcal{U}$.

Subtracting two successful runs gives a short preimage of $\bar{c}C_i$, rather than of $C_i$. So an *opening* of $C$ is a pair $(\bar{z},\bar{c})$ with $A\bar{z}=\bar{c}C$ and $`\Vert\bar{z}\Vert_{\infty}\le 1023`$, where $\bar{c}$ is a nonzero difference or 1. Its *view* is the quotient $\bar{z}/\bar{c}$ over $R_q$. Then $C=A\cdot\text{view}$, though the view need not be short. In the first two classes, the opening's *parity* is the same quotient modulo 2.

**Sources.** A list takes two columns of class $\mathcal{U}$. If they are folded in this step, they form a *slot*. If the step only records their commitments $O_j$, for a later step to fold, they form a *pending commitment*. Both are *sources*, and a source is either *live*, with a type, or *dead* and unused.

A pending commitment carries *claims*, which are $K$-affine equations in its cells that are still to be checked. It also has a bit that says whether it is *erasable*, that is, whether it may be dropped unopened. A step takes over a child's source by a *link*, into a slot, or by a *forward*, into a pending commitment. Either one equates all the commitments of the two sources and carries the claims along.

The public output of a step, its *instance*, also holds two lists of pairs (name, type). The *header* lists the names that it offers to its parent. The *import log* lists names taken from outside, which the final verifier recomputes from their lists.

**The relation.** A step packs its own messages, the commitments $C_i,O_j$ and the evaluations $`V_i=\mathrm{ev}_r(s_i)`$, into further columns called *pages*. Let $M$, the *mask*, be a set of pending commitments that stay unopened. A witness of the relation $\mathrm{Acc}[M]$ consists of a vector $z$ with cells in $[-512,511]$, openings of the pages, and openings of the live pending commitments outside $M$ that meet their claims. All these openings, like those of slots, have differences of class $\mathcal{U}$. The witness must satisfy $Az=\sum c_iC_i$, $`\mathrm{ev}_r(z)=\sum c_iV_i`$ and an equation on parities, and give the stated values to a list of $K$-linear functionals of $(C,O,V)$.

**A step.** The children and the statement are fixed first. In *phase 0* the prover commits to the pages of $(C,O)$. It then proves the *base conditions*, which are the ranges, affine constraints, *ties* that equate commitments with affine functions of cells, and a relation $`\mathcal{L}_{\Pi}`$ on parities. That relation includes the hash calls, and has its own protocol with error $`\varepsilon_{\Pi}`$. The conditions are combined under random weights and reduced by sumchecks over $`\{0,1\}^{11}\times\{0,1\}^{14}`$, which end at a point $(r,r')$. The claims about parities have a sumcheck of their own, over $F$. Finally the prover commits to the pages of $V$, receives the $c_i$ and folds.

We need three facts, from Lemma 6 and Theorem 1 of the companion page. Their proofs use only that the functionals and claims are $K$-linear, so we are free to add our own.

- **H1 (binding).** Two openings of one commitment have the same view and, if both have one, the same parity, or else they solve $`\mathrm{MSIS}_{\bullet}(A,2^{27.4})`$. The mark says that the norm is the hexagonal one, $`\Vert x\Vert_{\bullet}^2=\sum(a_j^2-a_ja_{j+81}+a_{j+81}^2)`$ over the pairs of cells of all rows. The Euclidean norm is then below $2^{28}$. On a $\mathcal{Q}$ column whose view is in range, the parity is the view modulo 2.
- **H2 (extraction).** After a successful run, Lemma 1(a) on each $c_i$ gives such a solution, or an opening of every $C_i$. Its view has $`\mathrm{ev}_r=V_i`$, and in the first two classes its parity has the value that the verifier read. Views that meet all base conditions contain a preimage of each name and, with the step's own witness, a witness of $\mathrm{Acc}[M_I]$ for each child $I$. Here $M_I$ holds the live pending commitments of $I$ that are neither linked nor forwarded outside $M$.
- **H3 (errors).** For fixed views, a false tie or constraint survives its reduction to an equation over $K$ with probability at most $342/|K|$. The weights and the range test form a polynomial of degree 26. A false condition on parities survives with probability at most $`\varepsilon_{\Pi}+23/|F|`$.

### B.2 Lists, names and operations

From here on the letters $L,R,O$ name sources, as in the example, and $(C,O)$ still means all the commitments of a step.

#### Encoding a list

Row $j$ of a source's two columns has four half rows of 81 cells. These are the *positions* $t=4j+\kappa$, for $`0\le\kappa<4`$, and each holds one element. The element is cut into 16 *windows* of 16 bits, with window 0 the most significant. Each window is one hexadecimal digit followed by four octal digits. The element's encoding is its 64 octal digits minus 4, its 16 hexadecimal digits minus 8, and a flag $f=1$. An empty position, a *pad*, is all zero.

We write $s(\ell)$ for the encoding of a list $\ell$ of at most $n$ elements, followed by pads, and call a view of this form *exact*. Each of its columns has norm at most $`\sqrt{4096\cdot 2049}<2898`$. The windows can be read back linearly:

```math
w_l=4096\,\mathrm{hex}+\sum_{i<4}8^i\mathrm{oct}_i+35108f
```

is window $l$ of an element, and 0 on a pad. Here $\mathrm{hex}$ and $`\mathrm{oct}_i`$ are that window's cells, which hold the shifted digits, and the constant $35108=8\cdot 4096+4\cdot 585$ undoes the shifts.

For challenges $a,\eta\in K$, the fingerprint of a position $\mathsf{y}$ and the *reading* of a source $L$ are

```math
\phi(\mathsf{y})=\sum_{i\le 80}\eta^i\mathsf{y}_i,\qquad L(a)=\sum_{t<n}a^t\phi(L_t).
```

It matters that the fingerprint reads all 81 cells, since a cell that it skipped could be changed to make a second name. We also put $g_j=a^{-4j}$, a weight for row $j$.

#### Names

A list's type is a pair $(\mathrm{ty},m)$, where $m$ is its size and the *tag* $\mathrm{ty}$ is Seq for any list or Srt for a non-decreasing one.

Let $A'$ be the top five rows of $A$. A name starts from the commitment $C'\in R_q^{10}$ to the two columns under $A'$. That is too long to hash cheaply in a circuit, so we first compress it twice, with uniform matrices $B_2$ over $R_q$ and $B_3$ over $`\mathbb{Z}_q`$. A *preimage* of the name $d$ is an injectively encoded tuple $`(\mathrm{ty},m,\mathsf{w}_0,\mathsf{w}_1,\mathsf{w}_2)`$ in which

- $`\mathsf{w}_0`$ has 18 base-4 digits for each coefficient of $C'$;
- $`\mathsf{w}_1`$ has 36 bits for each coefficient of $`B_2\mathsf{w}_0`$;
- $`\mathsf{w}_2`$ has 36 bits for each entry of $`B_3\mathsf{w}_1`$; and
- $`d=H(\mathrm{pp},\mathrm{ty},m,\mathsf{w}_2)`$.

All the digits lie in range-checked $\mathcal{Q}$ cells. The public parameters $\mathrm{pp}$ fix the ring, the layout, the order, the digit maps and the seeds of the matrices.

One ambiguity is left. Since $q$ is a little below $4^{18}$, a few residues have two digit strings. We call a preimage *canonical* if every digit string has integer value below $q$. The name of a list, $\mathsf{D}(\mathrm{ty},\ell)$, is the one with $C'=A's(\ell)$, $m=|\ell|$ and canonical strings.

To use an existing name, a slot *cites* it, by tying the top five rows of its commitments to a preimage. To *create* a name, it must also show that the preimage is canonical. That takes one linear constraint for each string of digits $d_i$. For base-4 digits,

```math
1024\sum_{i\ge 5}(3-d_i)+676-\sum_{i<5}4^id_i
```

must equal a number given by eight base-4 digits. For bits, $`512\sum_{i\ge 9}(1-d_i)+164-\sum_{i<9}2^id_i`$ must equal one given by seven. Each expression is negative exactly when the string's value is $q$ or more.

#### Operations that keep the order

Each operation is a *relation* between sources, and is checked by *clauses*, equations over $K$ that join the step's sumcheck. The integers $p,m,\mathrm{tot}\le n$ below are in the statement, and $|L|$ is the size in the type of $L$. An element $x$ in a clause is given by 256 bit cells, so its encoding is exact.

In the first three relations, the prover sends the value of each output's reading. This lets an output be a pending commitment, which takes the value as a claim.

- **List** makes a list from explicit elements: $`O(a)=\sum_{t<m}a^t\phi(x_t)`$. The output has tag Seq, or Srt if $m\le 1$.
- **Concat** joins two lists: $O(a)=L(a)+a^{|L|}R(a)$. The output has tag Seq.
- **Cut** splits a list at $p\le|L|$ into lists of sizes $p$ and $|L|-p$. With a later challenge $\nu$, the clause is $`O_1(a)+\nu a^pO_2(a)=\sum_ta^t([t<p]+\nu[t\ge p])\phi(L_t)`$.
- **Mem** shows that $x$ is present, at a position $`p<|L|`$: $\phi(L_p)=\phi(x)$.
- **NonMem** on a sorted list shows the two neighbors of an absent $x$, around $p\le|L|$. Unless $p=0$, it requires $`\phi(L_{p-1})=\phi(x^{-})`$ and $`x^{-}<x`$. Unless $p=|L|$, it requires $\phi(L_p)=\phi(x^{+})$ and $`x<x^{+}`$. The comparisons are part of $`\mathcal{L}_{\Pi}`$.

Each of the remaining relations needs some advice, which the prover puts in a *helper*. This is one fresh $\mathcal{U}$ column per relation, which no later step can address.

**NonMem** on an unsorted list shows that the product of the differences between $x$ and all positions is nonzero. The statement holds $`\lambda,\omega,v\in\mathbb{F}_q`$ with $v\ne 0$. Write $`\phi_{\lambda}`$ for $\phi$ at $\eta=\lambda$, and $`Y_j=\prod_{\kappa}(\phi_{\lambda}(L_{4j+\kappa})-\omega)`$ for the product over row $j$. The running product $`h_j\in\mathbb{F}_q`$ is a linear function of helper row $j$. The clauses are $`\phi_{\lambda}(x)=\omega`$ and

```math
\sum_jg_{j+1}h_jY_j-\sum_jg_jh_j+1=g_{n'}v.
```

#### Routing

Union, difference and partition all say that one list $O$ is an interleaving of two others, $L$ and $R$. Let $\sigma_t=1$ if position $t$ of $O$ goes to $L$, and let its *rank* be $`\mathrm{rk}(t)=\sum_{t'<t}\sigma_{t'}`$. Then position $t$ lands at $\mathrm{rk}(t)$ in $L$, or at $t-\mathrm{rk}(t)$ in $R$. In the example the ranks are $(0,1,1,2)$. To form the reading of $L$ from $O$, we need the weight $a^{\mathrm{rk}(t)}$. If we read $R$ at $1/a$, the same weight serves for it too, up to the public factor $a^{-t}$.

The prover must commit to these powers of $a$ before $a$ is drawn. It does so by committing to monomials. A row of cells with a single 1 at place $i$ is the polynomial $X^i$, and its value at $a$ is a linear function of the cells. This is one-hot addressing, as in the memory checks of [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105). To test that a polynomial $e$ is a monomial or zero, we check $e(X)^2=e(X^2)$ at a random point, a neat test from [Boneh and Chen's](https://eprint.iacr.org/2025/247) LatticeFold+.

Helper row $j$ holds three polynomials $e_0,e_1,e_2$, in 16, 16 and 32 cells, and a fourth, $`\pi_j=\sum_{i<16}\pi_{j,i}X^i`$. An honest prover makes the first three the monomials of the three digits of $\mathrm{rk}(4j)$. It sets $\pi_j=X^i$, where the four bits of $i$ are the values of $\sigma$ on the row. Write $`i_{\kappa}`$ for bit $\kappa$ of $i$, and $`c_{\kappa}(i)=\sum_{\kappa'<\kappa}i_{\kappa'}`$. For $t=4j+\kappa$ we define five quantities.

| Definition | Honest value |
|-|-|
| $`\sigma_t=\sum_i\pi_{j,i}i_{\kappa}`$ | 1 if position $t$ goes to $L$, and otherwise 0 |
| $W_j=e_0(a)e_1(a^{16})e_2(a^{256})$ | $a^{\mathrm{rk}(4j)}$ |
| $`\Pi_j=\sum_i\pi_{j,i}a^{c_4(i)}`$ | $a^{\mathrm{rk}(4j+4)-\mathrm{rk}(4j)}$ |
| $`P_t=\sum_i\pi_{j,i}i_{\kappa}a^{c_{\kappa}(i)}`$ | $\sigma_ta^{\mathrm{rk}(t)-\mathrm{rk}(4j)}$ |
| $`P'_t=\sum_i\pi_{j,i}(1-i_{\kappa})a^{c_{\kappa}(i)-\kappa}`$ | $(1-\sigma_t)a^{\mathrm{rk}(t)-\mathrm{rk}(4j)-\kappa}$ |

For **Route** $(O;L,R)$, the prover sends $v_L=L(a)$, $v_R=R(1/a)$ and a value $u\ne 0$, which should be $a$ to the final rank. With later challenges $y,\mu$, the three clauses are

```math
\sum_jg_j(\pi_j(\eta)^2-\pi_j(\eta^2))=0,
```

```math
\sum_jy^jW_j(y\Pi_j-1)=y^{n'}u-1,
```

```math
\sum_jW_j\sum_{\kappa}(P_t+\mu g_jP'_t)\phi(O_t)=v_L+\mu v_R.
```

The first is the monomial test on every $\pi_j$. The second says that $W_0=1$ and $`W_{j+1}=W_j\Pi_j`$. This fixes the value of every $W_j$, so $e_0,e_1,e_2$ need no test of their own. The third compares the two parts of $O$ with $L$ and $R$.

#### Order

A union must also be sorted. To compare two neighbors, the prover names the first window in which they differ, shows that the windows before it agree, and range-checks the difference in that one window. So we check 16 bits per position rather than 256. [Namboothiry et al.](https://eprint.iacr.org/2026/1260) also prove lexicographic sorting, for database queries.

The prover names the window by a *selector* $`\mathsf{m}_t=\sum_{i=1}^{16}m_{t,i}X^i`$ in the helper. The selector 0 is *state* 0, and $X^i$ is state $i$. A state below 16 points to that window, and state 16 says that the two elements are equal. State 0 also serves before a pad. The range-checked number $`\mathrm{gap}_t`$ is given by eight base-4 digits.

Fix $t$ and drop it from the subscripts. A prime marks position $t+1$, and position $n$ counts as a pad. We take the differences of the windows, with the flags mixed into the first two so that pads must come last:

```math
D_0=w'_0-w_0-2^{16}f'+(2^{16}-1)f,\qquad D_1=w'_1-w_1+2^{17}f,\qquad D_l=w'_l-w_l\quad(2\le l<16).
```

Put $m_0=1-\sum_im_i$ and $`b_l=m_l+\eta^{l+1}\sum_{i>l}m_i`$. Thus $b_l$ is 1 at the selected window, a separate power of $\eta$ at each window before it, and 0 after it. With $\chi_1=1$ and $\chi_i=\eta^2$ for $i\ge 2$, the whole comparison is the vanishing of one polynomial in $\eta$:

```math
\Omega_t=\sum_{l<16}b_lD_l-\sum_{i=1}^{16}m_i(-\eta+2^{17}\chi_i+[i<16])-\mathrm{gap}_t.
```

In state 3, for example, it is $`(D_0+1)\eta+(D_1-2^{17})\eta^2+D_2\eta^3+(D_3-1-\mathrm{gap}_t)`$. On two elements, this vanishes when windows 0 to 2 agree and window 3 rises by $`\mathrm{gap}_t+1`$.

The sumcheck can multiply only cells with the same row index, but the last position of a row has its neighbor in the next. So helper row $j$ holds, beside the selectors of its four positions, a fifth selector $`\mathsf{m}'_j`$, which copies the last one of the previous row. The three clauses of **Order** $(O)$ test the selectors, the copies and the comparisons:

```math
\sum_ta^{-t}(\mathsf{m}_t(\eta)^2-\mathsf{m}_t(\eta^2))=0,\qquad\sum_jg_j(a^4\mathsf{m}'_j-\mathsf{m}_{4j+3})(\eta)=0,\qquad\sum_ta^{-t}\Omega_t=0.
```

In the third, the primed terms of all positions $t=4j+3$ are replaced by

```math
\sum_jag_j\sum_lb_l(\mathsf{m}'_j)D'_l(O_{4j})-a\theta_0.
```

Here $`D'_l`$ is the primed part of $D_l$. The value $`\theta_0\in\mathbb{F}_q`$ is in the statement, and cancels the term of row 0, which has no previous row. In a true statement it is $`D'_0(O_0)`$.

#### Union, difference and partition

- **Union** takes sorted inputs $L,R$ and has output $O$, with tag Srt. It checks Route and Order.
- **Quot**, the difference, takes sorted inputs $O,R$ and has output $L$. It checks Route alone, since a subsequence of a sorted list is sorted. If $L$ is erased, it asserts that $O$ contains $R$.
- **Part** splits an input $O$ by bit $\mathsf{b}$ of one digit $\delta$ of each element, where $\delta$ is the digit's cell plus $4f$ or $8f$. It checks Route with $u=a^{\mathrm{tot}}$, and its outputs have sizes $\mathrm{tot}$ and $|O|-\mathrm{tot}$.

Part must also show that $\sigma$ is the chosen bit. It uses one equation per position, weighted by $a^{-t}$, with two base-4 digits $c,c'$:

| $\mathsf{b}=0$ | $\mathsf{b}=1$ | $\mathsf{b}=2$ | $\mathsf{b}=3$ |
|-|-|-|-|
| $\delta=\sigma+2c+8c'$ | $2\delta=c+4\sigma+8c'$ | $\delta=c+4\sigma+8c'$ | $2\delta=c+4c'+16\sigma$ |

Sizes that we have not given add or subtract, and must stay in $[0,n]$. The outputs of Cut, Quot and Part keep the tag of the large input, and a list tagged Srt may be read as Seq.

#### The step and its rules

The clauses fit into a step of the fold in this order.

1. In phase 0 the prover also commits to the helpers, bits and gaps, and to all outputs under all eight rows of $A$.
2. The verifier draws $a$ and $\eta$, and rejects if $`a\in\{0,1\}`$.
3. The prover sends the values of the readings, and $u$. A value on a slot becomes a constraint, and a value on a pending commitment becomes a claim.
4. The verifier draws $y,\mu,\nu$, and then one fresh weight per clause for the sumcheck.

Each product in a clause is a public weight times some *tables* $\mathsf{t}(j,i)=\psi_i(\text{row }j\text{ of one source or helper})$, and has degree at most 6 in each variable. The maps $\psi_i$ are $K$-linear and are fixed before the weights. When the sumcheck ends at $(r,r')$, the verifier needs each table's *end value* there, which is a linear functional of $`\mathrm{ev}_r`$. The prover sends it with the pages of $V$. For a folded column it joins the listed functionals, and for a pending commitment it joins the claims.

Inheritance works only if every list has a pedigree, and no check is dropped on the way to the root. Six rules see to this.

- **R1.** A child without history is the *base instance*, in which everything is zero, dead or empty. Dead sources are not addressed.
- **R2.** A live slot is linked, cites a name, or is the output of one relation. A live pending commitment is a forward or such an output, never both. The inputs of a relation are slots that are linked or cite a name. Links and forwards keep the type. A forward of a slot is erasable and has no claim.
- **R3.** A pending commitment with an end value is not erasable, and forwards keep the erasable bit. A child's pending commitment that is not erasable must be linked or forwarded. At most $N_h\le 2$ outputs are erasable pending commitments.
- **R4.** A slot cites or creates a pair (name, the slot's own type), and that type is the one in the preimage. A cited pair is in a child's header or enters the import log. A pair in the header is copied from a child, cited or created. Import logs are inherited.
- **R5.** Every column gets a random challenge of its own. The children and the statement precede phase 0.
- **R6.** The verifier computes every public factor of a sumcheck's final check itself, including those that read $B_2$ and $B_3$. Each end value is listed or claimed separately.

### B.3 What the clauses prove

In this section the views are fixed before the challenges, and we ask what each clause forces on them. For $`\sigma\in\{0,1\}^n`$, write $O|\sigma$ for the positions of $O$ with $\sigma_t=1$, in order and followed by zeros. Put $\bar{\sigma}=1-\sigma$ and $|\sigma|=\sum\sigma_t$.

A relation *holds on views* if it meets the following conditions.

- Its clauses without $y,\mu,\nu,u$ are identities in $(a,\eta)$, once each sent value is replaced by the reading of its source.
- In Cut, the same is true of both coefficients in $\nu$.
- In a route, all $\pi_j$ are monomials, $L=O|\sigma$ and $R=O|\bar{\sigma}$. In Part, also $\mathrm{tot}=|\sigma|$.

The *target* of a sent value is what it ought to be. That is the right side of its identity, or in a route $(O|\sigma)(a)$ for $v_L$ and $(O|\bar{\sigma})(1/a)$ for $v_R$. In all these identities the exponents span at most $2n$ in $a$ and 80 in $\eta$.

**Lemma 4 (monomials; Boneh and Chen, Lemma 2.1).** If $`e\in\mathbb{F}_q[X]`$ has $e(X)^2=e(X^2)$, then $e=0$ or $e=X^i$.

*Proof.* Let $cX^i$ be the lowest term. Then $c^2=c$, so $c=1$. If there is a next term $c'X^{i'}$, then $X^{i+i'}$ has coefficient $2c'$ on the left. It has coefficient 0 on the right, because $`2i<i+i'<2i'`$. ∎

**Lemma 5 (route).** Let every $\pi_j$ be 0 or a monomial, and fix $a\ne 0$, $\eta$, $v_L$, $v_R$ and $u\ne 0$. Suppose that some $\pi_j$ is 0, or $u\ne a^{|\sigma|}$, or one of $v_L,v_R$ misses its target. Then the last two clauses of Route both hold with probability at most $(n'+1)/|K|$ over $(y,\mu)$. Conversely, every $\sigma$ has a helper with which the true values pass.

*Proof.* The second clause has degree $n'$ in $y$, so unless it is an identity it holds with probability at most $n'/|K|$. If it is an identity, its coefficients give $W_0=1$, $`W_{j+1}=W_j\Pi_j`$ and $`u=W_{n'-1}\Pi_{n'-1}`$. A zero $\pi_j$ would make $u=0$. So no $\pi_j$ is 0, $W_j=a^{\mathrm{rk}(4j)}$ and $u=a^{|\sigma|}$. It follows that

```math
W_jP_t=\sigma_ta^{\mathrm{rk}(t)},\qquad W_jg_jP'_t=\bar{\sigma}_ta^{-(t-\mathrm{rk}(t))}.
```

These exponents are the places of $t$ in $O|\sigma$ and $O|\bar{\sigma}$. So the left side of the third clause is the first target plus $\mu$ times the second, and a false value passes for at most one $\mu$. The honest helper exists because $\mathrm{rk}(4j)\le 8188$ fits in the three digits of $e_0,e_1,e_2$. ∎

The order test is sound only on positions that are already known to be valid. In a union, the route will supply that.

**Lemma 6 (order).** Let every position of $O$ be an element or 0. The Order identities can be met, for some helper, gaps and $\theta_0$, if and only if $O=s(\ell)$ for a non-decreasing $\ell$.

*Proof.* By Lemma 4, the first clause puts every position in a state $i\in[0,16]$. The second gives $`\mathsf{m}'_0=0`$, $`\mathsf{m}'_{j+1}=\mathsf{m}_{4j+3}`$ and $`\mathsf{m}_{n-1}=0`$. Since $`ag_{j+1}=a^{-(4j+3)}`$, the third then says that $\Omega_t=0$ for all $t$, and its coefficient at $a^1$ says that $`\theta_0=D'_0(O_0)`$. All coefficients of $\Omega_t$ are integers of size below $`2^{19}<q`$, so we can reason over the integers.

In state 0, the condition is $D_0=\mathrm{gap}\in[0,2^{16})$. There are four cases.

| Positions $t$ and $t+1$ | $D_0$ | Passes |
|-|-|-|
| element, element | $`w'_0-w_0-1`$ | if and only if $`w'_0>w_0`$ |
| element, pad | $2^{16}-1-w_0$ | always |
| pad, pad | 0 | always |
| pad, element | $`w'_0-2^{16}`$ | never |

In state $i\ge 1$, the coefficient of $\eta$ gives $D_0=-1$. If $i=1$, the constant term gives $D_1=2^{17}+1+\mathrm{gap}$. Otherwise we get $D_1=2^{17}$ and $D_l=0$ for $`2\le l<i`$, and the gap is $D_i-1$ if $`i<16`$ and 0 if $i=16$. Either way $D_1\ge 2^{17}$, which forces $f=1$. Then $D_0=-1$ forces $f'=1$ and $`w'_0=w_0`$. So both positions are elements. They are equal, or they agree in the windows before $i$ and have $`w'_i>w_i`$.

Conversely, on a sorted list take the first differing window as the state, with 16 for equal elements and 0 before a pad. ∎

**Lemma 7 (the remaining clauses).** (a) For $\delta\in[0,16)$ and a bit $\sigma$, the Part equation is solvable if and only if $\sigma$ is bit $\mathsf{b}$ of $\delta$.

(b) The product identity of NonMem gives $v=\prod_jY_j$. If $L=s(\ell)$ and $x\notin\ell$, at most $`80(n+1)<q`$ values of $\lambda$ make the product 0, so an honest prover can avoid them.

(c) The constraint for creating a name is solvable if and only if the string has value below $q$.

(d) Two different preimages of one name give a collision of $H$, a solution of $\mathrm{MSIS}(B_2,513)$, or a nonzero ternary kernel vector of $B_3$. We call any of these a *name collision*.

*Proof.* (a) Both sides are integers below 32. For $\mathsf{b}=0$, the parity of $\delta$ fixes $\sigma$, and $c+4c'$ covers $[0,8)$. The other three right sides are mixed-radix expansions of the numbers in $[0,32)$, with $\sigma$ at bits 2, 2 and 4.

(b) The coefficients give $h_0=1$, $`h_{j+1}=h_jY_j`$ and $`v=h_{n'-1}Y_{n'-1}`$. Each position contributes a factor that is a nonzero polynomial of degree at most 80 in $\lambda$. The pads share one factor, which the flag makes nonzero.

(c) If the first sum is nonzero, the string's value is below $4^{18}-1024$, and the expression lies in $[677,40612]\subset[0,4^8)$. If that sum is zero, the value is $4^{18}-1024$ plus the low part. This is below $q$ exactly when the low part is at most 676. For bits, argue in the same way with $512-348=164$ and $`13988<4^7`$.

(d) Take the last stage at which the preimages differ. The vector $`\mathsf{w}_0`$ has 29,160 digits, and $`3\sqrt{29160}<513`$. ∎

### B.4 From one step to a tree

A prover for one step *succeeds* if the verifier accepts, and the prover outputs a mask $M$ of erasable pending commitments with a witness of $\mathrm{Acc}[M]$. An extraction is *good* if its views meet all the base conditions and every relation holds on views, apart from the conditions on sources in $M$.

**Theorem 1 (one step).** Consider one interactive step whose children's instances are public.

(a) For every classical prover there are an extractor, which makes $k+1$ expected runs, and a reduction $\mathsf{R}$, which makes $(N_h+2)(k+1)$. The first run succeeds without a good extraction with probability at most

```math
k2^{-140}+\frac{(N_h+1)(2n+80)+n'+177}{q^4}+\frac{23}{2^{162}}+\varepsilon_{\Pi}+\Pr[\mathsf{R}\text{ solves }\mathrm{MSIS}_{\bullet}(A,2^{27.4})].
```

The first three terms sum to less than $2^{-128.3}$ for $k\le 42$.

(b) Let the children's witnesses have $\bar{c}=1$ and canonical digits, and let the inputs be encodings $s(\ell)$ of the stated types, with repeats allowed. If the statement is true and its outputs have size at most $n$, the verifier accepts the honest prover unless $`a\in\{0,1\}`$. The output witness is valid whenever $z$ is in range.

*Proof.* (a) Section B.3 needs views that are fixed before the challenges, but we extract them only at the end of a run. So we show that a second extraction, under fresh challenges, must return the same views or solve Module-SIS.

Fix $A$ and the prover's randomness, and hence phase 0. A *trial* runs the step from there and opens all columns by H2. It takes $k+1$ expected runs, and the search for openings fails with probability at most $k2^{-140}$. Consider a trial that succeeds, opens all columns and finds no solution. If its extraction is not good, it falls into one of the following classes, each of which has a key in the sense of Lemma 1(b).

- It has class 0 if a base condition fails, or a condition that involves no erasable output fails, or the value sent for an erasable output misses its target. The key consists of $(C,O)$, the views and parities of the $k$ folded columns, and the views of the outputs that are not erasable. Those outputs lie outside $M$, so they are opened. All these commitments are among $(C,O)$, and so are fixed in phase 0. The $k$ folded columns include the children's pages but not the step's own, which its parent folds. Of those, the pages of $(C,O)$ enter the key through the values that they hold, while the pages of $V$ come later and are not part of it.
- Otherwise it has class $i$, for $1\le i\le N_h$, if erasable output $i$ is the first one outside $M$ whose condition fails. The key also holds that output's view.

The reduction $\mathsf{R}$ makes one trial, and repeats until the same class returns. Two different keys give a solution, by H1 applied to a page or a commitment. By Lemma 1(b), it remains to bound the probability of each class with a fixed key.

*Class 0.* By H2 and the output witness, all end values, and all values sent for pending commitments that are not erasable, are true for the key. So the sumcheck ends in a true value. We show that, except with small probability, it starts from a false equation. If the key has a false range, tie, fixed constraint or condition on parities, H3 applies, at a cost of at most $342/|K|$ before the weights.

Otherwise, if the key has a false condition, take the first, putting the monomial tests ahead of the rest. Unless that condition is a zero $\pi_j$, it gives a nonzero polynomial in $(a,\eta)$. This is a false identity (which by Lemma 4 includes the first clause of Route), or the difference of a reading and its target, or $a^{\mathrm{tot}}-a^{|\sigma|}$. Its value is nonzero except with probability $(2n+80)/|K|$. So one of five things happens: a clause is false, the constraint for a value on a slot is false, some $\pi_j=0$, a value misses its target, or $u\ne a^{|\sigma|}$.

The first two are false equations already. If the key has no false condition and all values on slots are true, then class 0 means that a value misses its target, which is the fourth case. In the last three cases, the first affected relation is determined before $y,\mu,\nu$ are drawn. One of its clauses is then false except with probability $(n'+1)/|K|$, by Lemma 5 or by linearity in $\nu$. The weights add $26/|K|$, and the sumcheck $6\cdot 25/|K|$. The key decides which case we are in, and $`342<2n`$. So the terms over $K$ come to at most $(2n+80+n'+177)/|K|$.

*Class $i$.* The sent value equals its target. By the output witness, it also equals the reading of the fixed view. So a fixed nonzero polynomial vanishes at $(a,\eta)$, which has probability at most $(2n+80)/|K|$.

(b) The underlying fold is complete, and Lemmas 5 to 7 supply the helpers and digits. For Union, take $\sigma$ from merging the two lists, with $\sigma=0$ on pads. For Quot, a sorted sub-multiset of a sorted list is a subsequence of it. ∎

The term $(2n+80)/q^4\approx 2^{-130}$ is nearly tight. The number 7995 divides $q^4-1$. So a prover who adds 1 to a cell, and subtracts 1 from the same cell 7995 positions later, leaves the reading unchanged whenever $a^{7995}=1$. That has probability about $2^{-131}$.

If $z$ falls out of range, the prover must retry with new folding challenges. The number of retries depends on the contents of the lists, and we have no bound on it.

#### Inheritance

Nothing in Theorem 1(a) needed a list to be exact, and it does not say that any list is. Its views are arbitrary vectors modulo $q$ that satisfy some identities. Exactness comes from the bottom of the tree and travels upward.

In a recursive proof the children's instances are hidden and their challenges are hashed in a circuit, which Theorem 1 does not cover. So, as is usual for recursion ([Chapter 7](../../07-recursion.md)), we assume the extraction. An *extracted tree* is a tree of accepted steps that obey the six rules, unrolled if a step is used twice, together with

- a witness of $\mathrm{Acc}[M]$ at the root, for a mask $M$ of erasable commitments;
- a good extraction at each step, whose witnesses by H2 are the ones used for its children; and
- for each pair in the root's import log, a list $\ell$ of that type whose name $\mathsf{D}(\mathrm{ty},\ell)$ is the one in the pair.

Each source and header pair *derives* a list, the one that it ought to hold. An imported pair derives its list. Links, forwards, citations and creations pass a list on unchanged. An output derives the result of its operation on the derived inputs, on $p,\delta,\mathsf{b}$ and on the extracted elements $x$. For Union and Quot this is the sorted sum or difference, and Part keeps the order. A source is *open* if it is a live slot, or a live pending commitment outside its step's mask.

**Theorem 2 (inheritance).** From an extracted tree one can compute a solution of $\mathrm{MSIS}(A',2^{19.77})$ or a name collision, or else all of the following hold.

- Every open source has view $s(\ell)$ for the list $\ell$ that it derives, and its type is true.
- Every Mem, NonMem and containment is true.
- Every name that is created, cited or in a header is $\mathsf{D}(\mathrm{ty},\ell)$ for the list that it derives.

Two of these names with the same tag are then equal if and only if their lists are. So a multiset has one Srt name, and a list has one Seq name.

*Proof.* Compare all preimages of equal names, including the canonical preimages of the derived lists. By Lemma 7(d), we may assume that they agree. By R3 and induction from the root, all masks hold only erasable commitments. We now use induction on the height of a step.

*Inputs are exact.* A linked slot, or an open forward, has the type and the commitments $C=As(\ell)$ of an open source in a child. A cited pair lies in a lower header, or is imported and so reaches the root's log. Either way its name is $\mathsf{D}(\mathrm{ty},\ell)$, and the cited $C'$ is $A's(\ell)$. In all cases, an opening $(\bar{z},\bar{c})$ of one column and the matching column $s$ of $s(\ell)$ satisfy $A'(\bar{z}-\bar{c}s)=0$, and

```math
\Vert\bar{z}-\bar{c}s\Vert\le 1023\cdot 576+1.6181\cdot 64\cdot 2898<2^{19.77}.
```

So either we have a solution, or the view is $s$.

*Outputs are exact.* Comparing the coefficients of $a^t\eta^i$ in an identity equates positions cell for cell. List copies exact elements, and Cut copies positions. In Concat, $L_t=0$ for $t\ge|L|$, so nothing overlaps.

In Union, the clauses read tables of $O$. So it is a slot, or a pending commitment with an end value, which R3 keeps out of every mask. Either way it is open. Each of its positions is one of $L$ or $R$, and each element of those occurs once. Lemma 6 then shows that $O$ is the sorted sum. In Quot and Part, both $O|\sigma$ and $O|\bar{\sigma}$ are subsequences of the elements of $O$ followed by pads, and are sorted if $O$ is. The equation $R=O|\bar{\sigma}$ gives containment even if $L$ is erased. In Part, Lemma 7(a) fixes $\sigma$ and makes it 0 on pads, so the sizes are true.

*Queries are true.* In Mem, the flag makes $L_p$ an element. In NonMem on a sorted list, the two neighbors exclude $x$. On an unsorted list, $x\in\ell$ would give $v=0$ by Lemma 7(b).

*Names are unique.* At a creation $C'=A's(\ell)$, and Lemma 7(c) leaves one digit string at each stage, so the name is $\mathsf{D}(\mathrm{ty},\ell)$. Equal lists therefore have equal names. Conversely, equal names give $A'(s(\ell)-s(\ell'))=0$, where each column of the difference has norm below $2^{13}$. ∎

The proof compares an opening only with an exact encoding, never with a second opening. That is why the norm is $2^{19.77}$, far below that of H1, and why a name can use five of the eight rows of $A$.

Both the assumed extraction and the reduction of Theorem 2 have the size of the unrolled tree, which can far exceed the number of steps that were proved. A chain of $h$ steps, each of which takes the one before it as both children, unrolls to $2^h-1$ steps.

A Seq name depends on the order of the list. It is a function of a step's inputs only if the circuit fixes the choices $p,\delta,\mathsf{b}$.

#### Deferring the matrices

Rule R6 makes the verifier evaluate $B_2$ and $B_3$, which have about 426,000 entries. That is too much for a verifier that runs in a circuit, so the recursive step whose costs we give in Section E leaves this work to the decider.

In each of the fields $K$ and $F$, collect the fixed public data to be deferred in one table $\mathsf{B}$ on $`\{0,1\}^{25}`$, with multilinear extension $\tilde{\mathsf{B}}$. A *deferred claim* says that $\langle\Lambda,\mathsf{B}\rangle=\mathsf{v}$, for weights $\Lambda$ that are computed from an instance. The prover sends a value $\mathsf{v}$ for what its own final check reads from the table, and a value $\mathsf{v}'$ into which its children's deferred claims are merged. In general these enter a final check as $`\mathsf{v}\,\mathsf{b}+\mathsf{v}'\mathsf{b}'`$, for known $\mathsf{b},\mathsf{b}'$.

It is tempting to pass on only a combination $\mathsf{v}+\mathsf{w}\mathsf{v}'$, but if $\mathsf{w}$ is known before the values, this makes our step forgeable. The pair $(\mathsf{v}-\mathsf{w}e,\mathsf{v}'+e)$ has the same combination and moves the check by $e(\mathsf{b}'-\mathsf{wb})$, so any false clause can be made to pass. The same shift works inside $\mathsf{v}$, if it combines two deferred factors under an early weight. The following rule avoids both. It takes the place of R6, applies in both fields, and is the form for our step of the rule in Section C.5 of the companion page.

**R7.** (i) The terms of a final check that read the table are linear in it. They sum to $\langle\Lambda,\mathsf{B}\rangle$, where $\Lambda$ is computed from the challenges, points and end values that the instance records. The prover sends one value $\mathsf{v}$ for this whole sum, so that $\mathsf{b}=1$. The verifier computes all other public factors itself, and each end value is listed or claimed separately.

(ii) The children's claims $`\langle\Lambda_i,\mathsf{B}\rangle=\mathsf{v}_i`$, two for each child, are added under independent weights $\omega_i$, drawn together with the weights of the step's own sumcheck in that field. Only for a child without history, the base instance of R1, are $\Lambda_i$ and $`\mathsf{v}_i`$ set to 0. A sumcheck of degree 2 reduces the sum to a point $\rho'$. It runs alone, or it is added to the step's own sumcheck under one more weight, drawn at the same time. (Over $F$ that sumcheck has only 11 variables. Its summand is then multiplied by $\mathrm{eq}(0,\cdot)$ in the other 14, and its end point is read from the first 11 coordinates of $\rho'$.) The prover sends $\mathsf{v}'$ for $\tilde{\mathsf{B}}(\rho')$, and the verifier computes $`\mathsf{b}'=\sum\omega_i\tilde{\Lambda}_i(\rho')`$ from the children's instances, times the added weight if there is one.

(iii) Both values are sent before the folding challenges. The claims $\langle\Lambda,\mathsf{B}\rangle=\mathsf{v}$ and $\tilde{\mathsf{B}}(\rho')=\mathsf{v}'$ are separate conditions of $\mathrm{Acc}[M]$, for every mask $M$. The instance records both, and at the root the decider checks them against the table. Deferred claims are added together only as in (ii), under weights drawn after their values.

**Theorem 1′ (one step, with deferred matrices).** Replace R6 by R7, and count the children's deferred claims among the base conditions. Then Theorem 1 holds with $52/q^4+52/2^{162}$ added to the bound in (a). The terms that summed to less than $2^{-128.3}$ still do.

*Proof.* The values $\mathsf{v},\mathsf{v}'$ precede the $c_i$, so the columns are opened as before. A child's deferred claim is true or false by its public instance alone. So a good extraction still gives a witness for each child, and the classes, keys and reduction are unchanged. Class $i\ge 1$ does not involve a final check.

Take class 0 with a fixed key. In a successful run the end values are true, as before, and the output witness makes $\mathsf{v}$ and $\mathsf{v}'$ true. So each sumcheck ends in the true value of the polynomial that it sums, which is fixed by the key, the table and the challenges drawn before its rounds.

Suppose first that the merge runs alone. If the children's claims are true, the step's own final checks are those of R6, and the earlier argument applies. If one is false, the weighted sum is false except with probability $1/|K|$, since the children precede the $\omega_i$. Then 25 rounds of degree 2 add $50/|K|$. The same holds over $F$.

Now suppose that the merge is added to the step's own sumcheck. The true sum minus the claimed sum is the step's own difference plus the new weight times $`\sum\omega_i(\langle\Lambda_i,\mathsf{B}\rangle-\mathsf{v}_i)`$. Both parts are fixed as polynomials in the weights before these are drawn, and the whole is nonzero if either part is. Over $K$ its degree is still at most 26, and the rounds have been counted. Over $F$ it rises from 1 to 2, and the rounds, of degree 2, go from 11 to at most 25, which adds at most $29/|F|$.

For (b), the honest values make both claims true. ∎

Theorem 2 and Proposition 8 use only good extractions, so they hold under either rule.

### B.5 One evidence root per epoch

Here is a use for unique names. In Tachyon, validators forget old nullifiers, the values that mark notes as spent. A spend instead proves absence from each older *epoch*, a fixed run of blocks, using [evidence that anyone can build](../../goals.md#r24). Suppose that the evidence is a tree that sorts the epoch's values into named lists by fixed bits of each value, like the prefix trees of [Dahlberg, Pulls and Peeters](https://eprint.iacr.org/2016/683) and of [Petkus](https://eprint.iacr.org/2024/1259). We call its root the *evidence root*.

A party that records a root without rebuilding the tree would like every builder to arrive at the same one. Unique names for the leaves are not enough, since a builder could still choose other bits, another depth or another order, or leave values out. The following rules remove those choices.

Let the *anchor*, the digest of the ledger's history, be a hash chain. Under distinct tags, each link absorbs either an epoch boundary with its epoch number, or the name of the values of one *stamp* (a proof with the values that it covers). Validators have recomputed these names. The parameters $\mathrm{pp}$ fix a leaf capacity $\mathrm{cap}\le n$, a greatest depth $J$, and a bit position for each level.

The builder works on *parcels*. A parcel stands for all the values, in one range of the ledger, that have a given prefix. It consists of an epoch, the first and last anchors of the range, a level $j$, a $j$-bit prefix and a Seq list. At depth $J$ one list may not be enough, so a parcel also has an *overflow chain*, a counted hash chain of the names of full lists. Only these steps are allowed.

- **Ingest** makes a parcel with $j=0$ from one stamp's link of the anchor, and cites the stamp's name.
- **Empty** makes a parcel with $j=0$, equal anchors and the empty list.
- **Join** applies Concat to two parcels of equal epoch and prefix whose ranges meet.
- **Split**, for $`j<J`$, applies Part on the bit of level $j$. It keeps the epoch and range, and extends the prefix by the side taken.
- **Spill** has the conditions of Join, with $j=J$ and lists that total more than $n$. It cuts the right list at $n-|L|$ and concatenates the first piece to the left list $L$. It creates the name of this full list, appends the name to the overflow chain, and keeps the rest as the parcel's list.
- **Store** proves the two boundary links, with the epoch number, on either side of the range. The *opening anchor* is the output of the first link, and the *closing anchor* is the output of the second.

Ingest and Empty start with an empty overflow chain. Join and Spill keep the left parcel's chain, and require the right one to be empty. All created names have tag Seq.

Stored parcels become the tree. Let $m$ be the total number of values, and $\mathrm{hdr}=(\mathrm{pp},\text{epoch},\text{opening and closing anchors},j,\text{prefix},m)$. If $m\le\mathrm{cap}$ or $j=J$, a stored parcel with created name $d$ gives the leaf $H(\mathrm{leaf},\mathrm{hdr},\text{overflow chain},d)$. Roots $\varrho_0,\varrho_1$ for the two extensions of a prefix give $H(\mathrm{node},\mathrm{hdr},\varrho_0,\varrho_1)$, provided that they have equal epochs and anchors, $m=m_0+m_1>\mathrm{cap}$ and $`j<J`$.

**Proposition 8 (a unique evidence root).** Assume the conclusion of Theorem 2, with the stamp names on chain as the import log, and no collision of $H$. Assume also that the fields and hashes of parcels are checked exactly, that a parcel's list is an open source, and that the stages of Spill are tagged and feed only each other. If the closing anchor is on chain, then an accepted root with $j=0$ is a function of $\mathrm{pp}$, the epoch and the ledger. If each stamp has at most $n$ elements, such a root can be proved, up to the fold's retries on range.

*Proof.* The Ingest steps below a stored parcel form a hash chain from the opening boundary to the closing one. Unroll it from the closing anchor, which is on chain. Without a collision, each link is the true one. The last is then the boundary that closes the epoch, and the first is the one that opens it. So the names are all those of the epoch's stamps, in order.

Filtering by a bit commutes with concatenation. So by induction, a parcel's overflow lists and its own list concatenate to the values in its range that have its prefix, in the ledger's order, and $m$ is exact. Overflow lists have exactly $n$ elements, and Spill leaves a nonempty rest of at most $n$, so $m$ determines where the lists are cut. Going down from the root, $(m,j)$ decides between a leaf and an inner node. A leaf's names are given by $\mathsf{D}$, and both children of an inner node are forced.

To build the tree, split every ingested parcel down to the prefixes of the leaves, and then join or spill from the left. ∎

That order takes about two steps for each pair of a stamp and a leaf. For an epoch of 4,096 stamps of $n$ random values, with $\mathrm{cap}=n$, there are about 6,100 leaves and $5\cdot 10^7$ steps, or over two months of one core at 110–123 ms a step (Section E.1). Joining neighbors between levels, so that parcels stay half full, takes about $2^{14}$ steps a level and $2\cdot 10^5$ in all, or about seven hours. In either order, the unrolled tree of Theorem 2 has an Ingest for every pair of a stamp and a leaf.

Because the bits are fixed and public, a payer can crowd a known value in our tree. At $\mathrm{cap}=n$, pushing it to depth $j\le J$ takes $2^{13}$ values that share its first $j-1$ bits, which costs $2^{13}$ fees and $2^{12+j}$ hashes. The hashes become $2^{13+(j-1)/2}$ quantum queries, or are not needed at all if values can be chosen freely. At depth $J$, each further $2^{13}$ fees add one list to a proof of absence at that leaf.

## C. The in/out seal

The second construction gives up unique names, and gains a proof that never rewinds. Like Tachyon, it encodes a multiset as a polynomial with one linear factor per element. A union is then a product, a difference is a quotient, and membership is an evaluation. The construction runs inside a recursive proof system, which we call the *outer proof system*.

To take a union, the prover just hashes a node that points to the two operands. Such nodes form a *history*, which reaches down to single elements and to lists on the ledger. The history therefore fixes the true polynomial of every node. A claim, such as that some element is absent from a node, is logged as a *record* in a hash tree called a *bag*. From time to time a *seal* checks a batch of records. It also gives names to some nodes, so that later seals can start from there.

Suppose that two old names stand for $g_1$ and $g_2$, and a new name should stand for $g_1g_2$. The natural test is to evaluate all three at a random point $\zeta$. To share the cost among many names, a seal opens just two random combinations of commitments, one on each side of $\zeta$.

1. *Out.* The prover opens a random combination of the new commitments. This fixes one polynomial before $\zeta$ is known.
2. The point $\zeta$ is drawn, and the prover states the values of the old polynomials there. Running the history on these numbers gives the values that the new polynomials should have. Their combination is compared with the polynomial just opened.
3. *In.* The prover opens a random combination of the old commitments. Its challenges are drawn after the stated values, so it checks them all at once.

Suppose that the in opening is the true combination of the old polynomials. Then, except with small probability, the stated values are true, and so the out opening is the true combination of the new ones. The difficulty lies between seals. Why should a commitment that passed as part of one combination open truthfully as part of another? Nobody has seen an opening of it alone, and the usual way to get one is to rewind the prover.

We change the key instead. In the security proof, the bottom rows of the commitment matrix become Module-LWE encryptions of the powers $1,x_0,x_0^2,\ldots$ of a secret point. The attacker cannot notice. But a commitment to a polynomial is now an encryption of its value at $x_0$, and the proof can decrypt it. Having the right value at $x_0$ is a property of the commitment itself, true or false before any challenge is drawn, and we can count the challenges that miss a false one. One point is enough, because a false opening differs from the true polynomial at nearly every point, and the attacker does not know which point we watch.

Keys that secretly bind one chosen fact are the tool behind the somewhere statistically sound arguments of [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788). [Lipmaa](https://eprint.iacr.org/2023/1416) and [Guan and Yogev](https://eprint.iacr.org/2025/2328) use commitments that bind a function of the message in this way. On the depth of recursion, [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) give bounds from extractors that never rewind, and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) ask when arbitrary depth is secure.

### C.1 Algebra, names and the planted key

#### Sizes in the ring

Let $d=64$ and $R=\mathbb{Z}[X]/(X^d+1)$, with fraction field $K$. An element of $K$ has a complex value at each of $d/2$ *places* $\mathrm{v}$, the roots of $X^d+1$ up to conjugation. For a vector or matrix $x$ over $K$, write $`|x_{\mathrm{v}}|`$ for its Frobenius norm at $\mathrm{v}$. Then $`\Vert x\Vert^2=\mathrm{mean}_{\mathrm{v}}|x_{\mathrm{v}}|^2`$. We also use the geometric mean

```math
\mathrm{GM}(x)=\Bigl(\prod_{\mathrm{v}}|x_{\mathrm{v}}|\Bigr)^{2/d}\le\mathrm{mean}_{\mathrm{v}}|x_{\mathrm{v}}|.
```

It behaves better than the Euclidean norm under multiplication: by Cauchy–Schwarz, $\mathrm{GM}(rx+r'x')\le\Vert r\Vert\Vert x\Vert+\Vert r'\Vert\Vert x'\Vert$ for scalars $r,r'$, with no expansion factor.

We write $\mathrm{op}(x)$ for the largest spectral norm of $x$ over the places. The denominator of $x$ is the ideal $`\mathrm{den}\,x=\{r\in R:rx\text{ integral}\}`$. An ideal has norm $\mathrm{N}I=|R/I|$, and for a principal ideal $\mathrm{N}(r)=\mathrm{GM}(r)^d\le\Vert r\Vert^d$.

#### A large field inside the ring

The polynomials need coefficients of over 256 bits, while the commitment needs small cells. Put $g=X^2-332$. Modulo $g$, the element $X^2$ is the number 332, so the 64 cells of a ring element spell two numbers of 32 digits in base 332. These numbers live modulo $p=332^{32}+1$, which is prime. Precisely, $`\mathbb{S}=R/gR=\mathbb{F}_p[X]/(g)`$, and we write $\mathrm{rd}$ for reduction to $\mathbb{S}$. Modulo $p$, the number 332 has order 64, which divides $(p-1)/2$, so it is a square. Hence $`\mathbb{S}\cong\mathbb{F}_p^2`$ has two *components*, which correspond to two prime ideals of norm $p$.

The challenges of the out opening come from the set $\mathcal{C}$ of the $2^{133.28}$ ring elements with 30 coefficients $\pm 1$, 13 coefficients $\pm 2$ and the rest 0. They have Euclidean norm $\mathsf{c}=\sqrt{82}$. A nonzero difference $\bar{c}$ of two challenges has $`\mathrm{N}(\bar{c})\le 328^{32}<p`$, so it is prime to $g$ and is a unit of $\mathbb{S}$.

Let $\iota$ map elements injectively into $`\mathbb{F}_p^{*}`$. The polynomial of a multiset $S$ is

```math
g_S=\prod_{x\in S}(1-\iota(x)Y).
```

A false quotient in a history is a rational function, so we work in $`\mathbb{F}_p(Y)`$. To match the ring, we pack coefficients in pairs. Each $`h\in\mathbb{F}_p(Y)`$ is uniquely $h_0(Y^2)+Yh_1(Y^2)$, and we put $\hat{h}=h_0(W)+Xh_1(W)$ in $`\mathbb{S}(W)=\mathbb{S}\otimes\mathbb{F}_p(W)`$. For $\zeta\ne 0$, the two values $h(\pm\zeta)$ determine $\hat{h}(\zeta^2)$, and conversely.

Let $m=n/2$ and $`\mathcal{P}=\mathbb{S}[W]_{<m}`$. Then $\hat{h}\in\mathcal{P}$ exactly when $h$ is a polynomial of degree below $n$. A vector $z\in R^m$ stands for $`\mathrm{rd}\,z=\sum W^i\mathrm{rd}(z_i)\in\mathcal{P}`$. Digits in base 332 give each $\hat{h}\in\mathcal{P}$ a canonical vector $s$, with $`\mathrm{rd}\,s=\hat{h}`$ and cells of size at most 166.

#### Commitments and names

We commit in two levels. The first commits to $s$ under a matrix $A$ modulo $q$, and drops the low bits. The second commits to the centered base-16 digits of what is left, under a matrix $A'$ modulo $q'$, and again drops the low bits to give $C'$. Both matrices are uniform and independent of $H$. We divide each into its *top* rows, marked $\top$, and $t=4$ *bottom* rows, marked $\bot$.

Let $\Gamma$ be the integer matrix that recomposes the high bits from their digits. A *two-level opening* of $U'$, or just an *opening*, is an integral tuple $(z,\lambda,\mathsf{t},\lambda')$ with

```math
Az=\Gamma\mathsf{t}+\lambda\bmod q,\qquad A'\mathsf{t}=U'+\lambda'\bmod q'.
```

In the canonical opening, $z=s$ and $U'=C'$, and $\lambda,\lambda'$ are the centered low bits. The equations are linear, so a combination of openings opens the same combination of commitments.

The out and in openings each have six bounds on their norms: $`B_z,B_{\lambda}^{\top},B_{\lambda}^{\bot},B_{\mathsf{t}},B_{\lambda'}^{\top},B_{\lambda'}^{\bot}`$. We require that canonical openings lie within twice the out bounds.

The name of a commitment is $`\mathsf{d}=H(\mathrm{id}_{\mathrm{key}},\mathsf{w})`$, where $`\mathrm{id}_{\mathrm{key}}`$ identifies the key. As in Section B, $\mathsf{w}$ ends a chain of range-checked digit strings that starts at $C'$ and is compressed by uniform SIS matrices. As in Lemma 7(d), two preimages with different $C'$ give a hash collision or a SIS solution. We write $`\mathrm{Adv}_{\mathrm{SIS}}`$ for the advantage against SIS, summed over the stages. Since $g_S$ always has constant term 1, we commit only to the rest: $\mathsf{D}(S)$ is the canonical name of $(g_S-1)/Y$.

#### The planted key

This key appears only in the proof. Take a point $`x_0\in\mathbb{F}_p`$ and a vector $\omega\in\mathbb{S}^t$. A value $\delta\in\mathbb{S}$ is encoded as $\delta\omega/g$ modulo $R^t$, much as [Regev](https://doi.org/10.1145/1060590.1060603)'s encryption encodes a bit as a multiple of $1/2$. For Module-LWE secrets $S_0,S'$ and errors $E,E'$, set

```math
A_{\bot}=S_0A_{\top}+E+\lfloor q\,\omega\,(x_0^i)_{i<m}/g\rceil,\qquad A'_{\bot}=S'A'_{\top}+E'+\lfloor(q'/q)(-S_0\Vert I)\Gamma\rceil.
```

Elements of $\mathbb{S}$ are lifted to $R$ arbitrarily, and the rounding is random, with errors $\mathsf{e},\mathsf{e}'$. Column $i$ of $A$ now encrypts $x_0^i$. The matrix $A'$ is a key-switching key, which turns the digits of a ciphertext under $S_0$ into a ciphertext under $S'$. So we decrypt a commitment with the $R$-linear map

```math
\tau(U')=(-S'\Vert I)U'/q'\in K^t/R^t.
```

To bound the noise, fix thresholds $o_1,\ldots,o_4$ for $\mathrm{op}$ of $E+\mathsf{e}$, $S_0$, $E'+\mathsf{e}'$ and $S'$, in that order. Let $\vartheta$ bound, for every $x_0$, the probability that any of the four exceeds its threshold. Put

```math
r=\frac{o_1B_z+o_2B_{\lambda}^{\top}+B_{\lambda}^{\bot}}{q}+\frac{o_3B_{\mathsf{t}}+o_4B_{\lambda'}^{\top}+B_{\lambda'}^{\bot}}{q'}.
```

We write $`r_{\mathrm{o}}`$ for its value at the out bounds, and $`r_{\mathrm{i}}`$ at the in bounds.

**Lemma 9 (planting).** (a) A test that knows $(x_0,\omega)$ tells planted from uniform keys with advantage at most $`2t\,\mathrm{Adv}_{\mathrm{MLWE}}`$, where $`\mathrm{Adv}_{\mathrm{MLWE}}`$ is the larger of the advantages against the two Module-LWE instances.

(b) If the key is within the thresholds, any opening of $U'$ within its bounds has $`\tau(U')=(\mathrm{rd}\,z)(x_0)\,\omega/g+\nu`$ with $\Vert\nu\Vert\le r$.

*Proof.* (a) Start from uniform keys, and plant the bottom rows of $A$ one by one, and then those of $A'$. For the rows of $A'$, the reduction samples $S_0$ itself. Each change costs one Module-LWE advantage, since a uniform row plus a fixed row is uniform.

(b) Modulo $R^t$, the two equations of the opening give

```math
\tau(U')=\frac{(E'+\mathsf{e}')\mathsf{t}+S'\lambda'_{\top}-\lambda'_{\bot}}{q'}+\frac{(-S_0\Vert I)\Gamma\mathsf{t}}{q},
```

```math
\frac{(-S_0\Vert I)\Gamma\mathsf{t}}{q}=\frac{(E+\mathsf{e})z+S_0\lambda_{\top}-\lambda_{\bot}}{q}+\frac{\omega\sum x_0^iz_i}{g}.
```

The first fraction on each right side is noise, and the two have norm at most $r$ together. ∎

#### Gaussian challenges

Passing the out opening will not quite show that a commitment decrypts correctly. As usual with lattices, it shows this only after multiplication by some difference of challenges $\bar{c}$. Each old commitment thus reaches a later seal with a denominator of its own, and an in opening mixes up to 66 of them. Multiplying through by all 66 would drown the message in noise.

So the in opening draws its challenges from a discrete Gaussian. A Gaussian spreads evenly modulo every ideal of moderate norm, and is therefore unlikely to clear a large denominator, whichever denominator that may be.

Put $\varrho_s(x)=\exp(-\pi\Vert x\Vert^2/s^2)$. For a lattice $\Lambda'$ of dimension $D$, with dual $`\Lambda^{\prime*}`$, Poisson summation gives

```math
\varrho_s(\Lambda'+x)\le\varrho_s(\Lambda')=s^D\varrho_{1/s}(\Lambda^{\prime*})/\det\Lambda'.
```

Let $c_0=0.525$ and $`1+\epsilon=1/(1-(c_0\sqrt{2\pi\mathrm{e}}\,\mathrm{e}^{-\pi c_0^2})^d)`$. Then $`1+\epsilon<1.003`$ and $`(1+\epsilon)^{66}<1.22`$.

There are three parameters $P,\alpha,y>1$. The error of an in opening will be a small multiple of $1/P$, and Section E takes $P=2^{139.3}$. We require

```math
13P\le N_0=P\mathrm{e}^{d/2\alpha^2}<p,\qquad(y\mathrm{e}^{1-y})^{d/2}\le 1/P.
```

The challenge distribution $\chi$ on $R$ is proportional to $\varrho_s$, for $`s=c_0\sqrt{d}\,N_0^{1/d}`$. A challenge has Euclidean norm about $\tau_0$, where $\tau_0^2=ds^2/2\pi$. In terms of places, $`\varrho_s(x)=\exp(-\sum_{\mathrm{v}}|x_{\mathrm{v}}|^2/\tau_0^2)`$.

In the next lemma, part (a) is a smoothing bound for ideals, (b) is the even spreading, and (c) says that challenges are rarely long. Part (d) is the one that we are after. It gives a list of fractions $\varpi$ with errors $\eta$ a *height*, which is large if the fractions have a large common denominator or the errors are long. At large height, a Gaussian combination is unlikely both to clear the denominator and to keep the error short.

**Lemma 10 (Gaussian challenges).** (a) Take an ideal $I\ne 0$ and weights $`a_{\mathrm{v}}>0`$. If $`\sigma\ge c_0\sqrt{d}\,(\mathrm{N}I\prod a_{\mathrm{v}}^2)^{1/d}`$, then $`\varrho_{1/\sigma}(a^{-1}I^{*})\le 1+\epsilon`$. Likewise, $`\varrho_{1/\sigma}(\bar{I})\le 1+\epsilon`$ if $`\sigma\,\mathrm{N}I^{1/d}\ge c_0\sqrt{d}`$, where $\bar{I}$ is the complex conjugate.

(b) A class modulo $I$ has mass at most $(1+\epsilon)/\min(\mathrm{N}I,N_0)$ under $\chi$.

(c) For matrices $`M_{\mathrm{v}}`$ with $`|M_{\mathrm{v}}|\le 1`$, and $\rho\sim\chi^k$, the event $`\mathrm{mean}_{\mathrm{v}}|\rho_{\mathrm{v}}M_{\mathrm{v}}|^2>y\tau_0^2`$ has probability at most $1/P$.

(d) Let $\varpi,\eta\in K^{k\times t}$ and $`b=\alpha r_{\mathrm{i}}/\tau_0`$. Suppose that the height

```math
\mathrm{Ht}=\mathrm{N}(\mathrm{den}\,\varpi)\prod_{\mathrm{v}}(1+|\eta_{\mathrm{v}}|^2/b^2)
```

exceeds $N_0$. Then for all $y_0,n_0\in K^t$, the probability over $\rho\sim\chi^k$ that $y_0+\rho\varpi$ is integral and $`\Vert n_0+\rho\eta\Vert\le r_{\mathrm{i}}`$ is at most $(1+\epsilon)^k/P$.

*Proof.* (a) The ring $R$ is self-dual, so $`I^{*}=\overline{I^{-1}}`$, and its nonzero points have $\mathrm{N}\ge 1/\mathrm{N}I$. Let $\Lambda'$ be $`\sigma a^{-1}I^{*}`$ or $\sigma\bar{I}$. By the inequality of arithmetic and geometric means, its nonzero points $u$ have length at least $c_0\sqrt{d}$. For $\varsigma^2=2\pi c_0^2\ge 1$, this gives $`\varrho_1(u)\le\mathrm{e}^{-\pi c_0^2d(1-\varsigma^{-2})}\varrho_{\varsigma}(u)`$, while $`\varrho_{\varsigma}(\Lambda')\le\varsigma^d\varrho_1(\Lambda')`$. So

```math
\varrho_1(\Lambda')-1\le(c_0\sqrt{2\pi\mathrm{e}}\,\mathrm{e}^{-\pi c_0^2})^d\varrho_1(\Lambda').
```

(b) Put $N'=\max(\mathrm{N}I,N_0)$ and $s'=c_0\sqrt{d}N^{\prime 1/d}$. By Poisson summation and (a), $`\varrho_s(I+x)\le\varrho_{s'}(I)\le s^{\prime d}(1+\epsilon)/\mathrm{N}I`$. Divide by $\varrho_s(R)\ge s^d$.

(c) Completing the square shows that $\chi$ meets the hypothesis of Lemma 3 with $\sigma^2=\tau_0^2/d$. Consider the form $`Z=\sum_{\mathrm{v}}|\rho_{\mathrm{v}}M_{\mathrm{v}}|^2/\tau_0^2`$. At each place its eigenvalues come in equal pairs, and the numbers $2\sigma^2\lambda_i$, one for each pair, sum to at most 1. So $`\mathbb{E}\,\mathrm{e}^{\theta Z}\le(1-\theta)^{-d/2}`$. Apply Markov's inequality with $\theta=1-1/y$.

(d) We first use integrality alone. Let $D_i=\mathrm{den}(\varpi_i,\ldots,\varpi_k)$ be the denominator of the rows from $i$ on, with $`D_{k+1}=R`$, and put $`I_i=D_iD_{i+1}^{-1}`$. If $y_0+\rho\varpi$ is integral, then so is $`D_{i+1}(y_0+\sum_{l\le i}\rho_l\varpi_l)`$. Two values of $\rho_i$ that achieve this after the same $`\rho_1,\ldots,\rho_{i-1}`$ have $`(\rho_i-\rho'_i)D_{i+1}\subseteq D_i`$, so they agree modulo $I_i$. By (b), integrality has mass at most $(1+\epsilon)^k/\min(\mathrm{N}D_1,N_0)$. This settles the case $\mathrm{N}D_1\ge N_0$. The same count shows that the lattice $`\Lambda'=\{\rho:\rho\varpi\text{ integral}\}`$, which contains $D_1^k$, has index at least $\mathrm{N}D_1$.

If $`\mathrm{N}D_1<N_0`$, the errors must make up the rest. Choose $u\in[0,1]$ so that the weights $`a_{\mathrm{v}}^2=1+u|\eta_{\mathrm{v}}|^2/b^2`$ have $`\mathrm{N}D_1\prod a_{\mathrm{v}}^2=N_0`$. On our event,

```math
u\sum_{\mathrm{v}}|(n_0+\rho\eta)_{\mathrm{v}}|^2/(\tau_0b)^2\le d/2\alpha^2.
```

So, at the price of a factor $\mathrm{e}^{d/2\alpha^2}$, we may add this form to the Gaussian's own, $`\sum|\rho_{\mathrm{v}}|^2/\tau_0^2`$. After completing squares, the sum is at least a shifted form with matrices $`F_{\mathrm{v}}=1+u\eta_{\mathrm{v}}\eta_{\mathrm{v}}^{*}/b^2`$. The determinant of $`F_{\mathrm{v}}`$ is at least $`a_{\mathrm{v}}^2`$, and its top eigenvalue is at most $`a_{\mathrm{v}}^2`$. Let $\mathsf{F}$ be the map $`\rho_{\mathrm{v}}\mapsto\rho_{\mathrm{v}}F_{\mathrm{v}}^{1/2}`$, whose real determinant is $`\prod\det F_{\mathrm{v}}`$. The weighted sum over a coset of $\Lambda'$ is at most

```math
\varrho_s(\mathsf{F}\Lambda')\le s^{kd}N_0^{-1}\varrho_{1/s}(a^{-1}D_1^{*})^k.
```

Divide by $s^{kd}$, use (a), and multiply by $\mathrm{e}^{d/2\alpha^2}=N_0/P$. ∎

#### Decrypting through denominators

The encodings of all values form the lattice $\Lambda=R^t+R\omega/g$. To decrypt, we need its points to be far apart. Since denominators will appear, we also need to know how close the points can come after division by an ideal.

**Lemma 11 (a good code exists).** There is an $\omega$, nonzero in both components, with the following properties. For every ideal $D\ne 0$ and every nonzero $u\in D^{-1}\Lambda$,

```math
\mathrm{GM}(u)\,\mathrm{N}D^{1/d}\ge\mu_0=2^{-1.71}.
```

An element of $\Lambda$ whose denominator is prime to $g$ is integral. And $\delta\omega/g\notin R^t$ for every nonzero $\delta\in\mathbb{S}$.

*Proof.* Draw $\omega$ uniformly among the vectors that are nonzero in both components. We first show that $\Lambda$ can avoid all nonzero $u$ with $\Vert u\Vert\le 0.922$. Such a $u$ is not integral. If it lies in $\Lambda$, then $`J=\mathrm{den}\,u`$ is $gR$ or one of its two prime factors, and $gu$ is a multiple of $\omega$ in each component where it is nonzero. This has probability at most $\mathrm{N}J^{1-t}$. By Poisson summation and Lemma 10(a), the number of such short points in $(J^{-1})^t$ is at most

```math
\mathrm{e}^{\pi 0.922^2/\sigma^2}(\sigma^d\,\mathrm{N}J(1+\epsilon))^t.
```

Take $\sigma=0.922\sqrt{2\pi/256}$ for $gR$, and $\sigma=8c_0/\sqrt{332}$ for a prime. The expected numbers of short points in $\Lambda$ are then at most $2^{6.09}$ and $2^{-201}$. Their total is below 128, but short points come in sets of 128, their multiples by the powers of $X$. So some $\omega$ has none.

Now let $u\in D^{-1}\Lambda$ be nonzero. The sublattice $Du\subseteq\Lambda$ has rank $d$ and covolume $\mathrm{N}D\cdot\mathrm{GM}(u)^d$. By [Blichfeldt](https://doi.org/10.1090/s0002-9947-1914-1500976-6)'s bound on Hermite's constant, it has a nonzero vector no longer than $2^{1.592}$ times the $d$-th root of its covolume. The first claim follows, since $0.922/2^{1.592}>\mu_0$. For the second, if $gu$ and $Du$ are integral and $D+gR=R$, then $u$ is integral. The third holds component by component. ∎

We fix this $\omega$ and give it to the reduction as 2.1 kbit of advice. So we assume Module-LWE against non-uniform tests.

We can now say what it means for a commitment to have the right value. For $\hat{h}\in\mathcal{P}$, the invariant $\mathrm{Inv}(C',\hat{h})$ says that

```math
\bar{c}\,(\tau(C')-\hat{h}(x_0)\omega/g)\quad\text{is within }2r_{\mathrm{o}}\text{ of }R^t,
```

for $\bar{c}=1$ or for some nonzero difference $\bar{c}$ of $\mathcal{C}$. Out openings will establish the invariant, and in openings will use it. From here on we assume that the noise is small enough to meet **the three conditions**

```math
8\mathsf{c}r_{\mathrm{o}}<\mu_0,\qquad 4\mathsf{c}r_{\mathrm{i}}+4\sqrt{y}\,\tau_0r_{\mathrm{o}}<\mu_0,\qquad 2N_0^{2/d}r_{\mathrm{i}}\sqrt{1+\alpha^2y}<\mu_0.
```

The first makes the value of a commitment unique, whichever denominator is used.

**Lemma 12 (one reading).** If $\mathrm{Inv}(C',\hat{h})$ and $\mathrm{Inv}(C',\hat{h}')$ both hold, then $\hat{h}(x_0)=\hat{h}'(x_0)$.

*Proof.* Let the two invariants have multipliers $\bar{c},\bar{c}'$ and errors $e,e'$. Modulo $R^t$, the vector $u=\bar{c}'e-\bar{c}e'$ equals $\bar{c}\bar{c}'(\hat{h}'-\hat{h})(x_0)\omega/g$, so it lies in $\Lambda$. By Cauchy–Schwarz, $`\mathrm{GM}(u)\le 2\cdot 2\mathsf{c}\cdot 2r_{\mathrm{o}}<\mu_0`$. So $u=0$ by Lemma 11. Since $\bar{c}\bar{c}'$ is a unit of $\mathbb{S}$, the two values agree. ∎

The last lemma is the one that replaces rewinding. Think of $\tau_j$ as the decryption of old commitment $j$ minus the encoding of its right value, so that the hypothesis is the invariant. An in opening that is false at $x_0$ would put the combination of the $\tau_j$ near the encoding of a nonzero value. Few challenges allow this, however the denominators were chosen.

**Lemma 13 (many denominators).** For $j\le k\le 66$, let $\tau_j\in K^t$ satisfy $`\bar{c}_j\tau_j=y_j+e_j`$, where $`\bar{c}_j`$ is a nonzero difference or 1, $y_j\in R^t$ and $`\Vert e_j\Vert\le 2r_{\mathrm{o}}`$. Call $\rho$ *accepted* if $\sum\rho_j\tau_j=\lambda+\nu$ for some $\lambda\in\Lambda\setminus R^t$ and $`\Vert\nu\Vert\le r_{\mathrm{i}}`$. Then $\rho\sim\chi^k$ is accepted with probability at most $2.22/P$.

*Proof.* Split each $\tau_j$ into a fraction $`\varpi_j=y_j/\bar{c}_j`$ and an error $`\eta_j=e_j/\bar{c}_j`$. The denominators of the fractions are prime to $g$. For a set $J$ of indices, let $\mathrm{Ht}(J)$ be the height of the rows in $J$, so that $\mathrm{Ht}(J\cup J')\le\mathrm{Ht}(J)\mathrm{Ht}(J')$. We look for a set of rows that is high enough for Lemma 10(d), yet small enough that Lemma 11 can separate its fractions from its errors. In each of three cases we set aside challenges that are not *typical*, which have mass at most $1/P$ by Lemma 10(c).

*Case 1: a single row has* $`\mathrm{Ht}(\{j\})>N_0`$. Call $\rho$ typical if $\Vert\rho_j\Vert^2\le y\tau_0^2$. Take two accepted typical points that differ only at $j$, by $\Delta$. Subtracting their equations and multiplying by $`\bar{c}_j`$ gives

```math
u=\Delta y_j-\bar{c}_j(\lambda-\lambda')=\bar{c}_j(\nu-\nu')-\Delta e_j.
```

The first form shows that $u\in\Lambda$. The second form and the second condition give $`\mathrm{GM}(u)<\mu_0`$. So $u=0$. Then $\Delta\varpi_j=\lambda-\lambda'$ is in $\Lambda$ with a denominator prime to $g$, so it is integral, and $\nu=\nu'+\Delta\eta_j$. Fix one accepted typical point on a line in direction $j$. All the others then lie in an event of Lemma 10(d), whose mass is at most $1.22/P$.

*Case 2: no single row exceeds* $N_0$, *but all the rows together do.* Let $J$ be the shortest prefix with $\mathrm{Ht}(J)>N_0$, so that $\mathrm{Ht}(J)\le N_0^2$. Call $\rho$ typical if it meets the bound of Lemma 10(c) for $`M_{\mathrm{v}}=\eta_{J,\mathrm{v}}/|\eta_{J,\mathrm{v}}|`$, taken as 0 where $`\eta_{J,\mathrm{v}}=0`$. Two accepted typical points that differ only on $J$, by $\Delta$, give

```math
u=\Delta\varpi_J-(\lambda-\lambda')=\nu-\nu'-\Delta\eta_J.
```

This lies in $D^{-1}\Lambda$ for $`D=\mathrm{den}\,\varpi_J`$. By Cauchy–Schwarz,

```math
|u_{\mathrm{v}}|^2\le(1+|\eta_{J,\mathrm{v}}|^2/b^2)\,(|(\nu-\nu')_{\mathrm{v}}|^2+b^2|\Delta_{\mathrm{v}}M_{\mathrm{v}}|^2).
```

The first factors multiply to $\mathrm{Ht}(J)/\mathrm{N}D$, and the second have mean at most $`4r_{\mathrm{i}}^2(1+\alpha^2y)`$. By the inequality of means and the third condition, $`\mathrm{GM}(u)\,\mathrm{N}D^{1/d}<\mu_0`$. So $u=0$, and we finish as in Case 1.

*Case 3: all the rows together have height at most* $N_0$. Define typical as in Case 2, with $J$ the set of all rows. For an accepted typical point, the same bound applies to $u=\rho\varpi-\lambda=\nu-\rho\eta$. It makes $\lambda=\rho\varpi$, which is then integral. So no typical point is accepted. ∎

### C.2 The protocol

There are two kinds of step. An *operate step* only records what was done, and a seal checks it.

Digests have $L=256$ bits. The identifier $`\mathrm{id}_{\mathrm{key}}`$ fixes the ring, $n$, the moduli and ranks, the stages of the SIS chain, $\iota$, the digit maps, the bounds and caps, and a label or seed unique to the matrices. A second identifier, $\mathrm{id}$, adds the challenge distributions and the circuit, and heads every hash other than a name. A step verifies its children under its own $\mathrm{id}$. The allowed identifiers form a fixed finite list, each with the distributions, relation and three conditions of Section C. Otherwise a prover could pick its own circuit, or a challenge set with one element.

#### Histories and records

A *node* is a salted hash $e$ of one of five forms, and has a *value* $`\mathsf{r}(e)\in\mathbb{F}_p(Y)`$.

| Node | Meaning | Value |
|-|-|-|
| $\mathrm{anc}(e_S,\mathsf{d})$ | An explicit list $S$, with hash-tree root $e_S$ and name $\mathsf{d}$ | $g_S$ |
| $\mathrm{sing}(x)$ | One element | $1-\iota(x)Y$ |
| $\mathrm{un}(e_1,e_2)$ | Union | $`\mathsf{r}(e_1)\,\mathsf{r}(e_2)`$ |
| $\mathrm{quot}(e_1,e_2)$ | Difference | $\mathsf{r}(e_1)/\mathsf{r}(e_2)$ |
| $\mathrm{exp}(e,\mathsf{d},\mathrm{lv})$ | Node $e$, named $\mathsf{d}$ by a seal of level $\mathrm{lv}$ | $\mathsf{r}(e)$ |

A false difference leaves some elements with negative multiplicity. So in general a value is a signed multiset, and we compute with it in that form.

There are five kinds of *record*. Three are claims, and two are checks that are still owed.

- $\mathrm{Ev}(e,z,v)$ is *true* if $\mathsf{r}(e)$ is a polynomial with $\mathsf{r}(e)(z)=v$. Membership of $x$ is the case $z\iota(x)=1$ and $v=0$, and non-membership has $v\ne 0$. These side conditions and the range of $x$ are checked when the record is logged.
- $\mathrm{Qu}(e)$ is true if $\mathsf{r}(e)$ is a polynomial.
- $\mathrm{Eq}(e_1,e_2)$ is true if the two values agree.
- $\mathrm{Cut}(e,\mathsf{d},\mathrm{lv})$ promises that a seal of level $\mathrm{lv}$ will give $e$ the name $\mathsf{d}$.
- $\mathrm{Anc}(e_S,\mathsf{d})$ asks the final verifier to check that $e_S$ and $\mathsf{d}$ come from one list.

A *bag* is a hash tree of records. A step's *header* is a bag and a set of nodes, each of which comes from a child's header or is made in the step. A missing child has the empty header. Long inputs are hashed as typed trees, so the number $\mathsf{a}$ of pointers in Lemma 2 is a constant.

An operate step keeps its children's bags and draws no challenge. It may *make* nodes of the first four forms. For anc it logs Anc, for sing it range-checks $x$, and for quot it logs Qu. It may also log other records. Its operands and records refer only to nodes in its children's headers or made earlier in the step. A circuit reads a name only from an anc or exp node, or by logging a Cut.

#### A seal's table

A seal opens part of its child's bag, and keeps the unopened subtrees. It either *runs* an opened record, which means checking it, or logs it again. An Anc is always logged again. A table $\mathrm{tb}$ lists the opened part, marks the records to be run, and lists the nodes to be evaluated, with their pointers. It also fixes the imports, new Cuts, columns, citations and exponents, under the following rules.

- **Imports** are the listed nodes at which evaluation starts from a name. They are the anc nodes (the companion page's imports), at level 0; the exp nodes, whose own hash is opened for the name and level; and any node for which the seal logs a new $\mathrm{Cut}(e,\mathsf{d},\mathrm{lv}')$, at level $\mathrm{lv}'$.
- **The level** $\mathrm{lv}$ of the seal is 1 plus the largest level of an import, or 1 if there is none. All levels are range-checked integers in $[0,2^{60}]$. A Cut lets a seal use a name that is yet to be checked, and the levels keep such promises from forming a cycle.
- **Exports** are pairs $(e,\mathsf{d})$ of a listed node and its new name. A Cut is run only by exporting its pair at its level. Only a seal makes $\mathrm{exp}(e,\mathsf{d},\mathrm{lv})$, at its own level, and for an export $(e,\mathsf{d})$ with $e$ in the child's header.
- **The table is closed both ways.** The children of a listed node that is not an import are listed. And every listed node is such a child, or is in the child step's header or in an opened record.
- **A counter** bounds the degree of each value. It is $n$ at imports and 1 at sing, adds at un and quot, and may not exceed $\delta=2^{60}$.
- **Columns** hold the commitments $`C'_j`$. Every import cites one of $k\le 66$ *in-columns*, and every export cites an *out-column* other than the last. The names must match. Column $j$ stands for $h_j=(\mathsf{r}(e)-1)/Y$, where $e$ is the first node to cite it. An uncited column, other than the last out-column, is a *pad*, with $`C'_j=0`$ and $h_j=0$.

The last out-column checks the records. An Ev is true exactly when $(\mathsf{r}-v)/(Y-z)$ is a polynomial. Every value has $\mathsf{r}(0)=1$, so a Qu is an Ev with $z=0$ and $v=1$. The column stands for the random combination

```math
\sum_i\gamma^i\,\frac{\mathsf{r}_i-v_i}{Y-z_i}
```

over the Ev records that are run, and the Qu records that are run on unexported nodes. The exponents $i\le\mathsf{n}$ are distinct, where $\mathsf{n}$ caps the number of exports plus run records.

#### A seal's rounds

The first challenge is $\gamma=H(\text{bag},H(\mathrm{tb}),\mathrm{lv},\text{exports},\mathrm{salt})$. The others come from a chain of hashed *states*.

1. Absorb $\gamma$, a commitment to all the $`C'_j`$, and a nonce. The output is $\mathsf{g}$ grinding bits, which must be zero, and an independent uniform $c_j\in\mathcal{C}$ for each out-column.
2. Absorb a commitment to the out opening, whose first part is $`z_{\mathrm{o}}`$. An honest prover combines the canonical openings under the $c_j$. The output is the point $\zeta$.
3. Absorb the claimed values $`y_j=\hat{h}_j(\zeta^2)`$ of the in-columns, and a nonce. The output is $\mathsf{g}$ more grinding bits and the Gaussian challenges $\rho$. To allow for an inexact sampler, we ask only that their distribution be at most $2^{\mathsf{w}}\chi^k$ at every point.
4. Commit to the in opening, whose first part is $`z_{\mathrm{i}}`$.

Both $\gamma$ and $\zeta$ are 256-bit integers. Since $\gamma$ is a digest, it also serves as a pointer from the first state to the table.

The step's relation checks all the rules above, the preimages of the names, and $\zeta\ne 0,\pm z_i$. Starting from the $y_j$, it evaluates every listed node at $\pm\zeta$, with nonzero divisors. The two sides of a run Eq must get equal values, as must two exports on one column. This gives a value $Y_j\in\mathbb{S}$ for each out-column. Finally, the two openings must open $`\sum c_jC'_j`$ and $`\sum\rho_jC'_j`$ within their bounds, and

```math
(\mathrm{rd}\,z_{\mathrm{o}})(\zeta^2)=\sum\mathrm{rd}(c_j)Y_j,\qquad(\mathrm{rd}\,z_{\mathrm{i}})(\zeta^2)=\sum\mathrm{rd}(\rho_j)y_j.
```

#### The root, the game and the assumption

The final verifier, or *root*, verifies the top proof and opens the whole bag. It checks each Anc by recomputing $e_S$ and $\mathsf{d}=\mathsf{D}(S)$ from one list $S$. It runs the remaining records outside the circuit, in *direct seals*. These obey the same rules for tables and levels, but they evaluate exactly, from a list with the canonical name of each import, and they recompute the canonical name of each export. All lists have at most $n$ elements. The root accepts only if every record is run, including the Cuts that direct seals log. Several roots under one key count as one root that accepts if each of them does. So the game below also compares a name's values across roots, with $\kappa$ and $Q$ covering them all.

A name *has the value* $\mathsf{r}(e)$ if it is exported with $e$, and the value $g_S$ if the root recomputes it from $S$. An attacker *wins* if the root accepts although a logged Ev, Qu or Eq is false, or a name has two different values, or the following extraction fails.

**Assumption (idealized outer proof).** There is an efficient extractor that never rewinds and, whenever the root accepts, returns a witness for every step below the root, except with probability $\kappa$ in total. With $\mathcal{D}$ the final log or measured database of $H$, these witnesses have two properties.

(i) Every call of $H$ in a witness, or by the root, is an entry of $\mathcal{D}$.

(ii) The content committed in a state $x$ of round 1 or 2 is $\mathrm{Cont}(x,\mathcal{D}\downarrow x)$, for a fixed efficient function $\mathrm{Cont}$.

Property (ii) says that a commitment's content is settled before its challenge. A hash-based proof system aims at this by list decoding, with one out-of-domain value per tree to single out a candidate. The error of that test counts in $\kappa$, which therefore grows with the number of queries. Property (i) is a heuristic, since [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that no succinct argument can prove general computations with calls to a true random oracle. It is akin to the heuristic that [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) analyze. Its quantum form, about the measured database, is also assumed rather than proved.

Any verification that the outer proof system defers is logged up to the root and covered by $\kappa$. Merging such claims needs rule R7 of Section B.4.

An outer proof system that checks the relation over a prime field smaller than $`\mathbb{F}_p`$ needs one more rule, K1, which Section D.2 of [the companion page](../recursion/accumulator-only-ranging.md) sketches. It writes $`\mathrm{rd}\,\mathsf{E}=0`$ as the ring equation $\mathsf{E}=g\mathsf{H}$, and range-checks $\mathsf{H}$ and all integer quotients before its challenges. And it adds batches of equations together only under weights drawn after all their quotients. If either precaution is dropped, a prover can hide a false equation of our seal in a quotient, and the assumption fails. With a 152-bit prime and the weights chosen there, no round of the test has degree above 127, that of a product of two ring elements times its batch's weight. So it adds $127/2^{152}\approx 2^{-145}$ per query to $\kappa$. Section E.2 counts the cells that the rule adds.

### C.3 Soundness

The assumption hands us only two combined openings per seal. The theorem goes from those to the truth of every record and name.

**Theorem 3 (soundness of seals).** Let all steps use one uniformly drawn key. Assume the three conditions of Section C.1 and an idealized outer proof. A classical attacker who makes $Q$ queries, counting honest hashing, wins on any graph of steps with probability at most

```math
\kappa+2t\,\mathrm{Adv}_{\mathrm{MLWE}}+\mathrm{Adv}_{\mathrm{SIS}}+\vartheta+\frac{n}{2p}+Q\varepsilon+\frac{2(\mathsf{a}+1)Q^2}{2^{256}},
```

where

```math
\varepsilon=2^{-\mathsf{g}}\Bigl(\frac{2}{|\mathcal{C}|}+\frac{2.3\cdot 2^{\mathsf{w}}}{P}\Bigr)+\mathsf{n}2^{-193}.
```

If round 1 samples each $c_j$ from bits of its own, with no value of mass above $2^{\mathsf{w}'}/|\mathcal{C}|$, the term $2/|\mathcal{C}|$ is multiplied by $2^{\mathsf{w}'}$. Rejection sampling that fails when its strings run out has $\mathsf{w}'=0$. For a quantum attacker, the last two terms of the bound are multiplied by $6Q$. The lattice advantages are those of algorithms that run the attacker once, with the extractor and a simulation of the oracle. Without quantum random access, the simulation takes time quadratic in $Q$.

*Proof.* We first show that a win under the real key leaves behind an explicit nonzero polynomial $\Delta$, which almost surely does not vanish at a random point $x_0$. We then show that, under a key with $x_0$ planted in it, any such polynomial almost surely does.

*Every import is accounted for.* Suppose that extraction succeeds, with no collision in $\mathcal{D}$ and no SIS solution. Then a name has only one commitment $C'$. The children of a made node are made, and a seal's table reaches every node from a header or record. So by induction on steps, every node in a header or record was made by an extracted step, and every opened preimage is the one that its maker used. Hence all values are defined. Moreover, for each state $x$ of a seal, $\mathcal{D}\downarrow x$ holds all the preimages below its listed nodes, down to the lists that the root hashes. This lets the bad sets of Lemma 2 depend on the true values.

On its way to the root a record is kept, logged again or run, so every record is run in the end. Each import $(e,\mathsf{d})$ therefore has a *feeder*. This is a list that the root checked, or a seal of lower level that exports $\mathsf{d}$ with the value $\mathsf{r}(e)$.

*Three properties of a seal.*

- It is *fed* if all its imports have $\hat{h}\in\mathcal{P}$, and imports on one column have one value. In a direct seal, an import must have the value of the list supplied for it.
- It is *in-good* if $`\mathrm{rd}\,z_{\mathrm{i}}=\sum\mathrm{rd}(\rho_j)\hat{h}_j`$.
- It is *out-good* if its run records are true, all terms of its last column are polynomials of degree below $n$, all out-columns have $`\hat{h}_j\in\mathcal{P}`$, exports on one column agree, and $`\mathrm{rd}\,z_{\mathrm{o}}=\sum\mathrm{rd}(c_j)\hat{h}_j`$.

A direct seal is out-good if its records and exports are true, which follows if it is fed.

*Bad challenges under the real key.* The bad set of a state is empty unless the entries below it parse to the table of a fed seal that obeys the rules. In that case it is as follows.

- $\gamma$ is bad if some term of the last column is not a polynomial of degree below $n$, but the sum is. In the vector space $`\mathbb{F}_p(Y)/\mathbb{F}_p[Y]_{<n}`$, the sum is a nonzero polynomial in $\gamma$. So at most $\mathsf{n}$ values are bad.
- $c$ is bad if some $`\hat{h}_j\notin\mathcal{P}`$, but $`\sum\mathrm{rd}(c_j)\hat{h}_j\in\mathcal{P}`$. Differences of challenges act as units on the $\mathbb{S}$-module $\mathbb{S}(W)/\mathcal{P}$. So, with the other challenges fixed, at most one $c_j$ is bad. With the grinding bits, the mass is at most $2^{-\mathsf{g}}/|\mathcal{C}|$.
- $\zeta$ is bad if it hides a false identity. Take $`\Delta_{\mathrm{o}}=\mathrm{rd}\,z_{\mathrm{o}}-\sum\mathrm{rd}(c_j)\hat{h}_j`$ if it is nonzero, and otherwise the first false equality. Write each listed value as a formal fraction $\mathsf{N}/\mathsf{M}$, of total degree at most its counter. Multiplying by $2Y$ and by all denominators at $\pm Y$ gives a nonzero polynomial of degree at most $2\mathsf{n}(\delta+1)+\delta+1\le 4\mathsf{n}\delta$. Its roots are the bad points, and have mass at most $\mathsf{n}2^{-194}$.
- $\rho$ is bad if some $y_j$ is false, but $`\sum\mathrm{rd}(\rho_j)(y_j-\hat{h}_j(\zeta^2))=0`$. With the other challenges fixed, $\rho_j$ then lies in one class of an ideal of norm at least $p>N_0$. By Lemma 10(b), the mass is at most $`2^{\mathsf{w}-\mathsf{g}}(1+\epsilon)/N_0<0.08\cdot 2^{\mathsf{w}-\mathsf{g}}/P`$.

Let $\mathcal{D}$ be unmarked, and take a seal that is fed and in-good. Its $y_j$ are true, since $\rho$ is not bad. By induction on nodes and the tests on divisors, no $\mathsf{M}$ vanishes at $\pm\zeta$ and all computed values are true. Since $\zeta$ is not bad, $`\Delta_{\mathrm{o}}=0`$ and the equalities hold. Since $c$ is not bad, all $`\hat{h}_j\in\mathcal{P}`$. And since $\gamma$ is not bad, every term of the last column is a polynomial of degree below $n$, so its record is true. The seal is out-good.

*What a win leaves behind.* In a win with an unmarked log, there is one of two things.

- **(A)** A name with two values, each recomputed by the root or exported by an out-good seal.
- **(B)** A fed seal that is not in-good, although its feeders are checked lists or out-good seals.

If all seals are out-good, then all records are true, and the win itself is (A). Otherwise take a seal of least level that is not out-good. Its feeders are checked lists or out-good seals. If it is not fed we have (A), and if it is fed we have (B).

Either case gives a nonzero $\Delta\in\mathcal{P}$. In (A) it is the difference of the two $\hat{h}$, and in (B) it is $`\mathrm{rd}\,z_{\mathrm{i}}-\sum\mathrm{rd}(\rho_j)\hat{h}_j`$. For uniform $x_0$, we have $\Delta(x_0)\ne 0$ except with probability $m/p=n/2p$.

*Changing the key.* Consider the test that the root accepts, the extraction meets (i), (ii) and all step relations, there is no collision, each name has one $C'$, and (A) or (B) holds with $\Delta(x_0)\ne 0$. It is efficient, because the three properties can be read from signed multisets and polynomials of degree at most $n$. It uses no Module-LWE secret. So by Lemma 9(a), it remains to bound its probability under planted keys. At the cost of $\vartheta$, the key is within the thresholds.

*Bad challenges under the planted key.* The new bad sets may depend on the key and its secrets. They require a table that parses, but not a fed seal. Put $`\tau_j=\tau(C'_j)-\hat{h}_j(x_0)\omega/g`$.

- $c$ is bad if all out-columns have $`\hat{h}_j\in\mathcal{P}`$, one of them fails Inv, and yet $\sum c_j\tau_j$ is within $`r_{\mathrm{o}}`$ of $R^t$. Let $j$ be the first column that fails. Subtracting two bad points that differ only at $j$ would give Inv there. So the mass is at most $2^{-\mathsf{g}}/|\mathcal{C}|$.
- $\rho$ is bad if Inv holds on all in-columns and $\rho$ is accepted in the sense of Lemma 13. The mass is at most $2.22\cdot 2^{\mathsf{w}-\mathsf{g}}/P$.

Suppose that the test passes with an unmarked log. By Lemma 9(b), Inv holds for all exports of out-good seals. It holds with $\bar{c}=1$ for recomputed names, and trivially for pads. Then (A) contradicts Lemma 12. In (B), Lemma 9(b) gives $\sum\rho_j\tau_j\equiv\Delta(x_0)\omega/g+\nu$ with $`\Vert\nu\Vert\le r_{\mathrm{i}}`$. By Lemma 11, the first term is not integral. So $\rho$ is accepted, and the log is marked after all.

Apply Lemma 2 once under each kind of key. The masses sum to at most $\varepsilon$. ∎

The proof never reruns the attacker or programs $H$. Lemma 13 does the work of rewinding, with a notion of height adapted from [the two-call lattice merge](../recursion/two-call-lattice-merge.md). Depth does not appear because each out opening establishes the invariant afresh, so neither noise nor denominators accumulate.

Once all Qu records are true, every value is a multiset, and every difference removes only elements that were there. But a name need not be the canonical $\mathsf{D}(S)$, since $s+gw$ stands for the same polynomial as $s$ and has another name. The seal also has no partition.

The details of Section C.2 matter. Here are six forgeries, each against the seal with one rule dropped. [A model of the seal](../../code/sets/inherited-multiset-names/seal_rules.py) with ideal commitments accepts each of them without its rule, and refuses it with all the rules ([output](../../code/sets/inherited-multiset-names/seal_rules.out)).

- *The $y_j$ sent after $\rho$.* Choose one value to fit a false Ev, and another, on an unused import, to cancel its error in the in opening.
- *The table fixed after $c$.* Export a false difference, whose value has a pole at some $z$. Then choose the values of two Ev records, at $z$ and $-z$, so that the last column cancels the pole in both components.
- *A shared exponent.* Two Ev records at one point, with values one too large and one too small, cancel.
- *No counter.* By repeated doubling, 356 unions raise an element to the multiplicity $p-1$. Such a node evaluates to 1 at every point but its root, so adding it to a set passes an Eq with that set.
- *No check of $e_S$.* An anc node carries the root of one list and the name of another.
- *No levels.* A seal imports a node under a Cut with any name, and runs that Cut itself by exporting the same name.

#### Can an honest prover always finish?

Soundness uses only the bounds that the verifier checks, and we set them at 1.15 times the typical norm of a combination of 34 out-columns or 66 in-columns. But sets chosen by a malicious party may have longer digit vectors than typical ones. Our worst-case bound below would need about 11 and 14.5 times more room, so we cannot promise that a full seal can be proved. We can promise that the same work can be done in small seals.

Give anc and sing nodes level 0, and an exp node its recorded level. Give each un or quot node 1 plus the larger level of its children. That is the level of a seal that imports the children, other than sing nodes, and exports the node.

**Proposition 14 (liveness).** Let every node of a history be a multiset of size at most $n$, and let all names be canonical. A holder of the sets and preimages can run every true Ev, Qu and Eq, and every Cut of a un or quot node at that node's level, in seals with at most two nonzero columns per opening, once the challenges pass the norm tests and $\pm\zeta$ avoids 0, the $z_i$ and the roots of divisors. If $`\sum_j|c_{j,\mathrm{v}}|^2\le\eta^2`$ at every place, summed over the nonzero columns, then $\Vert\sum c_js_j\Vert^2\le\eta^2\sum\Vert s_j\Vert^2$. The same holds for every part of an opening, and for $\rho$.

*Proof.* Run a record by importing its nodes, with Cuts at their levels. Run a Cut by importing the node's two children in the same way, and exporting the node. The levels decrease, so this ends. If Cuts are run in order of decreasing level, one export runs all copies of a Cut, up to the cap $\mathsf{n}$. The bound is Cauchy–Schwarz at each place and entry. ∎

The seals of this proof have at most one nonzero out-column and two nonzero in-columns. At our parameters, [sampling](../../code/sets/inherited-multiset-names/norms.py) finds that about 99.9% of challenges are then short enough for worst-case sets. The margin is thin. The rate is 78% for two out-columns or three in-columns, and below 3% with one column more ([output](../../code/sets/inherited-multiset-names/norms.out)).

This fallback is expensive. It takes one seal per record and per un or quot node, at an estimated 2,400 units each inside another step (Section E.2). A receiver must also recompute the names that it imports, and refuse histories with a name that is not canonical, a larger node or any other Cut. And retries on the norms leak something about the sets.

## D. Late fingerprints

The third construction is for a set that is far too large for one commitment, such as $2^{28}$ nullifiers. Validators put it in a Merkle tree whose hash function is an Ajtai commitment. Here a node's *name* is the vector of digits of its commitment, about 7 kB, so even one path is large. But this hash is linear, and many paths can share the cost of one.

Take two paths at one level of a binary tree, and ignore rounding. A node interleaves its children's names into one vector of polynomials, its *block* $s$, with the left name in the even coefficients and the right name in the odd ones. Its commitment is $u=As$. Suppose that the first path goes left in block $s_1$, and the second goes right in $s_2$. Multiplying $s_2$ by $X^{-1}$ moves its odd coefficients to the even places. So, for short random polynomials $r_1,r_2$ in $X^2$, the prover sends

```math
S=r_1s_1+r_2X^{-1}s_2.
```

This one vector speaks about two levels. Its even coefficients are a combination of the two wanted children, which the verifier compares with what was claimed about them. And $AS=r_1u_1+r_2X^{-1}u_2$ is a combination of the two parents. If a claim about a child is false, then almost surely the prover must send a false $S$. Since $S$ is short and the commitment binds, $AS$ is then false too.

We would like to hand this combination to the next level up. But the factor $X^{-1}$ is in the way, because reading even coefficients commutes only with multipliers that are polynomials in $X^2$. So the verifier needs a separate claim about each parent, and the $u_i$ themselves are too long to send. Now that $S$ is fixed, it draws a random linear function $\varphi$, asks only for the *fingerprints* $y_i=\varphi(u_i)$, and checks them against $AS$. If $AS$ is false, then almost surely some $y_i$ must be false as well.

The lie has moved up one level, where the $y_i$ are the claims about children. At the root, the verifier computes the fingerprints itself, and the lie is caught.

### D.1 Trees, the game and the protocol

#### Rings and challenges

Let $R=\mathbb{Z}[X]/(X^d+1)$ with $d=ad'$, where the tree's arity $a$ and $d'\ge 2$ are powers of 2. Put $Y=X^a$, and let $R'=\mathbb{Z}[Y]$ be the subring of degree $d'$. Every $f\in R$ is uniquely $`\sum_{c<a}X^cf_c(Y)`$, so we may read it as $a$ elements of $R'$. The map $P_0:f\mapsto f_0$ is $R'$-linear, and plays the part of reading the even coefficients.

The challenge set $\mathcal{C}\subset R'$ has coefficients in $`\{\pm 1,\ldots,\pm h\}`$, of variance $\sigma^2=(h+1)(2h+1)/6$. The choices $(d',h)=(64,2)$, $(32,8)$ and $(16,128)$ all give $|\mathcal{C}|=2^{128}$.

The modulus is a prime $q\equiv 5\bmod 8$ with $q>8h^2$. It has order $d'/2$ modulo $2d'$, so $`R'_q`$ has two component fields, where $Y^{d'/2}=\pm\sqrt{-1}$. As [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523) show, short elements of such a ring are units. Here, if a difference $r_0+Y^{d'/2}r_1$ of two challenges vanishes in a component, then $`r_{0,i}^2+r_{1,i}^2\equiv 0`$ for all $i$. These numbers are below $q$, so the difference is 0.

Fingerprints lie in a ring $R''$, which extends both components to fields of size $q^F$. It can be $`R'_q`$ itself. With $d'=16$ and a 38-bit modulus, as in Section E, a fingerprint then takes 76 bytes, against 6.9 kB for a name.

#### The tree

A fixed rule splits a commitment $u\in R_q^k$ into $\ell$ digits and a rounding error:

```math
u=\mathrm{up}(x)+e,\qquad\mathrm{up}(x)=B_e\sum_{b<\ell}B^bx_b.
```

Here $B_eB^{\ell}\ge q$, the cells of $x$ have size at most $B/2$, and those of $e$ at most $B_e/2$. The name is $x\in R^{k\ell}$, read as a vector in $(R')^{ak\ell}$. A node whose children have names $x^{(c)}$ has the block $s=\sum_cX^cx^{(c)}\in R^{ak\ell}$ and the commitment $u=As$. Thus $P_0(X^{-c}s)=x^{(c)}$.

A leaf packs $a$ *buckets* of keys in the same way, under a matrix $A_0$. It has $m_0$ cells in all, of size at most $`B_0/2<q/2`$. To show that a key is present, we read it from its bucket. To show absence, we find the gap between its neighbors. For this the buckets are sorted and overlap, sentinels mark the ends, key 0 is excluded and empty buckets are flagged. If validators built the tree in this layout, a true bucket gives a true answer.

#### The game

The matrices are uniform and independent of $H$. The attacker first outputs the contents of any trees, whose names are computed correctly, and $j$ claims. Claim $i$ consists of the root name $d_i$ of one tree, an address $`c_{i,1},\ldots,c_{i,D}\in[0,a)`$, where $D$ is the depth, and a bucket $v_i$. The verifier tests that the addresses and buckets are in range, and that $`j\le j_{\mathrm{max}}`$. The attacker *wins* if the verifier accepts and some $v_i$ is not the true bucket at its address.

Let $`s_{il}`$ and $`e_{il}`$ be the true block and rounding error at level $l$ of path $i$. The next name on the path is $`x_{il}=P_0(X^{-c_{il}}s_{il})`$. With $`x_{i0}=d_i`$, we have $`As_{il}-e_{il}=\mathrm{up}(x_{i,l-1})`$ at every level.

#### The protocol

The protocol goes upward, through $l=D,\ldots,1$, with two rounds per level. Write $c$ for $`c_{il}`$, and read $A_0$ for $A$ at $l=D$. To lower the error, round 1 may be run in $t$ parallel *repetitions*.

**Round 1.** The verifier draws $r_i\in\mathcal{C}$ for each path. The prover sends the *folds*

```math
S=\sum_ir_iX^{-c}s_{il},\qquad E=\sum_ir_iX^{-c}e_{il}.
```

A fingerprint will evaluate $X$ at a random point, which does not respect the relation $X^a=Y$. So we read elements of $R_q$ as polynomials over $`R'_q`$ of degree below $a$, and the prover also sends the quotient $`G\in R'_q[X]^k`$, of degree below $a$, with

```math
\sum_ir_iX^{a-c}\,\mathrm{up}(x_{i,l-1})=Y(AS-E)+(X^a-Y)G.
```

The verifier tests the degree of $G$. It tests that each cell of $S$ and $E$ is an integer of size at most $z\sqrt{\sigma^2d'j}$ times the bound for that cell in a single node, where $z$ is a parameter. And it tests the claims about the children: $P_0S=\sum r_iv_i$ at $l=D$, and otherwise $`\varphi_{l+1}(\mathrm{up}\,P_0S)=\sum r_iy_{il}`$.

**Round 2.** The verifier draws $\gamma\in(R'')^k$ and $\xi\in R''$, which define $\varphi_l(u)=\sum_b\gamma_bu_b(\xi)$. The prover sends the fingerprints $`y_{i,l-1}=\varphi_l(\mathrm{up}\,x_{i,l-1})`$, which all repetitions share. At $l=1$ the verifier computes them itself. In each repetition it tests

```math
\sum_ir_i\xi^{a-c}y_{i,l-1}=Y\varphi_l(AS-E)+(\xi^a-Y)\varphi_l(G).
```

The fingerprint has to come late. A prover who knew $\varphi_l$ before sending $G$ could pass our last test by solving it for $G$. So we cannot fix the challenges in advance and merge two proofs by adding them.

#### Sub-levels

A larger arity needs fewer fingerprints, but has longer blocks. To keep the blocks short, a level may consist of $\tau$ *sub-levels* over rings $`R=R_1\supset\cdots\supset R_{\tau}\supset R'`$. Sub-level $b$ is a node as above over $R_b$, whose children's names are read over the next ring. For the last sub-level, that may be any subring that contains $R'$. Each has its own matrix $A_b$, with $A_0$ for $`A_{\tau}`$ at $l=D$.

The same $r_i$ serve all sub-levels. The prover sends folds $(S_b,E_b)$, shifted by the monomials of sub-levels $b,\ldots,\tau$. The shifts below $b$ lie in $`R_{b+1}`$, so they pass through $P_0$, and the verifier can test $`\mathrm{up}(P_0S_b)=A_{b+1}S_{b+1}-E_{b+1}`$ with no fingerprint. The test of the children in round 1 reads $`S_{\tau}`$, and round 2 reads $S_1$, with the total shift. The plain protocol is the case $\tau=1$.

### D.2 Proofs

Binding applies only to short vectors, so the true folds must be short, whatever the attacker put in the tree. Let $\rho^2=kd(a\ell B^2+B_e^2)/4$ be the sum of the squared cell bounds of a block and its error. We require that a leaf's sum, $(m_0B_0^2+kdB_e^2)/4$, be no larger. With sub-levels, $\rho^2$ need only bound this sum for each one, so $a$ may be replaced here by the largest arity of an inner sub-level. Put

```math
\mathsf{T}=\sigma^2d'j_{\mathrm{max}}\rho^2,\qquad\mu=(d'\sin(\pi/2d'))^{-2}.
```

A true fold is rarely longer than a small multiple of $\sqrt{\mathsf{T}}$, which grows only as the square root of the number of paths.

**Lemma 15 (norms for any contents).** Let $\mathsf{k}^2=1+2\sqrt{\mu\varkappa}+2\mu\varkappa$. A true fold has $`\Vert(S^{*},E^{*})\Vert^2\le\mathsf{k}^2\mathsf{T}`$ except with probability $\mathrm{e}^{-\varkappa}$. Each of its cells leaves its range with probability at most $2\mathrm{e}^{-z^2/2}$. For $d'\ge 16$ and $\mathrm{e}^{-\varkappa}=2^{-128}$, we have $`\mathsf{k}<9.23`$.

*Proof.* We first check that the challenges meet the hypothesis of Lemma 3, with their variance $\sigma^2$. A coefficient $\mathsf{x}$ has generating function proportional to $(1+w^{h+1})(1+w+\cdots+w^{h-1})$, whose zeros all lie on the unit circle, with none at 1. So $`\mathbb{E}\,\mathrm{e}^{\theta\mathsf{x}}`$ is a product, in which each pair of zeros $\mathrm{e}^{\pm\mathrm{i}\beta_0}$ gives a factor $1+v(\cosh\theta-1)$ with $v=1/(1-\cos\beta_0)\ge 1/2$. The point $-1$ is a zero only for even $h$, and is then a double zero, which counts as a pair with $\beta_0=\pi$. Since $2^{i-1}\le(2i-1)!!$, comparing series term by term gives $1+v(\cosh\theta-1)\le\mathrm{e}^{v\theta^2/2}$. The constants in these exponents sum to the second logarithmic derivative at 0, which is $\sigma^2$.

Now write $`(S^{*},E^{*})=\sum r_iw_i=Mr`$, with vectors $w_i$ over $R'$. Shifts only permute cells up to sign, so the trace of $M^{\top}M$ is $d'\sum\Vert w_i\Vert^2\le d'j\rho^2$. By Cauchy–Schwarz at each complex embedding $\psi$, we have $`\Vert Mr\Vert^2\le\Vert r\Vert^2\max_{\psi}\sum_i|\psi(w_i)|^2`$. For an entry $f$ with cells of size at most $b$, a geometric sum over a half circle gives

```math
|\psi(f)|\le b\max_{\theta}\sum_{i<d'}|\cos(i\pi/d'-\theta)|\le\frac{b}{\sin(\pi/2d')}.
```

So the top eigenvalue is at most $\mu d'j\rho^2$, and Lemma 3 gives the first claim. The second holds because a cell is $\langle r,w\rangle$ with $\Vert w\Vert^2\le d'jb^2$. ∎

**Theorem 4 (interactive paths).** Let $`\beta=(\mathsf{k}+z)\sqrt{\mathsf{T}}<q`$, and put

```math
\varepsilon_1=(1/|\mathcal{C}|+\tau\mathrm{e}^{-\varkappa})^t,\qquad\varepsilon_2=2a/q^F.
```

A quantum attacker who sends classical messages wins with probability at most $D(\varepsilon_1+\varepsilon_2)$ plus, for each matrix $`A_{*}`$, the probability that a reduction which runs it once solves $`\mathrm{MSIS}((A_{*}\Vert I),\beta)`$.

Let $m_1$ be the number of range-checked cells per level, over all repetitions and sub-levels. For any contents, an honest prover fails a level with probability at most $2m_1\mathrm{e}^{-z^2/2}$, which is $1/2$ at $z=\sqrt{2\ln 4m_1}$. Allowing $N$ tries per level turns $\varepsilon_1$ into $N\varepsilon_1$.

*Proof.* The reduction knows the contents, and so the true folds. It tests whether any $`(S-S^{*},E^{*}-E)`$ is a solution.

At level $l$, let $\delta_i$ be the claim about path $i$ minus the truth, where the claim is $v_i$ modulo $q$, or $`y_{il}`$. It is fixed before $r$. If $\delta\ne 0$, call $r$ bad if every repetition has $\sum r_i\delta_i=0$ or a true fold longer than Lemma 15 allows. Differences of challenges are units. So if $`\delta_{i_0}\ne 0`$ and the other challenges are fixed, at most one $`r_{i_0}`$ makes the sum vanish, and the bad $r$ have mass at most $\varepsilon_1$.

In each repetition, put

```math
\Delta=\sum r_iX^{a-c}\,\mathrm{up}(x_{i,l-1})-Y(AS-E)-(X^a-Y)G.
```

Call $(\gamma,\xi)$ bad if $\varphi_l(\Delta)=0$ in the first repetition with $\Delta\ne 0$. In a component where $\Delta\ne 0$, this is a nonzero polynomial in $(\gamma,\xi)$ of total degree at most $2a$. So the mass is at most $\varepsilon_2$.

Take an accepted run with no bad challenge and no solution, and suppose that $\delta\ne 0$ at level $l$. In some repetition, the true folds are short and $\sum r_i\delta_i\ne 0$. There the test of the children, which is linear, forces $`S_{\tau}\ne S_{\tau}^{*}`$. The sent and true folds differ by a vector of norm at most $z\sqrt{\mathsf{T}}+\mathsf{k}\sqrt{\mathsf{T}}$. Since this is not a solution, $`A_{\tau}S_{\tau}-E_{\tau}`$ is false. Then $`S_{\tau-1}\ne S_{\tau-1}^{*}`$, and so on up the sub-levels. At the top,

```math
\Delta\equiv Y\bigl((AS^{*}-E^{*})-(AS-E)\bigr)\not\equiv 0\pmod{X^a-Y}.
```

So $\varphi_l(\Delta)\ne 0$ in some repetition, which means that true fingerprints would fail round 2. Hence $\delta\ne 0$ at level $l-1$. But the fingerprints used at $l=1$ are true, a contradiction.

For an honest prover, $G$ exists because the left side of its equation has degree below $2a$. The bound on failure is Lemma 15 and a union bound. ∎

#### Without interaction

Whether a challenge is bad depends on the true contents of the trees. To apply Lemma 2, those contents must be reachable from the transcript through $H$. So we take an *anchor*, a hash tree of $n_a$ nodes that reaches down to data that fix every cell, without passing through a lattice name. Validators have computed the names in it.

The first state absorbs all parameters, the anchor and the claims, whose trees and root names are checked against the anchor. Each later state absorbs the last digest and all new messages. One nonce per level precedes the challenges of all repetitions, and lets an honest prover retry. The first state holds the nonce of level $D$. (With a nonce per repetition, a cheating prover could beat our repetitions one at a time, in $t|\mathcal{C}|$ queries rather than $|\mathcal{C}|^t$.)

The attacker now outputs the data and the proof together, and a win requires a complete, correctly named anchor.

**Theorem 5 (paths with a random oracle).** Let $Q$ count the attacker's queries and the hashing of the anchor and the verifier. Put $\varepsilon'=\max(\varepsilon_1,\varepsilon_2)+(\mathsf{a}+1)Q/2^L$, with $\mathsf{a}$ and $L$ as in Lemma 2. Beyond the Module-SIS terms of Theorem 4, a classical attacker wins with probability at most $Q\varepsilon'$, and a quantum attacker with probability at most

```math
\Bigl(\sqrt{6Q^2\varepsilon'}+\sqrt{(n_a+2D)/2^L}\Bigr)^2.
```

Against a quantum attacker, the Module-SIS terms are those of a reduction that makes about $4Q^2$ field multiplications beyond running the attacker. The extra time is linear in $Q$ if the reduction has a random oracle of its own, as [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) observe.

*Proof.* The reduction simulates $H$ and reads the final output. As [Zhandry](https://eprint.iacr.org/2012/076) shows, a $2Q$-wise independent function suffices for the simulation, at [about $4Q$ multiplications for each query](../quantum-proofs/quantum-oracle-kit.md#k6-reductions). An oracle of the reduction's own serves as well, since the reduction neither programs $H$ nor reads the queries. If $\mathcal{D}\downarrow x$ parses to a prefix of a transcript and a complete, correctly named anchor, give the state $x$ the bad set of Theorem 4, and otherwise the empty set. A win without a solution has a bad challenge. A log without collisions that contains the $n_a+2D$ entries of the anchor and the transcript parses to exactly these, so it is marked. Apply Lemma 2(a) and (c). ∎

With one repetition, two sub-levels and $\mathrm{e}^{-\varkappa}=2^{-128}$, we get $\varepsilon_1=2^{-126.4}$. The quantum bound then reaches 1 at about $2^{62}$ queries.

#### Hiding the positions

A private spend must not reveal which bucket it reads, and this protocol does reveal it. The verifier needs the addresses in round 2, and the folds leak them too. At each level $S$ is a combination of known blocks, with one unknown multiplier in $R$ for each node that is visited. A block has $ak\ell$ entries, or 72 in Section E. In a batch of at most that many paths, with independent blocks, linear algebra gives the multipliers. Their nonzero components show which children are visited, so one can descend from the root. Where a path has its node to itself, the multiplier is $r_iX^{-c}$, which names the path.

To hide the positions, one would commit to every message inside a zero-knowledge outer proof of fixed shape, with no retries and with wider ranges. We have no proof for that variant. It would need a commitment in each round that can be extracted without rewinding, weights drawn after the quotients of any batched tests, and rule R7 of Section B.4 for deferred matrices. The prover who folds the paths would still see all positions.

## E. Parameters and costs

We size lattices by the BKZ block size of the core-SVP estimate, with [a shared estimator](../../code/shared/lattice_size.py). Our targets are those of ML-DSA-65, 638 for SIS and 624 for LWE. One script gives [the sizes and error terms](../../code/sets/inherited-multiset-names/sizes.py) in this section ([output](../../code/sets/inherited-multiset-names/sizes.out)), and another [the counts and times](../../code/sets/inherited-multiset-names/costs.py) ([output](../../code/sets/inherited-multiset-names/costs.out)).

| Matrix | Problem | Rank × ring degree | Modulus | Block size |
|-|-|-|-|-|
| $A$ of Section B | Module-SIS, hexagonal norm $2^{27.4}$ | 8 × 162 | $2^{36}$ | 651 |
| $A'$ of Section B | Module-SIS, norm $2^{19.77}$ | 5 × 162 | $2^{36}$ | 842 |
| $B_2$ | Module-SIS, norm 513 | 1 × 162 | $2^{36}$ | 802 |
| $B_3$ | SIS, norm 77 | 68 rows | $2^{36}$ | 660 |
| $A$ of Section C | Module-LWE, deviation 1, with 4,096 columns | 45 × 64 | $2^{47}$ | 625 |
| $A'$ of Section C | Module-LWE, deviation 1, with 433 columns | 37 × 64 | $2^{38.4}$ | 626 |
| The three stages of a seal's name | SIS, norms 2,153, 87 and 51 | 468, 160 and 124 rows | $2^{16}$ | 642, 652 and 654 |
| Section D, up to 1,024 paths, one repetition | Module-SIS, norm $2^{35.9}$ | 9 × 256 | $2^{38}$ | 742 |

In the first row, the hexagonal norm $2^{27.4}$ counts as a Euclidean norm of $2^{27.5}$ in a lattice of the same volume.

All our times are for one core of a Xeon 8488C. For hash calls inside a proof we use two rates. A *fast prover* takes 4.4–7.6 µs per call, which is what [our wide batch prover](../recursion/verifier-trace-batch-prover.md) takes on one large batch and on a tree of batches ([output](../../code/recursion/verifier-trace-batch-prover/tree.out)). A *slow prover* takes the 30–65 µs [measured](../../code/short-proofs/blake3-leaf-proof/rates/rates.out) for [our BLAKE3 proofs](../short-proofs/blake3-leaf-proof.md), from $2^{12}$ calls at code rate 1/4 to $2^{15}$ calls at rate 1/16.

### E.1 Inherited names

For $N_h=0,1,2$, the terms of Theorem 1′ that precede $`\varepsilon_{\Pi}`$ come to $2^{-129.8}$, $2^{-128.9}$ or $2^{-128.3}$. Under Fiat–Shamir, 7 grinding bits on $(a,\eta)$ and 2 on $y$ bring them down to $2^{-133.2}$ per query. The theorem itself covers only an interactive step. Against our step, generic quantum search finds a bad $a$ in $2^{65.5}$ queries, or $2^{69}$ with the grinding, while the same search on the folding challenges takes about $2^{67}$.

The Module-SIS term belongs to a reduction that makes at most 172 runs in expectation, for $N_h\le 2$ and $k\le 42$. Suppose that strict time $t$ solves the problem with probability at most $t/2^{190}$ for every $t$, where $2^{190}$ is the core-SVP cost of block size 651. Then Lemma 5 of the companion page bounds the term by $2^{-90}\sqrt{T}$, where $T$ is the time of one run with its checks. This bound exceeds the terms above at every $T$, and reaches 1/2 only at $T=2^{178}$.

**Units.** An operation such as a union involves three names and three slots. The table shows what it adds to a step that runs anyway, under rule R7.

| Units | Concat | Cut | Quot | Part | Union |
|-|-|-|-|-|-|
| New lists, 257 bits for each of 8,192 positions | 150 | 150 | 150 | 150 | 150 |
| Digits of the names | 18 | 20 | 18 | 20 | 18 |
| Commitments and evaluations in pages | 30 | 30 | 35 | 35 | 35 |
| Helper, gaps and digits | | | 12 | 14 | 33 |
| Hash calls for names, messages and challenges | 34 | 34 | 40 | 41 | 43 |
| The parent's products in $K$, with rule R7 | 12 | 12 | 15 | 15 | 17 |
| Total | 244 | 246 | 270 | 276 | 296 |

The items are rounded. The last is an allowance: two products for each sumcheck variable and each weighted table, or deferred term of either child, at 144 bits each, with the merge of R7 sharing the step's rounds. Helper and gap cells that an operation leaves empty are not charged. All the operations share one layout, so a step that hides its operation pays the last column. The new list alone comes to 50 units per name, so no step that creates a name comes under the companion page's target. If lists pass between strangers, who recompute a commitment rather than trust it, each input costs its 150 units of work again.

**Times.** [The prototype](../../code/sets/inherited-multiset-names/README.md) runs a step of 40 columns, with two slots and a pending output, in 79 ms, or 90 ms with the exact commitment that canonical names need ([output](../../code/sets/inherited-multiset-names/fold/times.out)). We divide its phases among the columns that they serve, and charge each item above its share. A hash call is charged its share of a binary column, and the slow prover's time for $\Pi$. With the exact commitment, this gives an estimate of 18–19 ms for a Concat, 22–24 for a Quot or Part and 24–25 for a Union, which is 4 to 5 ms more than without it. Lists chosen to use all the states of the order test add 6 ms to a Union. The range check on the new list, which inheritance avoids, would take 11 ms.

A step holds three lists. If it runs only for their sake, we estimate it takes 110–123 ms in all, with the exact commitment and its 16 binary columns priced as 379 hash calls. Its output is about 0.8 MB plus 32 bytes per element, and the decider takes 21 ms, apart from the lists.

**Competing approaches.** With sorted Merkle trees, computing a union means hashing all 8,192 elements twice, once to open the two inputs and once to build the output. Ternary trees need 8,203 calls for the same job if a leaf call holds three elements, and 12,295 if it holds two. On a fast prover this is 36–93 ms, not counting any check of the order. These counts shrink with the sets, to between $m$ and $1.5m$ calls for $m$ elements, while ours charge a full list whatever its size. So a union inside a step that runs anyway is the cheaper only from 200–300 elements in units, and from 2,100–5,700 in time on a fast prover. None of our operations sorts, so a sorted list of $m$ new and distinct elements takes $m-1$ unions, unless the final verifier recomputes its name.

[Carrying set polynomials through a hash-based proof](row-carry-set-polynomials.md) checks the same union at a marginal cost of 136–206 units. Once everything it adds to a step is counted, that becomes 822–1,987, or 508–1,141 if two unions share the step. If its prover spends 57–85 µs per unit, the first figure amounts to [17–29 ms](../../code/sets/row-carry-set-polynomials/prices.out), of which 5–18 ms is work outside the circuit. For a single query, however, the hash tree is cheaper: 9 calls, one for a leaf of three and eight for the levels above it, compared with 40 units for a lone Mem.

Digests that add are unique too, and take a union by one addition. [Bellare and Micciancio's](https://doi.org/10.1007/3-540-69053-0_13) LtHash is one, which [Clarke et al.](https://doi.org/10.1007/978-3-540-40061-5_12) extend to multisets. [Ours](blind-set-digests.md) take 2.3 or 3.8 kB rather than 32 bytes, and one step of a recursive proof with each addition. The witness that shows a value present or absent is as large as that of about 1,200 calls for the shorter digest, or 61–68 for the longer on an honestly chosen set, before overheads that depend on the proof system.

**Retries** limit how many lists a step can safely hold. The longest rows give opposite extreme digits to the cells that meet when a product wraps around. [In simulation](../../code/sets/inherited-multiset-names/norms.py), a fold stayed in range 268 times in 300 with two such lists, 30 times with three and never with four ([output](../../code/sets/inherited-multiset-names/norms.out)). A normal approximation puts the last rate near $10^{-7}$. Lists with random digits needed no retry. A retry repeats only the last phase, which takes 8 ms.

### E.2 The seal

We take $P=2^{139.3}$ and $\alpha=1.5$, which give $N_0=2^{159.8}$, $s=23.7$ and $\tau_0=75.7$, and we take $y=5.78$. The three conditions then hold for $`r_{\mathrm{i}}<2^{-9.61}`$ and $`r_{\mathrm{o}}<2^{-11.46}`$.

The matrices have $45+4$ and $37+4$ rows. We drop 13 low bits from the top rows of the first and 21 from its bottom rows, and 7 and 13 from those of the second. That leaves 82 kbit in $C'$.

**Noise.** Lemma 3 gives the thresholds $o_1,\ldots,o_4$. Let $M$ be one of the four matrices, with $t$ rows and $N$ columns. Its cells are independent and meet the hypothesis of the lemma, with $\sigma^2=1$ for discrete Gaussians of parameter $\sqrt{2\pi}$, plus $1/4$ for a random rounding. For a unit vector $x\in\mathbb{C}^t$, the form $`|x^{*}M_{\mathrm{v}}|^2`$ has $2N$ eigenvalues $d/2$, so $\mathsf{T}=\sigma^2dN$ and $\mu=1/2N$. Take a union bound over the places and over a net of $(1+2/\epsilon')^{2t}$ unit vectors at distance $\epsilon'$, which loses a factor $1/(1-\epsilon')$. For $\vartheta=2^{-128}$ the thresholds are 655, 138, 273 and 133. They give $`r_{\mathrm{i}}=2^{-9.67}`$ and $`r_{\mathrm{o}}=2^{-13.21}`$, which meet the conditions.

**Error.** Sample each coefficient of $\rho$ from a table of 16-bit probabilities, rounded down, and skip the unused strings. This gives $\mathsf{w}=3.8$. With $\mathsf{g}=12$ and $\mathsf{n}\le 2^{16}$, we get $`\varepsilon<2^{-143.9}`$, and the term $6Q^2\varepsilon$ reaches 1 at $Q=2^{70.7}$. So $\kappa$ dominates. If the outer proof system has round error $2^{-128}$, and $\kappa$ grows as in Lemma 2(b), it reaches 1 at $Q=2^{62.7}$.

**Cost.** The seal exists only as a design. We estimate its cost as Section G.4 of the companion page does for its own. The outer proof works over $\mathrm{GF}(2^{192})$ and checks the lattice equations modulo a 152-bit prime under rule K1. [A kernel](../../code/sets/inherited-multiset-names/discharge/discharge.c) proves one opening at the rank and modulus used here. It passes once over $A$, runs a sumcheck covering the equation and the norm of $z$, and links the integer sums to the committed bits. For the two openings of a full seal it needs 70 and 119 ms, and for those of a small seal, which commits to fewer bits, 68 and 70 ms ([output](../../code/sets/inherited-multiset-names/discharge/discharge.out)).

| Units, inside another step | 66 imports, 34 exports | 2 imports, 1 export |
|-|-|-|
| The two openings and their quotients | 765 | 765 |
| The parent's check of the two kernels | 1,683 | 1,525 |
| Evaluation modulo $g$ | 37 | 37 |
| Commitments, name chains and their hashes | 1,264 | 38 |
| Challenges and claimed values | 293 | 9 |
| Nodes and the table | 649 | 20 |
| Total | 4,691 | 2,394 |

The second line comes from the hash calls and field products that the kernel's verifier counts. The sixth takes every export to be a union and half the imports to be anc nodes, and counts a node both when it is made and when it is opened. An Ev record adds about eight calls, four when it is logged and four when it is opened. A seal that runs any also commits to its last out-column, which takes the place of one export.

A full seal thus costs 47 units per name. For its time we add the kernels, allowances for a pass over $A'$ and for the parent's products modulo the prime, all units at the slow prover's rate, and the 0.5 ms per column that the companion page measures for the prover's work outside the circuit. That gives 4.0–5.6 ms per name, and 0.2–0.3 s for a small seal. These figures leave out the out-of-domain values, the ten norm checks on the shorter parts of the openings, and the growth of the step that holds the seal. They also leave out the claims about the matrices, which each opening defers. The one about $A$ costs the root a pass of about 12 ms for each opening, unless steps merge such claims under rule R7, at a cost that the table does not count.

Whoever proves a full seal must receive its sets, about 29 MB, together with their salted histories. [Creating a name](../../code/sets/inherited-multiset-names/discharge/create.c) from a polynomial's coefficients takes 13 ms, most of it in the pass over the 77 MB key. The root pays that price again for each list in an anc node.

On the companion page the seal has 56 names, and its proof rewinds. At the same rates it costs 39 units and 3.0–5.2 ms per name, or 30 units and 2.5–4.5 ms when a step checks four of them ([output](../../code/recursion/accumulator-only-ranging/prices.out)). The low ends price the kernel's trees at the bits counted, about 0.9 ms per name less than as laid out, while our times take the kernels as they run. A name there is created in 2.7 ms. Compared with that, a seal without rewinding needs 20–60% more units, and its names take five times as long to create.

If $e_S$ is the root of a sorted tree, a hash path is cheaper for membership in that list. So the seal gains only on evaluation, union and difference.

### E.3 Late fingerprints

We cost non-membership at public positions, in one tree of $2^{28}$ keys of 128 bits. Take $d=256$, $d'=16$, $k=9$, a 38-bit modulus, $\ell=2$, $B=2^{12}$ and $B_e=2^{14}$. A leaf holds 16 buckets of four keys, each with one more key of overlap. Above the $2^{22}$ leaves are eleven sub-levels of arity 4, two to a level, so that $D=7$. The table gives bytes per path, bucket and address included, with $`j_{\mathrm{max}}=1024`$.

| | $j=64$ | 256 | 1,024 | Quantum queries covered |
|-|-|-|-|-|
| One repetition, $h=128$ | 13,600 | 3,920 | 1,410 | $2^{62}$ |
| Merkle multiproof, 256-bit digests | 695 | 631 | 567 | |
| Two repetitions, $h=140$ | 26,700 | 7,290 | 2,280 | $2^{126}$ |
| Merkle multiproof, 384-bit digests | 1,001 | 905 | 809 | |

The last column is where the query terms of Theorem 5 reach 1. The third row takes $\mathrm{e}^{-\varkappa}=2^{-129}$, which gives $\varepsilon_1=2^{-255.4}$, and 384-bit digests. Its Module-SIS norm is $2^{36.1}$, with block size 734 and an estimated quantum cost of $2^{194.5}$. The reduction's $4Q^2$ multiplications pass that cost near $Q=2^{96}$. Beyond that, Theorem 5 covers the row only if Module-SIS is hard for algorithms with a random oracle of their own.

So a hash tree gives the shorter proof at every batch size, and the lattice tree is huge. It holds 39 GB of names and 23 GB of rounding errors for 4.3 GB of keys, and must be rebuilt on an insertion. A prover reads 354 kB per path.

[The prototype](../../code/sets/inherited-multiset-names/fingerprints/paths.c) runs on synthetic paths of a tree with $2^{26}$ keys and no sub-levels, where the prover reads 224 kB per path. Its constants differ from those above: rank 13, ring degree 128, a 32-bit modulus, and digits and challenges that fit the 8-bit multiplications of its fold. It hashes no anchor. At $j=1024$ it proves a path in 46 µs and verifies it in 7.2 µs, and at $j=4096$ in 41 and 4.3 µs ([output](../../code/sets/inherited-multiset-names/fingerprints/paths.out)). Nearly all of the prover's time goes to folding and fingerprinting what it reads, and it finds each path's nodes side by side in memory. A prover for the larger tree reads 1.6 times as much, gathered from 62 GB. A validator spends 31 µs on an inner node and 5 µs on a leaf of 64 keys, or 0.24 µs per key.

Keys of 128 bits have a cost in either kind of tree. An attacker who has seen $T$ keys can get a key equal to one of them into our tree, so that its holder can no longer prove absence. That takes $2^{128}/T$ hashes, or about the square root of that in quantum queries.

**Inside another proof.** The messages of one path are few when counted as committed data. With no retries and $z=14.3$, so that by Lemma 15 the probability that any cell leaves its range is bounded by about $2^{-128}$, they come to 8.3, 2.4 or 0.8 units at $j=64$, 256 or 1,024. The wider ranges raise the Module-SIS norm $\beta$ from $2^{35.9}$ to $2^{36.6}$, which is still below $q$, and lower the block size from 742 to 702. Deriving the $r_i$ adds 1.75 hash calls. A ternary hash path takes 18 calls, or 14, 12.5 or 11 when the paths share nodes. So, at one unit per hash call, the folded path is the smaller from $j=31$, or from $j=41$ against shared paths. This gap is the reason to want the variant that hides the positions (Section D.2).

The count flatters it, since it omits the commitments of each round, the tie between a claim and its holder, and all the lattice arithmetic. Fingerprints also save committed bits by using more rounds of challenges, and a prover that reduces a hash path to its inputs over several rounds need commit only to those: 1,152 bytes, or 0.7 unit. In time the margin is thin against a fast prover. At $j=1024$ a shared hash path takes it 49–85 µs, and the prototype spends 46 µs on a path before any outer proof. Last, the gain goes only to whoever proves the whole batch. A single holder would have to verify the batch's proof inside its own, which takes 1,466 calls for [one of our BLAKE3 proofs](../short-proofs/blake3-leaf-proof.md), against 18 for a hash path.

## F. Lean, code and open problems

[The Lean proofs](../../lean/sets/inherited-multiset-names/README.md) check algebra and counting, and do not model extractors, oracles or reductions.

- For inherited names, they cover Lemmas 4 and 5, Lemma 6 position by position, Lemma 7(a)–(c) without the count in (b), and the clauses of Concat and Cut. They count each kind of bad challenge separately. For a route they give $(n+80)/|K|$, within the $(2n+80)/|K|$ that Theorem 1 allows. They prove the induction of Theorem 2 at the encoding of Section B.2, with the conclusions of the clauses as premises, the commitments as names and no erasure. Given an opening of each linked view, either the records are true or a link's $\bar{z}-\bar{c}s$ solves $\mathrm{MSIS}(A',2^{19.77})$. They prove Proposition 8 for steps that act exactly on the true lists, without repeats, anchors, the depth cap or Spill.
- For the seal, they check the four counts of bad challenges under the real key, given Lemma 10(b) for a distribution on a finite set. They also check the count for $c$ under the planted key, the step to a seal of least level, and Lemma 12 given Lemma 11.
- For fingerprints, they prove the counting argument of Theorem 4 for one repetition, no sub-levels and $`R''=R'_q`$, up to a kernel vector from a sent fold. They draw $r$ from a set whose differences are assumed to be units, and take the range test and the shortness of true folds as abstract predicates. They allow one try per level, and assume that true folds are short on all but a given share of the challenges.

Theorem 1′, the other lemmas and the reductions are proved on paper only.

[The code](../../code/sets/inherited-multiset-names/README.md) times the main kernels of the three constructions. These leave out checks that the theorems need, so their verifiers are not sound. The fold runs Union, Quot, Concat and a simpler partition, without names and with some clauses of Route and Order in a different form. The seal's kernel proves one opening, with stand-ins for most weights on the names. Paths are proved and verified without sub-levels. Scripts compute the sizes, counts and retry rates, and run the six forgeries of Section C.3 on a model of the seal.

Several questions remain open.

- **Both properties at once.** Can inherited names have a proof like the seal's, which never rewinds and covers quantum attackers? Can either construction be proved hiding?
- **Retries.** Can the retries of a fold, or of a full seal, be bounded for malicious sets without much larger parameters?
- **More operations.** The theorems for inherited names do not cover sorting a list, showing that it has no repeats, partitioning under a key, or evaluating its polynomial.
- **The order of a seal.** Our proof needs new names to be opened before $\zeta$. Does soundness need it?
- **Paths.** Is there a sound variant that hides the positions? Can roots chosen by the attacker be allowed, or two proofs be merged? And how does it compare with proving each path of a tree hashed by a SIS map directly? Such a path has no BLAKE3 call to prove, and may cost fewer units still.
