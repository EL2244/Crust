# Pages: carrying a polynomial between hash-based proofs without rehashing it

Tachyon, Zcash's proposed next protocol, represents a set as the polynomial whose roots are its members, so that a union is a product ([Chapter 5](../../05-sets.md)). A step of Ragu, its recursive proof system, opens a few such polynomials, with thousands of coefficients, from Pedersen commitments. How can one hash-based proof hand a polynomial to another?

The obvious way is to hash the coefficients in both circuits and compare the digests. For 8,192 coefficients of 256 bits, this *rehashing* takes 4,096 hash calls (compressions proved in a circuit) on each side. We build a *page*: a vector that one proof *stores* behind a digest for 27 hash calls, and that a later proof *loads* for 465. We prove that a load returns the stored vector, against classical attackers in the random-oracle model, for any proof system that meets the interface of Section C. A non-hiding shape of our binary-field proof system meets its two soundness conditions, which are all that this proof uses, after four changes, among them challenges from a 256-bit field (Lemma 7).

## The idea

We work with a proof system that commits to a witness and can then prove linear claims about it, with no hashing in the circuit. The value of a polynomial at a public point is linear in its coefficients, and so is each symbol of a Reed–Solomon encoding. A page is made of these two kinds of claim.

**Comparing a copy with a tree.** Arrange the vector $w$ as $k=1{,}024$ rows of $m=8$ elements, and extend each column with a Reed–Solomon code to get $n=16{,}384$ rows. Outside any circuit, build a Merkle tree with these rows as its leaves. The loader puts a copy of $w$ in its own witness and commits to it. It then opens $t$ random leaves, and proves that the encoding of its copy has the same rows there. We call this the *copy test*.

The encodings of different vectors share fewer than $k$ rows, so a wrong copy matches a random leaf with probability below 1/16. It survives $t=34$ comparisons with probability below $2^{-136}$.

**A tree that nobody has checked.** That argument trusts the tree. A malicious storer could fill the leaves from another vector, or from many, and rebuilding the tree in a circuit to check it would cost far more than rehashing. But the copy test still shows something about an arbitrary tree: a copy that matches fewer than $k$ leaves almost surely fails. And any $k$ leaves determine a vector, so at most $\binom{n}{k}$ vectors have a real chance of passing.

For a small case take $k=2$ and $m=1$. A vector is a line, and the leaves are $n$ points in the plane. However the points are placed, at most $\binom{n}{2}$ lines pass through two of them.

**Pinning one candidate.** At full size the bound is about $2^{5520}$ candidates. This looks useless, but we pay only for its logarithm. Once $w$ and the root are both fixed, the storer reads $w$ as the coefficients of one polynomial, and proves its values at $s$ random points. These *pins* single out $w$. In a field of size $2^{256}$, another polynomial of degree below $2^{13}$ takes the same value at a random point with probability below $2^{-243}$. So $s=24$ pins give $24\cdot 243=5{,}832$ bits, enough to separate $w$ from all the other candidates at once.

The storer hashes the root and the pins into a *handle*, the digest that names the page, and never opens the tree. The loader runs the copy test and proves the same pins of its copy. The test puts the copy among the candidates, and no candidate other than $w$ fits the pins. A junk tree can thus make a page impossible to load, but it cannot make the page load as something else.

One could instead keep the list of candidates short, by counting only those that match a quarter of the leaves, which is the Johnson bound for this code. In that *Johnson variant* one pin is enough, but each comparison gives two bits rather than four, so it opens 68 leaves. At this size a pin costs the loader about one hash call and an opened leaf about ten, so the long list is the better bargain.

The ingredients are known. Pins are the out-of-domain samples that [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) use in STIR. The copy test is code switching, as in [Xie, Zhang and Song's](https://eprint.iacr.org/2022/1010) Orion, and [Feneuil and Rivain](https://eprint.iacr.org/2023/1573) pay for a binomial coefficient by repetition in their degree-enforcing commitments. Section K gives a fuller account.

## The result

We call the underlying proof system the *base IOP* (interactive oracle proof). Suppose that its commitment fixes one witness, which can be extracted efficiently. Suppose also that it has round-by-round error $\varepsilon$: no single challenge rescues a false statement or a false linear claim with greater probability than that. Let each proof store or load at most $p$ pages, each a fixed linear function of its witness. Let the field have $q$ elements, and let digests have $\sigma$ bits.

Then the witnesses of any number of accepted proofs can be extracted from the oracle queries, without rewinding, and every load of a stored handle holds the stored vector, except with probability

```math
Q\cdot\max\left(\varepsilon,\ p\binom{n}{k}\Big(\frac{km-1}{q}\Big)^s,\ p\Big(\frac{k-1}{n}\Big)^t\right)+\frac{2Q(Q+1)}{2^{\sigma}}.
```

In this bound, $Q$ is the total number of oracle queries made by all parties, with each query weighted by its length. Inside the maximum, the three terms correspond to failures of the base IOP, of the pins and of the copy test, while the final term accounts for collisions and preimages of digests. The statement is a special case of Theorem 1, which additionally handles polynomial identities between pages, for example the product that proves a union. The theorem is proved on paper. Lean proves most of the counting lemmas beneath it (Section A), and the case of one store and one load with ideal challenges (Section J).

## What it costs

We compute costs at two [profiles](../../conventions.md#security-bounds). P1 has round error $2^{-128}$, and here uses BLAKE3 and a 256-bit field. P2 has $2^{-256}$, and uses Keccak and a 384-bit field. Each page aims seven bits lower, at $2^{-135}$ or $2^{-263}$, so that a proof can hold 128 of them.

The hash calls of a store or load are made by the proof's verifier, so under recursion they are proved in the parent's circuit. The total adds arithmetic and writing the vector into the witness, and its *unit* is the circuit cost of one call of that profile's hash.

| For 8,192 elements | P1 hash calls | P1 total | P2 hash calls | P2 total |
|-|-|-|-|-|
| Rehashing, on each side | 4,096 | 4,096 | 2,892 | 2,892 |
| Store | 27 | 176 | 15 | 100 |
| Load | 465 | 653 | 700 | 830 |
| Store, Johnson variant | 5 | 134 | 5 | 82 |
| Load, Johnson variant | 746 | 949 | 1,243 | 1,405 |
| Exact load (the root is checked outside the circuit) | 406 | 572 | 687 | 807 |
| Canonical load (the honest handle depends only on $w$) | 487 | 694 | 710 | 848 |

The figures are computed by [costs.py](../../code/short-proofs/stored-polynomial-oracle/costs.py), which assigns each variant the width $m$ minimizing the cost of its load. The count is explained in Section I. Each kind of P1 store and load is run at full size by [a prototype](../../code/short-proofs/stored-polynomial-oracle/page.c), whose verifier makes [these numbers of hash calls](../../code/short-proofs/stored-polynomial-oracle/page.out). The totals assume a binary field with a gate for field multiplication. With only bit gates, a P1 load costs 1,280 units instead of 653. The copy test accounts for most of the gain. Under P1, a store and a load cost 829 units together, compared with 1,083 for the Johnson variant, which pulls ahead somewhere between $2^{15}$ and $2^{17}$ elements, depending on what is counted.

Some work also happens outside the circuit. For P1, a load contributes 21 kB to the proof. Each of the storer, the loader and any party checking the root outside the circuit builds a 5.2 MB tree, and the prototype does this in 2.2 ms on a single core. With the loader's work included, we put the speedup of a load over rehashing at 3.1 to 6.0 times when the load is part of a proof that is verified in any case. When the load requires a separate proof, which then has to be verified in a circuit, the speedup shrinks to between 1.1 and 1.5 under our assumed verifier costs. Below roughly 730 elements in the first case, and below roughly 6,000 in the second, rehashing needs fewer units.

With this tree there is little left to save. A P1 load spends 374 of its hash calls on leaves and paths. Take unconstrained vectors and our target error of $2^{-135}$ per attempt, with no help from a proof of work. Then any checker in the model of Section G that always accepts honest loads needs 338 such calls in some honest run. Under the same conditions, using fewer pins could save at most 12% of our load's total.

## Where it stops

The theorem applies to any base IOP with the interface of Section C, and Lemma 7 provides one. The totals, though, follow a cost model for circuits and verifiers (Section I) and are not measurements on that system.

Under recursion a circuit computes the hash itself, and so leaves the random-oracle model. Rehashing then needs only collision resistance, on top of the usual assumption that recursive proofs can be extracted. Pages need a further assumption, which is strongest when one circuit both loads pages and verifies proofs that use them. Section H states it, and sketches a bound for quantum attackers.

A handle also does less than a Pedersen commitment. It does not hide the vector, and a load reveals $t$ rows of the encoding, and also which page was loaded. A stored handle depends on the storing proof's transcript, so that proof cannot hash it in its own circuit. And different handles may name the same vector, even in the canonical variant.

Finally, pages suit identities between whole sets. For a single lookup, a sorted Merkle tree whose root is checked outside the circuit is far cheaper: at the same size it proves membership in 14 hash calls, and exclusion in at most 28.

## A. The code, the pins and the copy test

This section has the counting arguments, with no hashing yet. It uses a general threshold $a$ for the number of leaves that a candidate must match. The main construction has $a=k$, and the Johnson variant above has $a=n/4$.

[A Lean development](../../lean/short-proofs/stored-polynomial-oracle/README.md) proves Lemma 1 for the monomial basis, Lemma 2(a), Lemma 3(a) for one point, Lemma 3(b) for all $s$ points with that counting bound, and Lemma 4. The inequality of Lemma 2(b) is `johnson` in [the Lean for another page](../../lean/short-proofs/multiplicity-code-binding/README.md), and Lemma 3(c) is proved on paper.

Let $F$ be a finite field with $q$ elements. A *code shape* $\kappa=(k,m,n,c,\xi,B)$ has $n=2^h\ge k$, distinct points $`\xi_0,\ldots,\xi_{n-1}\in F`$, a basis $`B_0,\ldots,B_{k-1}`$ of the polynomials of degree below $k$, and a depth $c\le h$ at which Merkle paths will stop. Put $K=km$ and $d=K-1$. A *page shape* adds the threshold $a$, with $k\le a\le n$, the number $t$ of opened leaves and the number $s$ of pins.

A vector $w\in F^K$ is read in two ways. For the pins it is the polynomial $`\hat{w}(Z)=\sum_{i<K}w_iZ^i`$, of degree at most $d$. For the tree it is a matrix with entries $`w_{r,j}=w_{rm+j}`$, where $`0\le r<k`$ and $`0\le j<m`$, and row $i$ of its encoding is

```math
\mathrm{Enc}(w)_i=\Big(\sum_rw_{r,j}B_r(\xi_i)\Big)_{j<m}\in F^m.
```

A malicious tree may hold anything in a leaf, or have leaves that cannot be opened at all. We describe its contents by a *partial word*, a map $f$ from $`\{0,\ldots,n-1\}`$ to $`F^m\cup\{\bot\}`$. The agreement set of $w$ and the list of candidates are

```math
\mathrm{ag}(f,w)=\{i:f(i)=\mathrm{Enc}(w)_i\},\qquad L_a(f)=\{w:|\mathrm{ag}(f,w)|\ge a\}.
```

**Lemma 1 (determination).** If $\mathrm{Enc}(w)$ and $\mathrm{Enc}(w')$ agree on $k$ rows, then $w=w'$.

*Proof.* For each column $j$, the polynomial $`\sum_r(w_{r,j}-w'_{r,j})B_r`$ has degree below $k$ and $k$ distinct roots, so it is zero. The $B_r$ are a basis, so its coefficients vanish. ∎

Lemmas 2 to 4 and Theorem 1 use nothing about the code but this lemma and linearity. So they also cover a leaf that holds several evaluations of one polynomial, provided that whole leaves are compared.

**Lemma 2 (list bounds).** Let $f$ be a partial word.

- (a) The counting bound: $|L_a(f)|\le\binom{n}{k}/\binom{a}{k}$.
- (b) The Johnson bound: if $a^2>n(k-1)$, then $|L_a(f)|\le n(a-k+1)/(a^2-n(k-1))$.

*Proof.* (a) To each $w\in L_a(f)$ assign the $k$-subsets of $\mathrm{ag}(f,w)$, of which there are at least $\binom{a}{k}$. If one subset is assigned to both $w$ and $w'$, both encodings equal $f$ on it, and $w=w'$ by Lemma 1. So each of the $\binom{n}{k}$ subsets is assigned at most once.

(b) Let $L=|L_a(f)|>0$. Choose an $a$-subset of each agreement set, and let $\nu_i$ count the chosen subsets that contain $i$. Two of them share at most $k-1$ positions, by Lemma 1. So $\sum_i\nu_i=La$ and $\sum_i\nu_i^2\le La+L(L-1)(k-1)$. The Cauchy–Schwarz inequality gives $(La)^2\le n\sum_i\nu_i^2$, and dividing by $L$ leaves $L(a^2-n(k-1))\le n(a-k+1)$. ∎

Let $\mathcal{L}$ be the bound of (a), or that of (b) if it applies and is smaller. Say that $w$ and $w'$ *meet at* $z\in F^s$ if $\hat{w}(z_j)=\hat{w}'(z_j)$ for all $j$. A store needs its pins to separate one given vector from the rest of the list. The canonical variant needs them to separate every pair in the list. The two errors are

```math
\varepsilon_{\mathrm{pin}}=\mathcal{L}\,(d/q)^s,\qquad\varepsilon_{\mathrm{can}}=\frac{\mathcal{L}^2}{2}(d/q)^s.
```

**Lemma 3 (pins).** Fix $f$, and let $z$ be uniform in $F^s$.

- (a) Fixed vectors $w\ne w'$ meet with probability at most $(d/q)^s$.
- (b) For a fixed $w$, which need not lie in $L_a(f)$, some $`w'\in L_a(f)\setminus\{w\}`$ meets $w$ with probability at most $`\varepsilon_{\mathrm{pin}}`$.
- (c) Some two distinct members of $L_a(f)$ meet with probability at most $`\varepsilon_{\mathrm{can}}`$.

*Proof.* The difference $\hat{w}-\hat{w}'$ is a nonzero polynomial with at most $d$ roots, and the $z_j$ are independent. This gives (a). Parts (b) and (c) are union bounds, over at most $\mathcal{L}$ vectors and at most $\mathcal{L}^2/2$ unordered pairs. ∎

**Position distribution.** The copy test could draw its $t$ positions uniformly. It is cheaper to spread them out, because a circuit then knows in advance which part of the tree each path runs through. Write $t=g_1+\ldots+g_u$, with each $g_e$ a power of two that is at most $n$. For *group* $e$, split the $n$ positions into $g_e$ intervals of equal length, and draw one uniform position from each. All $t$ draws are independent.

Groups of size one give plain uniform sampling. Our costs use the binary digits of $t$, as in $34=32+2$. Every grouping obeys the bound for uniform positions,

```math
\varepsilon_{\mathrm{ld}}=\Big(\frac{a-1}{n}\Big)^t.
```

**Lemma 4 (load).** Fix $f$ and $w'$.

- (a) If $w'\notin L_a(f)$, all $t$ positions lie in $\mathrm{ag}(f,w')$ with probability at most $`\varepsilon_{\mathrm{ld}}`$.
- (b) If $f=\mathrm{Enc}(v)$, then $`L_a(f)=\{v\}`$.

*Proof.* (a) The agreement set has density at most $\alpha=(a-1)/n$. In a group of size $g$, let $\alpha_1,\ldots,\alpha_g$ be its densities in the $g$ equal intervals. Their mean is at most $\alpha$, so their product is at most $\alpha^g$, by the inequality of arithmetic and geometric means. The groups are independent.

(b) The vector $v$ agrees on $n\ge a$ rows. Any member of the list agrees with $\mathrm{Enc}(v)$ on $a\ge k$ rows, and so equals $v$ by Lemma 1. ∎

## B. The hash model

Lemmas 3 and 4 need the word $f$ to be fixed before the challenges are drawn, but all that a prover sends is a root. This section shows that, in the random-oracle model, everything beneath a digest is settled from the moment that the digest is first used.

There are two independent random oracles. The *digest oracle* $H$ maps an input (tag; pointers; data) to $\sigma$ bits. *Pointers* are $\sigma$-bit strings that the protocol reads as digests, such as the children of a Merkle node. The tag fixes the number of pointers and the length of the data. The *challenge oracle* $G$ maps (label, $\delta$), where $\delta$ is one pointer, to a stream of uniform bits. Write $\Gamma(\delta)$ for the family of all streams $G(\cdot,\delta)$. Reading any part of $\Gamma(\delta)$ is a query.

We take $q$ to be a power of two, so that field elements, like positions, are exactly uniform. Over any other field, draw the evaluation points from a fixed subset whose size $q'$ is a power of two. Lemma 3 and Theorem 1 then hold with $q'$ in place of $q$.

Each query has an integer *cost* of at least one, the number of blocks that it processes, and at most three pointers per block. $Q$ bounds the total cost of all distinct queries. A long input may be hashed as one query, as in a sponge. Or it may be hashed as a chain, whose step $e$ has the tag (tag, $e$), the previous output as a pointer and one block of input. Both fit the model, and $H(\ldots)$ below denotes either. Treating a sponge or a tweaked compression function as these oracles is the usual heuristic.

The *log* lists the distinct queries in order, and an *entry* is an $H$-query with its answer. Two accidents could change what a digest stands for. The event $\mathsf{Col}$ is a collision: two entries have the same answer. The event $\mathsf{Inv}$ is an inversion: the answer of an entry equals a pointer of the same query, or of an earlier query to $H$ or $G$.

**Lemma 5 (collisions and inversions).** $\Pr[\mathsf{Col}\vee\mathsf{Inv}]\le 2Q(Q+1)/2^{\sigma}$.

*Proof.* For each $`b\in\{1,\ldots,Q\}`$, at most one query brings the cumulative cost to exactly $b$. If it is an $H$-query, its answer is uniform given the past, and must avoid at most $b-1$ earlier answers and at most $3b$ pointers. Summing $4b/2^{\sigma}$ over $b$ gives the bound. ∎

The *closure* $\mathrm{Cl}(\delta)$ of a string $\delta$, in a given log, is what one reaches from $\delta$ by following pointers. It is the smallest set of entries that contains every entry with answer $\delta$, and every entry whose answer is a pointer of a member.

**Lemma 6 (freezing).** Suppose that neither event occurs.

- (i) A string is the answer of at most one entry.
- (ii) An entry whose answer is a pointer of a query precedes that query.
- (iii) If $\delta$ is a pointer of the $j$-th query, then $\mathrm{Cl}(\delta)$ is the same in the log of the first $j-1$ queries and in every longer log.

*Proof.* Parts (i) and (ii) restate the events. For (iii), take the first query $j'\ge j$ at which the closure grows. The new entry belongs to the new closure, since otherwise that closure would consist of old entries and equal the old one. So its answer is either $\delta$, which is a pointer of query $j\le j'$, or a pointer of a member, which is an entry at or before $j'$. Both cases are $\mathsf{Inv}$. ∎

**The page tree.** For a word $f$ with all rows defined, leaf $i$ has the label $`H(\mathrm{leaf},\kappa,i;\ ;f(i))`$. For $`c\le e<h`$, the node at depth $e$ and position $i$ has the label $H(\mathrm{node},\kappa,e,i;\text{left},\text{right})$. Paths overlap near the top of a tree, so we stop them at depth $c$. The $2^c$ labels there are the *cap*, and the root is $H(\mathrm{cap},\kappa;\text{the cap})$. An *opening* of some rows gives the cap, the rows and their sibling labels, from which the verifier recomputes the root.

Write $`\mathrm{Com}_{\kappa}(w)`$ for the root when $f=\mathrm{Enc}(w)$. It is deterministic, and is not keyed by any statement. Write $`\mathrm{Pub}(v)=H(\mathrm{pub},K;\ ;v)`$ for the plain hash of a vector.

**Parsing.** Any string $rt$ now defines a partial word. Let $`f_{rt}(i)=u`$ if $\mathrm{Cl}(rt)$ contains all the entries of an accepting opening of $u$ at position $i$ under the shape $\kappa$, and let $`f_{rt}(i)=\bot`$ otherwise. This is well defined, since by Lemma 6(i) there is only one walk from $rt$ towards position $i$. In the same way, a digest *parses* to the unique input with the expected tag whose entries all lie in its closure, if there is one.

## C. The base IOP

We need little from the base IOP. It must commit to its witness first and accept linear claims afterwards, so that the pins and positions can be drawn in between. And it must be sound round by round, in the sense of [Canetti et al.](https://eprint.iacr.org/2018/1004): a transcript for a false statement starts out *doomed*, and stays so unless some challenge is lucky.

Formally, the base IOP is a public-coin interactive oracle proof for a relation $`R_{\iota}(x,W)`$, with an index $\iota$ that describes the circuit, a statement $x$ and a witness $W\in F^N$. Its *commit phase* has the transcript $\tau_0$, and ends with a prover message. Its *proof phase* takes as input $\tau_0$ and a list $C$, of bounded length, of linear claims $\langle g,W\rangle=y$. The proof phase has at least one challenge, and its last prover message is read in full.

We assume that the following hold for arbitrary oracle strings, with parameters $\varepsilon$ and $\ell$.

- **(H1) A short list of witnesses.** There is a set $\Lambda(\tau_0)\subseteq F^N$, computable from $\tau_0$ in time $`T_{\Lambda}`$, and a predicate *ambiguous* on the challenges of the commit phase. For every prefix, the next challenge is ambiguous with probability at most $\varepsilon$. If no challenge of $\tau_0$ is ambiguous, then $|\Lambda(\tau_0)|\le\ell$.
- **(H2) Round-by-round soundness.** There is a predicate *doomed* on $(\tau_0,C,\tau)$, where $\tau$ is a prefix of the proof phase that is empty or ends with a challenge. (a) The empty prefix is doomed if no $W\in\Lambda(\tau_0)$ satisfies $`R_{\iota}(x,W)`$ and all the claims in $C$. (b) For a doomed prefix and every next message, the next challenge leaves the doomed set with probability at most $\varepsilon$. (c) If the prefix that ends with the last challenge is doomed, the verifier rejects every last message.
- **(H3) Completeness.** An honest prover whose $W$ satisfies the relation and the claims is accepted.

For example, suppose that the prover sends its witness oracle and then answers one out-of-domain point. Let $\Lambda$ hold the witnesses in the oracle's decoding list that fit the answer, and call the point ambiguous if two members of that list agree on it. Then $\ell=1$, and Lemma 4.5 of [STIR](https://eprint.iacr.org/2024/390) bounds the probability of ambiguity.

If a system defers a check to an *accumulator* (a running claim that gets decided only at the end), it fails (H2c), and Theorem 1 does not reach it (Section H).

### A base IOP that meets the interface

We start from a plain shape of [our binary-field IOP](../zero-knowledge/hiding-binary-iop.md) and use the notation of its Sections 3 and 4. In that IOP the witness is a table $\mathbf{W}$ of words of $`\mathsf{K}=\mathrm{GF}(2^{64})`$, arranged in $2^{\mathrm{nb}}$ blocks of 256 words. The first oracle, $u$, is an interleaved Reed–Solomon encoding of that table, and the tables whose encodings are close to $u$ make up the list $\Lambda(u)$, of at most $L_0$ members. Steps 1 to 7 reduce the circuit to one linear claim about $\mathbf{W}$, which steps 8 to 11 prove. Our version differs in four ways.

1. *Field.* Challenges now range over $F$, the field of the pages, an extension of $\mathsf{K}$ of degree $e$ with the basis $1,y,\ldots,y^{e-1}$. P1 sets $e=4$ (on that page it is 3). In $W\in F^N$, each element packs $e$ words of $\mathbf{W}$ as its coordinates in this basis. A linear claim about $W$ with weights $g_i$ is thus a claim about $\mathbf{W}$ in which coordinate $a$ of element $i$ carries the weight $g_iy^a$.
2. *Commit phase.* After sending $u$, the prover receives a uniform $\zeta_0\in F$ and replies with $y_0$. Claim 0 asserts that $\langle\mathbf{W},\mathrm{ten}(\zeta_0)\rangle=y_0$; here $\mathrm{ten}$ runs over all $\mathrm{nb}+8$ bits of a word's index.
3. *Proof phase.* Once a first message, possibly empty, has been sent, the verifier draws $\rho$, and steps 1 to 11 follow. As these steps end with a challenge, the last message is empty. In step 7 the verifier draws, along with $(\sigma,\sigma')$, a uniform vector $\eta$ over $F$. It adds claim 0 and the claims of $C$ to the equation with which that step ends, multiplying them by distinct nonconstant monomials in $\eta$ of degree at most $2^{31}$.
4. *Zone for pages.* The first $2^j$ blocks may make up a zone of data. The bit constraints skip this zone, as they do the zone of a hiding shape, and the glue is allowed to read it.

**Lemma 7 (a base IOP).** This IOP meets (H1) and (H2) with $\ell=1$, with $`T_{\Lambda}`$ polynomial, and with $\varepsilon$ the largest of $`\binom{L_0}{2}(2^{\mathrm{nb}+8}-1)/q`$ and the errors in Theorem 1 of that page at $q=|F|$. It meets (H3) if its query rounds have no check bits and its verifier omits the test that the challenges of steps 10 and 11 are nonzero.

*Proof.* (H1). Let $\Lambda(\tau_0)$ hold the members of $\Lambda(u)$ that satisfy claim 0, and call $\zeta_0$ ambiguous if two members of $\Lambda(u)$ have the same inner product with $\mathrm{ten}(\zeta_0)$. Entry $p$ of $\mathrm{ten}(Z)$ has degree exactly $p$, so different tables give different polynomials of degree below $2^{\mathrm{nb}+8}$. A union bound over the pairs gives the first error. The $R$ rows of $u$ are words over $\mathsf{K}$ at points of $\mathsf{K}$, so together they are one Reed–Solomon word over the extension of $\mathsf{K}$ of degree $R$. The threshold $A_0$ is above the Johnson bound by the factor $1+1/(2M)$, and the Guruswami–Sudan algorithm finds $\Lambda(u)$ in time polynomial in $n_0$, $M$ and $R$.

(H2). The proof of Theorem 1 there names a set of bad challenges for each prefix. It shows that in an accepted transcript with no bad challenge, a chain of live candidates leads back to a valid member of $\Lambda(u)$. It uses only that $F$ is an extension of $\mathsf{K}$ with $q$ elements. It also covers a zone of data: with no mask, the ring switch has weight zero there, so the zone's words enter only through the glue and the added claims, whose weights the proof takes as arbitrary. We run it again with one addition: until the challenge of step 7, a candidate is live only if it also satisfies claim 0 and $C$.

A candidate that violates one of these claims stays dead until that challenge, and for the others nothing changes. After it, live means that the combined equation holds. The error of that equation is $`E(\sigma,\sigma')+\sum_i\eta^{\alpha_i}\Delta_i`$, where $E$ is the error without the claims and $\Delta_i$ is the error of claim $i$. If some $\Delta_i$ is nonzero, then for fixed $(\sigma,\sigma')$ this is a nonconstant polynomial in $\eta$ of degree at most $2^{31}$, and it vanishes with probability at most $2^{31}/q$. Otherwise it is $E$, which has the same bound, so the error $2^{31}L_0/q$ of that round stands. The later steps treat the weights of the claim as arbitrary.

Call a prefix doomed if no member of $\Lambda(\tau_0)$ satisfies the relation and $C$, and none of its challenges is bad. Then (a) and (b) hold by definition. For (c), an accepted transcript with no bad challenge leads back to a valid member of $\Lambda(u)$ that satisfies claim 0 and $C$. That member is in $\Lambda(\tau_0)$, so the prefix was not doomed.

(H3). The honest oracle is a codeword, and the added claims are true. In a plain shape, the verifier rejects an honest prover only through the check bits and that test. ∎

The lemma depends on Theorem 1 of that page, and through it on mutual correlated agreement at the Johnson radius. It is proved on paper. (H1) and (H2) hold with check bits too, and in the compiled proof the honest prover fails to find a nonce for them only with probability $e^{-256}$ per round. If check bits are included, the levels of the shapes on that page for $2^{11}$ and $2^{14}$ blocks [yield](../../code/short-proofs/stored-polynomial-oracle/base_iop.py) $\varepsilon\le 2^{-128}$ at $q=2^{256}$. It is the query rounds that set this figure, and all other errors are under $2^{-199}$. In practice, list decoding is not needed either. If $\zeta_0$ is not ambiguous, the extractor of that page recovers the unique member of $\Lambda(\tau_0)$ from an accepted transcript with no bad challenge, in quasi-linear time.

If all 64 rows are used, a block holds 64 elements of $\mathrm{GF}(2^{256})$, and 8,192 elements fill 128 blocks, matching the count in Section I. Should they fill a subcube, the weights of our claims factor over the bits of the index, letting the verifier evaluate them as products. [Arnon, Chiesa, Fenzi and Yogev's](https://eprint.iacr.org/2024/1586) WHIR is analyzed round by round and also proves linear claims about a committed polynomial, and the same argument should work for a sumcheck-based argument over it.

## D. The construction

The index $\iota$ fixes the relation and at most $p$ *slots*, one for each page operation. A slot has a type, a page shape and a fixed $F$-linear map $A:F^N\to F^K$, and its vector is $w=AW$. The main types are store and load, and we describe three variants after them.

The proof is the base IOP compiled as by [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). Its oracles are replaced by the roots of Merkle trees under $H$ with position tags, and its challenges come from a chain of transcript states. Roots and handles always enter the chain as pointers.

1. The first state is $`st_0=H(\mathrm{init},\iota;\ \text{one digest per slot};\ x)`$. The digest is the root $rt$ for a store, and the handle $hd$ for a load.

2. A prover message $\mu$ in round $e$ gives the next state, $`st'=H(\mathrm{abs},\iota,e;\ st,\text{roots in }\mu;\ \text{rest of }\mu)`$. The challenge that follows it is $G(\mathrm{coin},st')$. Let $\omega$ be the state at the end of the commit phase.

3. The challenges for pages come from $\omega$. They are the pin points $z=G(\mathrm{pin},\omega)$, read as field elements $z_1,z_2,\ldots$; the positions $I=G((\mathrm{pos},\text{slot number}),\omega)$ for each slot that opens rows; and a point $\zeta=G(\mathrm{id},\omega)\in F$ for the identities below. The verifier always queries $G$ at $\omega$.

4. Each slot adds claims to $C$.

   - **Store.** The prover sends the pin values $y\in F^s$, and claims that $\hat{w}(z_j)=y_j$. The verifier computes and *emits* the handle $`hd=H(\mathrm{hd},\kappa,a,t,s;\ rt,\omega;\ y)`$. It opens nothing in the tree of $rt$. The honest root is $`\mathrm{Com}_{\kappa}(w)`$.
   - **Load.** The prover sends the handle's contents $(rt,\omega',y)$, and an opening of the rows $u_i$ for $i\in I$. The verifier checks that $`hd=H(\mathrm{hd},\kappa,a,t,s;\ rt,\omega';\ y)`$, checks the opening under $rt$, and recomputes the storer's points $z'=G(\mathrm{pin},\omega')$. The claims are that $`\hat{w}(z'_j)=y_j`$, and that $`\mathrm{Enc}(w)_i=u_i`$ for $i\in I$.

5. The proof phase of the base IOP runs on $(\tau_0,C)$. Its first message also absorbs the emitted handles. The rows $u_i$ need not be absorbed, because $rt$ already fixes them.

All the claims are linear in $W$. So completeness follows from (H3), when the roots are honest and the loader uses the stored vector. A proof that only forwards a page copies one digest.

The order is what makes this sound. The state $\omega$ depends on both the page's root and the committed witness, so neither can be chosen to suit $z$ or $I$. Proposition 1 shows how our scheme can fail without these dependencies (cases 1 to 4), or without the absorbing in step 5 (case 10).

**Identities.** To compute with pages, the index may fix polynomials $\Phi(Y_1,\ldots,Y_b,Z)$, which may depend on $x$, and require that $`\Phi(\hat{w}_1(Z),\ldots,\hat{w}_b(Z),Z)`$ be zero. Each $w_i$ is a slot's vector or an *auxiliary* vector, a fixed linear function $AW$ that has no handle. Let $D$ bound the degree of $`\Phi(\hat{w}_1(Z),\ldots,\hat{w}_b(Z),Z)`$ for all values of these vectors, with $D=0$ if there is no identity.

The prover sends $e_1,\ldots,e_b$ and claims that $`\hat{w}_i(\zeta)=e_i`$, and the verifier checks that $\Phi(e_1,\ldots,e_b,\zeta)=0$. The $e_i$ are absorbed with the handles in step 5.

**Exact load.** If the root has been recomputed from a vector outside the circuit, the list has one member and pins are unnecessary. An exact load has $a=k$ and $s=0$, and its digest in step 1 is $rt$. It consists only of the opening under $rt$ and the claims about rows.

**Canonical slot.** An emitted handle depends on $\omega$, so the storer's witness cannot contain it. A proof that must hash its own output, into a header for instance, needs an exact load, one step of delay, or a handle that is known in advance. A canonical slot provides such a handle by drawing the pin points from the root alone. It is a load with $`hd=H(\mathrm{can},\kappa,a,t,s;\ rt;\ y)`$ and $z'=G(\mathrm{can},rt)$, so the honest handle is a function of $w$.

The points are now known before the witness is committed, so pins alone no longer bind the producer. Producer and consumer therefore run the same procedure, copy test included, and the pins must separate every pair of candidates. At P1 this takes 46 pins rather than 24.

**Export and public store.** Someone who holds a vector $v$ and a stored handle's contents $(rt,\omega,y)$ can *export* the page, confirming that it holds $v$. They check outside the circuit that these contents hash to the handle, that $`rt=\mathrm{Com}_{\kappa}(v)`$, and that $y_j=\hat{v}(z_j)$ at $z=G(\mathrm{pin},\omega)$.

A page that will only be exported needs no tree. A *public store* is a store with $s=1$, the handle tag $(\mathrm{hdp},K)$ and the honest root $\mathrm{Pub}(w)$. Its export checks that the contents hash to the handle, that the pin holds, and that $rt=\mathrm{Pub}(v)$. This binds a long public input to a proof with one evaluation, and without hashing the input in the circuit.

## E. The security game and main theorem

A store and its load are in different proofs, so the game lets one adversary produce any number of proofs together, and asks that their witnesses be consistent.

**Game (page consistency).** The adversary has access to $H$, $G$ and any oracles independent of them, and it includes all the honest provers. It outputs any number of proofs, and lists any number of pairs (shape, $v$), which stand for the vectors that someone checks outside a circuit. The challenger runs the verifier on every proof, and computes $`\mathrm{Com}_{\kappa}(v)`$ or $\mathrm{Pub}(v)$ for every pair. It also runs the export check on any contents that the adversary supplies for an emitted handle and a listed $v$. $Q$ counts the cost of both parties. A deterministic extractor then reads the log and outputs a witness $W$ for every accepted proof.

The adversary wins if any of the following holds among the accepted proofs.

- **(W0)** An extracted $W$ is missing, or violates the relation or a claim.
- **(W1)** A store emits $hd$, a load consumes the same $hd$, and their vectors differ.
- **(W2)** A load, exact load or canonical slot has the root $`\mathrm{Com}_{\kappa}(v)`$ for a listed $v$ of the slot's code shape, and its vector is not $v$.
- **(W3)** A store or public store passes the export check for a listed $v$, and its vector is not $v$.
- **(W4)** Two canonical slots have the same handle and different vectors.
- **(W5)** Some $`\Phi(\hat{w}_1,\ldots,\hat{w}_b,Z)`$ is not the zero polynomial.

**Theorem 1 (page consistency).** Let the base IOP meet (H1) and (H2). Let $`\varepsilon_{\mathrm{pg}}`$ be the largest error of a slot in any index, where a store has error $`\varepsilon_{\mathrm{pin}}`$, a load, exact load or canonical slot has $`\varepsilon_{\mathrm{ld}}`$, and a public store has $d/q$. Let each code shape have at most one page shape among the canonical slots, and let $`\varepsilon_{\mathrm{can}}`$ be the maximum over these shapes, or zero if there is none. Then in the model of Section B every adversary wins with probability at most

```math
Q\,\varepsilon^{\ast}+\frac{2Q(Q+1)}{2^{\sigma}},\qquad\varepsilon^{\ast}=\max\big(\varepsilon,\ \ell\,(p\,\varepsilon_{\mathrm{pg}}+D/q),\ \varepsilon_{\mathrm{can}}\big).
```

For each accepted proof, the extractor parses the log, computes $\Lambda$ once in time $`T_{\Lambda}`$ and tests at most $\ell$ witnesses.

The extractor never decodes a page tree, since each vector comes out of its own proof's witness. The enormous list appears only in a union bound, and $\mathcal{L}$ multiplies no error of the base IOP. Nor is there a factor for the number of proofs, and a store and its load need not be child and parent. Excluding (W0) gives knowledge soundness when $`T_{\Lambda}`$ is feasible, and soundness otherwise. The bound in the opening is the case $\ell=1$, $a=k$, $D=0$, with only stores and loads.

The game does not promise that a stored handle can be loaded, or that a vector has only one canonical handle (Proposition 1, case 9). And (W1) speaks only of handles that an accepted store emitted, so an application must check that each loaded handle is one of these (case 8).

*Proof.* We trace every win to a collision, an inversion or one unlucky challenge. The care goes into arranging that each challenge is drawn after the things that it tests are fixed.

**Order of sampling.** An adversary may ask for a late challenge before an early one, or may never ask for $z'$, so we impose an order in the analysis. Sample $H$ lazily, and stop at the first $\mathsf{Col}$ or $\mathsf{Inv}$. When a $G$-query with pointer $\delta$ arrives, *reveal* $\Gamma(\delta')$ for every string $\delta'$, not yet revealed, that is $\delta$ or a pointer of an entry of $\mathrm{Cl}(\delta)$. Take first the strings that are no entry's answer, and then the others, in the order of their entries in the log. This does not change the distribution of the game, and it adds no pointer, so Lemma 5 still applies.

Three facts hold when $\Gamma(\delta')$ is revealed. First, it is uniform given everything sampled so far. Second, $\delta'$ is a pointer of the current or an earlier query, so $\mathrm{Cl}(\delta')$ is final by Lemma 6(iii). Third, every pointer $\delta''$ inside $\mathrm{Cl}(\delta')$ has already been revealed. Indeed, $\delta''$ is also inside $\mathrm{Cl}(\delta)$, and either it has no entry, or its entry precedes that of $\delta'$, by Lemma 6(ii) along the chain of entries between them.

**Parsed transcripts.** A string *parses as a state* if its closure contains the whole chain back to some $st_0$, and every absorbed handle parses with the tag of its slot. The closure and the revealed values then determine $\iota$, $x$, all messages, all earlier challenges, the base IOP's oracles (with undefined positions read as zero) and the words $`f_{rt}`$. They determine the points $z'$ too, since $\omega'$ and $rt$ are pointers in the closure.

For a state of the proof phase they also determine $C$, where the claim about row $i\in I$ has the value $`f_{rt}(i)`$, or zero if that is $\bot$. All parsed objects are final, so the states of one chain parse to extensions of one another.

**Bad reveals.** The reveal of $\Gamma(\delta)$ is *bad* in four cases. The tag of the unique entry with answer $\delta$ selects at most one of them, which is why $\varepsilon^{\ast}$ is a maximum rather than a sum.

- **(B1)** $\delta$ parses as a state of the commit phase before $\omega$, and its challenge is ambiguous. This has probability at most $\varepsilon$, by (H1).
- **(B2)** $\delta$ parses as a state $\omega$ with $|\Lambda(\tau_0)|\le\ell$, and some $W\in\Lambda(\tau_0)$ is lucky in one of these ways:
  - for a store, a member of $`L_a(f_{rt})\setminus\{w\}`$ meets $w$ at $z$;
  - for a public store, $rt$ parses to some $v\ne w$ that meets $w$ at $z_1$;
  - for a slot that opens rows, $`w\notin L_a(f_{rt})`$ and yet $`I\subseteq\mathrm{ag}(f_{rt},w)`$;
  - the first $\Phi$ that is nonzero on $W$ vanishes at $\zeta$.

  The set $\Lambda(\tau_0)$ and the words are fixed before the reveal. So Lemmas 3 and 4(a) and a count of roots bound the probability by $`\ell(p\varepsilon_{\mathrm{pg}}+D/q)`$.
- **(B3)** $\delta$ parses as a state of the proof phase, the prefix before its last message is doomed, and the challenge leaves the doomed set. This has probability at most $\varepsilon$, by (H2b).
- **(B4)** $\delta$ is the answer of the entry that finishes hashing a cap of code shape $\kappa$, and two distinct members of $`L_a(f_{\delta})`$ meet at $G(\mathrm{can},\delta)$, for the canonical page shape of $\kappa$. This has probability at most $`\varepsilon_{\mathrm{can}}`$, by Lemma 3(c).

Only answers of entries can have bad reveals, each is revealed once, and there are at most $Q$ entries. So a bad reveal occurs before the stop with probability at most $Q\varepsilon^{\ast}$. From now on assume that there is no $\mathsf{Col}$, no $\mathsf{Inv}$ and no bad reveal. We show that the adversary cannot win.

**Extraction, and (W0).** Take an accepted proof, and a state at which its verifier queries $G$. All the verifier's queries are in the final log. So the entries of the chain, handles and openings that hang below this state lie in its final closure, which equals its closure at the reveal. Each such state therefore parsed at its reveal, and by Lemma 6(i) it parsed to the values in the proof. Every opened symbol of a base oracle equals the parsed symbol. Every opened row has $`u_i=f_{rt}(i)\ne\bot`$, so the verifier's list of claims is the parsed $C$.

The base IOP's verifier thus accepts the parsed transcript, and by (H2c) the last prefix is not doomed. Since (B3) did not occur, backward induction shows that the empty prefix is not doomed either. So by (H2a) some $W\in\Lambda(\tau_0)$ satisfies the relation and $C$, and the extractor outputs the first one. It needs only the final log, which holds every challenge that the verifier read. Since (B1) did not occur, $|\Lambda(\tau_0)|\le\ell$, and so this $W$ is lucky in none of the ways of (B2).

**Every copy is a candidate.** For a slot that opens rows, the claims give $`\mathrm{Enc}(w)_i=u_i=f_{rt}(i)`$ for all $i\in I$. Since (B2) did not occur, $`w\in L_a(f_{rt})`$.

**(W1).** Both verifiers computed $hd$, so by Lemma 6(i) their shapes and their triples $(rt,\omega,y)$ are equal, and $z'=z$. The word $`f_{rt}`$ is final at both reveals, and hence the same. The loaded $w'$ lies in $`L_a(f_{rt})`$, and the claims give $\hat{w}'(z_j)=y_j=\hat{w}(z_j)$. Since (B2) did not occur at the store's $\omega$, we have $w'=w$.

**(W2).** The challenger's entries for $`\mathrm{Com}_{\kappa}(v)`$ lie in the final closure of $rt$, so $`f_{rt}=\mathrm{Enc}(v)`$ already at the reveal. The slot's vector is a candidate, and by Lemma 4(b) the only candidate is $v$.

**(W3).** The export check and the store's verifier both computed the handle, so by Lemma 6(i) the checked shape and contents are the store's. As for (W2), either $`L_a(f_{rt})=\{v\}`$ or, for a public store, $rt$ parses to $v$. The export check and the claims show that $v$ meets $w$ at $z$. Since (B2) did not occur, $v=w$.

**(W4).** Equal handles have the same shape, $rt$ and $y$. The accepted opening shows that $rt$ is the hash of a cap. Both vectors lie in $`L_a(f_{rt})`$, and they meet at $G(\mathrm{can},rt)$. Since (B4) did not occur, they are equal.

**(W5).** The claims give $`e_i=\hat{w}_i(\zeta)`$, so every checked polynomial vanishes at $\zeta$. Since (B2) did not occur, all of them are zero. ∎

*Grinding* makes each draw of the positions cost the prover a small proof of work, so that fewer leaves need to be opened.

**Corollary 1 (grinding).** Change the scheme as follows. The prover sends a nonce, and the verifier checks that $`\tilde{\omega}=H(\mathrm{grind},\iota;\ \omega;\ \text{nonce})`$ starts with $\theta$ zero bits. Positions are drawn from $\tilde{\omega}$ in place of $\omega$, and the first message of the proof phase absorbs $\tilde{\omega}$ as a pointer. Then Theorem 1 holds with $`2^{-\theta}\varepsilon_{\mathrm{ld}}`$ in place of $`\varepsilon_{\mathrm{ld}}`$.

*Proof.* Let a state of the proof phase parse only if its $\tilde{\omega}$ parses with the $\omega$ of its own chain. Move the clause about rows from (B2) to a new case: $\delta$ is the answer of a grind entry and starts with $\theta$ zero bits, the entry's pointer parses as a state $\omega$ with $|\Lambda(\tau_0)|\le\ell$, and the clause holds for the positions in $\Gamma(\delta)$.

Everything else in the clause is fixed before the reveal. So its conditional probability is at most $`\ell p\varepsilon_{\mathrm{ld}}`$ if $\delta$ starts with the zero bits, and zero otherwise. The probability of a bad reveal is at most the expected sum of the conditional bounds over all entries. A new grind entry has the zero bits with probability $2^{-\theta}$ given the past, so it adds at most $`2^{-\theta}\ell p\varepsilon_{\mathrm{ld}}`$. The rest of the proof is unchanged. ∎

We can now return to sets. One identity between three pages proves a union or a difference, depending on which two are the inputs.

**Corollary 2 (union and difference).** For a multiset $S$ let $`P_S=\prod_{u\in S}(Z-u)`$. Take $\Phi=Y_1Y_2-Y_3$ and $D=2d$, and suppose that the adversary does not win.

- If $`\hat{w}_1`$ and $`\hat{w}_2`$ are nonzero scalar multiples of $`P_{S_1}`$ and $`P_{S_2}`$, then $`\hat{w}_3`$ is a nonzero scalar multiple of $`P_{S_1+S_2}`$.
- If $`\hat{w}_2`$ and $`\hat{w}_3`$ are nonzero scalar multiples of $`P_{S_2}`$ and $`P_{S_3}`$, then $S_2\subseteq S_3$, and $`\hat{w}_1`$ is a nonzero scalar multiple of $`P_{S_3-S_2}`$.

*Proof.* Since (W5) does not hold, $`\hat{w}_1\hat{w}_2=\hat{w}_3`$ in $F[Z]$. Both statements follow from unique factorization. ∎

Membership in such a set is one evaluation. At a point given in the statement $x$, that is one more linear claim. At a private point it is not a public claim, and it costs $K$ products inside the relation, which is 256 units for 8,192 elements at P1.

An identity that involves private values, and is checked through a second oracle after a challenge, needs no new theorem. Put the identity into $`R_{\iota}`$, keep all the page vectors in $W$, and let the proof phase of the base IOP draw the challenge and commit to the second oracle. Then (H2) and (W0) cover it.

## F. Conditions that cannot be dropped

A P1 load makes only $24+34\cdot 8=296$ linear claims about a vector of 8,192 elements. A prover who learned those claims before committing could solve for a change that none of them sees. In general, any set of fewer than $K$ linear functionals on $F^K$ has a common zero $\gamma\ne 0$, which we call a *kernel vector* for them. Most of the attacks below, on weakened forms of our own scheme, are this one step of linear algebra.

Propositions 1 and 2 are about *unconstrained* vectors: the relation puts no condition on them, and the prover chooses each slot's vector independently. Both also suppose that an honestly committed $W$ has $`\Lambda(\tau_0)=\{W\}`$, so that the extracted vectors are the committed ones. They do not cover a relation that forces the polynomials to split into linear factors.

**Proposition 1 (dropping a condition).** Let the vectors be unconstrained, and let $`s+tm<K`$. Cases 1 to 7 and 10 each change the scheme, and an efficient adversary then wins with probability one. Cases 8 and 9 are limits of the unchanged scheme.

1. *The pin points do not depend on the committed vector.* Set $rt=\mathrm{Com}(w')$, compute $z$, and take a kernel vector $\gamma$ for the $s$ evaluations. Store $w'+\gamma$, and load $w'$.

2. *The pin points do not depend on the root.* Commit to $w$, and compute $z$ and $\gamma$ as before. Store $w$ under $rt=\mathrm{Com}(w+\gamma)$, and load $w+\gamma$.

3. *The positions do not depend on the committed copy.* Take a kernel vector for the $s$ evaluations and the $tm$ entries of the opened rows. Load $w+\gamma$ from an honest store of $w$.

4. *In an exact load, the positions do not depend on the root.* Commit to $w'$, compute $I$, and take a kernel vector for the entries of the opened rows. Present $v=w'+\gamma$ for the check outside the circuit, with $rt=\mathrm{Com}(v)$.

5. *The shape is neither bound nor checked.* Suppose that no tag names $\kappa$, not even the handle's, and that the loader accepts $k'$ rows on the same $n$ points, with the basis extended and $k'm>nm+s$. This has $k'>n$, so it is not a code shape. Some nonzero $\gamma\in F^{k'm}$ vanishes on all $nm$ entries of the encoding and on the $s$ evaluations. Pad $w$ with zero rows, and load $w+\gamma$, which differs from the padded $w$.

6. *There are no pins, and the root is unchecked.* Store $w$ under $\mathrm{Com}(w')$, and load $w'$.

7. *The stored vector is not a linear function of committed data.* Suppose that it is the uncommitted output of a circuit that the adversary chooses, and that this circuit can recompute $\omega$ from a short committed input, using the concrete hash. Fix $w'$ and $rt=\mathrm{Com}(w')$. The circuit computes $z$ and outputs the coefficients of $\hat{w}'+\prod_j(Z-z_j)$, and the page then loads as $w'$. This is the pattern of [Khovratovich, Rothblum and Soukhanov's](https://eprint.iacr.org/2025/118) attacks on Fiat–Shamir.

8. *A handle that no accepted proof emitted means nothing.* Take any $w'$ and any string $\omega'$, and let $z'=G(\mathrm{pin},\omega')$. The handle with the contents $(\mathrm{Com}(w'),\omega',\hat{w}'(z'))$ loads as $w'$.

9. *One path into an unchecked root proves nothing.* Replace row $i$ of $\mathrm{Enc}(w)$ by any other value before hashing. The store is accepted, a load of $w$ is accepted with probability at least $1-t/n$, and yet position $i$ opens to the false value. The same change gives $w$ a second canonical handle that can be accepted. And two stores with the same root need not hold the same vector.

10. *The emitted handles, or the values $e_i$, are not absorbed.* Suppose also that the base IOP checks only one combination of the claims, with nonzero coefficients taken from the first challenge of its proof phase.

    - If the handles are left out, use two store slots. Store $w$ under $\mathrm{Com}(w')$ in the first, send the pin values of $w'$, and correct the combination through one pin value of the second. Then load $w'$.
    - If the $e_i$ are left out, take $\Phi=Y_1Y_2-Y_3$, and let $\rho_1,\rho_2,\rho_3$ be the coefficients. Fix $e_1$ with $\rho_2+\rho_3e_1\ne 0$, solve $`\rho_1e_1+\rho_2e_2+\rho_3e_1e_2=\sum_i\rho_i\hat{w}_i(\zeta)`$ for $e_2$, and send $e_3=e_1e_2$. The identity then passes for any three vectors.

*Proof.* In cases 1 to 8, every claim is true of the slot's vector and every opening comes from an honestly hashed tree, so (H3) gives acceptance. In cases 1 to 7 the two vectors differ. In case 9, a group of size $g$ hits position $i$ with probability $g/n$, and a store never reads the tree. In case 10, the coefficients do not depend on the values sent, and the combined claim is true of the committed witness. ∎

## G. How much cheaper could a load be?

A cleverer loader might open fewer leaves, skip parts of their paths, or use fewer pins. We bound what each of these can save at P1, starting with the leaves and paths.

### A lower bound on hash calls

Kernel vectors suggest how to cheat any checker that hashes too little. Choose 1,020 of the 16,384 leaves at random. Their entries and the 24 pins impose 8,184 conditions on 8,192 unknowns, so some false vector $w'$ agrees with the stored one on all of them. The attacker presents $w'$, and pretends that each of its other rows hashes to the label in the honest tree. A checker can notice only by hashing one of those rows, so each leaf that it hashes earns it about four bits, however it chooses them.

The same lie can be told higher in the tree, with whole subtrees in place of leaves, so the checker must hash at every depth. Near the top this argument weakens. At depth 7 the false vector keeps only 7 of the 128 subtrees, and eight calls would catch it.

There the attacker can lie at two depths at once. It might give up 64 of the 128 subtrees, and pack its 1,020 true leaves into the other 64. A call at depth 7 now earns the checker about one bit, and a leaf only three. So a checker that saves near the top must pay lower down.

**Model.** A rooted tree has an independent random oracle $`H_{\nu}`$, on a finite domain, for each node $\nu$. For $w\in F^K$, the input $`X_{\nu}`$ at a node consists of its children's labels and some linear data $`D_{\nu}(w)`$. The node's label is $`H_{\nu}(X_{\nu})`$, and the root's label is $rt$. A random variable $z$, independent of $w$ and the oracles, selects $s$ linear functionals, and $y$ lists their values on $w$.

A prover $P(w,z)$ outputs any string $\pi$, and a checker $V(rt,z,y,w',\pi)$ accepts or rejects. Both may use all these oracles, further independent ones, and randomness. In an *honest run*, $w$ is uniform and $w'=w$, and the checker accepts with probability $1-\gamma_0$. So the model idealizes the store's challenge, and shows the checker nothing of the store but $(rt,z,y)$. It lets the checker read all of $w'$ for free.

A *layer* is a set of nodes of which none is an ancestor of another. A number $\mu$ is *admissible* for a layer $U$ if a false vector can keep any $\mu$ of its subtrees. Precisely, for every $z$ and every $\mu$-subset $S\subseteq U$, there must be a $\gamma\ne 0$ on which the $s$ functionals vanish, as does $`D_{\nu}`$ for every $\nu$ outside the subtrees rooted in $U\setminus S$. Finally, a uniform $\mu$-subset of an $N$-set contains $r$ given elements with probability

```math
\beta(\mu,N,r)=\binom{\mu}{r}\Big/\binom{N}{r}=\prod_{i<r}\frac{\mu-i}{N-i}
```

for $r\le\mu\le N$. Put $\beta(\mu,N,r)=0$ for $r>\mu$.

**Theorem 2 (lying at two layers).** In this model, let $U_1$ and $U_2$ be layers of sizes $N_1$ and $N_2$, where the nodes of $U_2$ are proper descendants of nodes of $U_1$, exactly $N_2/N_1$ under each. Let $\mu$ be admissible for $U_2$, and let $M\le N_1$ satisfy $\mu\le MN_2/N_1$. Suppose that in every run $V$ queries the oracles of at most $r_1$ nodes of $U_1$ and $r_2$ nodes of $U_2$. Then an attacker who is given a uniform $w$ and $z$ can output $w'\ne w$ and $\pi$ that $V$ accepts, for the honest $(rt,z,y)$ of $w$, with probability at least

```math
(1-\gamma_0)\,\beta(M,N_1,r_1)\,\beta(\mu,MN_2/N_1,r_2).
```

The attacker evaluates the tree twice, solves one linear system and runs $P$ once. With the single layer $U_2$, the bound is $`(1-\gamma_0)\,\beta(\mu,N_2,r_2)`$.

The theorem is proved on paper. Lean proves only the counting behind the single-layer bound, for non-adaptive checkers (Section J).

*Proof.* The attacker builds a second world, with slightly different oracles, in which the false vector is the honest one. The checker cannot tell the two worlds apart unless it queries a node at which they differ.

**The false vector.** The attacker draws a uniform $M$-subset $S_1\subseteq U_1$. Let $T$ be the set of descendants of $S_1$ in $U_2$, and draw a uniform $\mu$-subset $S_2\subseteq T$. The lies will be at $E=(U_1\setminus S_1)\cup(T\setminus S_2)$, which is a layer. Let $\gamma$ be the first vector that admissibility gives for $(z,S_2)$, and let $w'=w+\gamma$. Every node of $U_2\setminus S_2$ is in a subtree rooted in $E$, so $`D_{\nu}(w')=D_{\nu}(w)`$ outside these subtrees. The values $y$ are also those of $w'$.

**The second world.** For $\nu\in E$, let $`X_{\nu}`$ and $`X'_{\nu}`$ be the inputs at $\nu$ for $w$ and $w'$. They depend only on oracles strictly below $\nu$, and none of those is in $E$. Let $H'$ be $H$ with the values of $`H_{\nu}`$ at $`X_{\nu}`$ and $`X'_{\nu}`$ swapped, for each $\nu\in E$. For fixed $(z,S_1,S_2)$, the map $(w,H)\mapsto(w',H')$ is a bijection: to invert it, subtract $\gamma$, recompute both inputs from the unchanged oracles and swap again. So $(z,w',H')$ has the honest distribution, and is independent of $(S_1,S_2)$.

Under $(w',H')$, the label of $\nu\in E$ is $`H'_{\nu}(X'_{\nu})=H_{\nu}(X_{\nu})`$, its label under $(w,H)$. A node outside the subtrees of $E$ has the same oracle and data in both worlds, and each of its children is in $E$ or outside these subtrees. By induction its label is the same too. So $rt$ is the honest root of $w'$ under $H'$.

**The checker's view.** The attacker simulates $H'$ and computes $\pi=P^{H'}(w',z)$. The run of $V^{H'}$ is then an honest run, and accepts with probability $1-\gamma_0$. Its verdict and its sets $R_1\subseteq U_1$ and $R_2\subseteq U_2$ of queried nodes are independent of $(S_1,S_2)$. If $R_1\subseteq S_1$ and $R_2\cap T\subseteq S_2$, this run queries no oracle of $E$, and so equals the run of $V^H$.

Since $\beta$ does not increase with $r$, the first inclusion has probability at least $\beta(M,N_1,r_1)$. Given $S_1$, the second has probability at least $\beta(\mu,MN_2/N_1,r_2)$. For a single layer, take $T=U_2$ and $E=U_2\setminus S_2$. ∎

A checker might move its calls between layers from run to run, so that no fixed limits $r_1$ and $r_2$ describe it well. Averaging over runs deals with this.

**Corollary 3 (total budget).** Let $\gamma_0=0$, and put no limit on the checker's queries. Let $\mathcal{A}$ be a finite set of attacks from Theorem 2, each given by $(U_1,U_2,M,\mu)$ or by a single layer. For a run of $V$, let $\beta_A$ be the theorem's bound for attack $A$, at the numbers of nodes that this run queries. If every attack succeeds with probability at most $2^{-\lambda}$, then some honest run has $`\beta_A\le|\mathcal{A}|\,2^{-\lambda}`$ for all $A\in\mathcal{A}$.

*Proof.* In the last step of the proof above, condition on the honest run. Attack $A$ then succeeds with probability at least that run's $\beta_A$. So the expectation of $\beta_A$ over honest runs is at most $2^{-\lambda}$, and that of $\sum_A\beta_A$ is at most $`|\mathcal{A}|\,2^{-\lambda}`$. Some run does not exceed the expectation. ∎

### The bound for our tree

At P1 a leaf is hashed as a chain of $m/2$ calls of two elements each, and we count each call as a node. The layer at depth $e\le h$ has $2^e$ nodes, where depth $h$ is the last call of the chain. Its subtrees hold all the data, so $\mu=\lfloor(K-s-1)/(m2^{h-e})\rfloor$ is admissible by counting dimensions. For the layer of the $b$-th calls of the chains, take $\gamma$ supported on the first $2b$ columns. That space has dimension $2bk$, so $\mu=\lfloor(2bk-s-1)/(2b)\rfloor$ is admissible.

Now take $(k,m,n,s)=(1024,8,2^{14},24)$, and a checker that always accepts honest runs and has error at most $2^{-135}$ per attempt. The leaves have $\mu=1020$, and $\beta(1020,2^{14},33)>2^{-133}$. By Corollary 3 with this one attack, some honest run queries at least 34 leaves, which is our $t$.

There are eleven layers from the cap's labels at depth 7 downwards, and our load makes 34 calls in each. [floors.py](../../code/short-proofs/stored-polynomial-oracle/floors.py) finds the least sum over these layers that the attacks allow, by branch and bound.

| Hash calls at depth 7 and below | Lower bound, any checker | Lower bound, a fixed limit per layer | Our load |
|-|-|-|-|
| Error $2^{-135}$ | 338 | 359 | 374 |
| Error $2^{-128}$ | 322 | 341 | 352, at $t=32$ |

The search tries only a grid of values of $M$, which can only weaken the bounds. The bound for any checker uses Corollary 3 with the powers of two, making 231 attacks. The bound for fixed limits uses Theorem 2 with a geometric grid of ratio 1.1.

These are errors per attempt, and an attempt runs the whole prover. So to compare an attack with a bound of the form $`Q\,2^{-\lambda}`$, one must first divide its success probability by its number of queries. Grinding uses this gap. With $\theta=16$ in Corollary 1, a load has $t=30$ and makes only 330 calls in these layers, at an error of $2^{-136}$ per query but $2^{-120}$ per attempt.

The figures are also for this one tree. They leave room for a lower code rate, a larger fan-in, shorter inner labels as in [Chiesa and Yogev's](https://eprint.iacr.org/2021/281) subquadratic arguments, or paths shared with openings that are paid for anyway.

### Could fewer pins do?

We pay for 24 pins because we allow for $2^{5520}$ candidates. But a candidate that matches barely $k$ leaves would almost surely fail the copy test anyway. If those that match noticeably more leaves were always few, then fewer pins would do.

They can be very many when the code's points $\xi_i$ lie in a small subfield. A monic polynomial whose roots are $b$ of the points has its coefficients in that subfield too. So for $b$ a little above $k$, a great many such polynomials share all their terms of degree $k$ and up, and each gives a codeword that matches one fixed word in $b$ places. We follow Proposition 8.1 of [Chojecki](https://eprint.iacr.org/2026/1463), and adapt the count to our grouped positions.

**Proposition 2 (how far $s$ can shrink).** Let the vectors be unconstrained, as in Section F, and let $g$ be the largest group size of the position distribution.

- (a) Let all the $\xi_i$ lie in a subfield of size $q_0$, and let $b\ge k$ be a multiple of $g$ with $`\binom{n/g}{b/g}^g\,q_0^{-(b-k)}\ge 2q^s`$. An adversary with unlimited computation, who makes one store and one load with the queries of honest provers, wins (W1) with probability at least $\frac{1}{2}(b/n)^t$.
- (b) For any points, let $b$ be a multiple of $g$ with $`bm+s<K`$. An efficient adversary wins (W1) with probability at least $(b/n)^t$.

*Proof.* Call a set of positions *balanced* if it has $b/g$ elements in each of the $g$ equal intervals. An interval of a smaller group is a union of these, so all $t$ positions fall in a fixed balanced set with probability $(b/n)^t$.

(a) For a balanced $S$, let $`\Pi_S=\prod_{i\in S}(Z-\xi_i)`$. It is monic of degree $b$, and its coefficients of $Z^k,\ldots,Z^{b-1}$ lie in the subfield. By the pigeonhole principle, some family of at least $2q^s$ balanced sets shares these coefficients. Let $\Psi$ be the common sum of the terms of degree at least $k$. For $S$ in the family, the polynomials $\Psi-\Pi_S$ are distinct, have degree below $k$, and equal $\Psi$ at $\xi_i$ for every $i\in S$.

Let the word $f$ hold the values of $\Psi$ in column 0 and zero elsewhere, and let $rt$ be its root. Let $L$ be the set of vectors that hold the coefficients of some $\Psi-\Pi_S$, in the basis $B$, in column 0 and zero elsewhere. Store a uniform $w\in L$ under $rt$. The points $z$ come from the first query with the label pin, so they are independent of $w$.

For every $z$, at most $q^s\le|L|/2$ members of $L$ have pin values that no other member shares. So with probability at least one half, another $w'\in L$ meets $w$. Load $w'$. The positions are fresh, and if they all fall in the set $S$ of $w'$, then every claim is true and (H3) gives acceptance.

(b) Store $w$ honestly. Take a kernel vector $\gamma$ for the $s$ evaluations and the $bm$ entries in the rows of a balanced set, and load $w+\gamma$. ∎

Part (a) does not say how to find $w'$ quickly, yet it caps what any sharper list bound could prove. [The proposition is evaluated](../../code/short-proofs/stored-polynomial-oracle/costs.py) under P1, with $K=2^{13}$, rate 1/16, groups taken from the binary digits of $t$, no grinding, and a per-attempt target of $2^{-135}$. Errors in the second column are rounded down. The final two columns hold the minima of the Section I costs over every $(m,c,s,t)$ that the proposition does not exclude, where $m$ is a power of two and $s\ge 1$ (Proposition 1, case 6).

| Points in | Error with one pin, at $m=8$, $t=34$ | Fewest pins not excluded there | Load, at least | Store and load, at least |
|-|-|-|-|-|
| $\mathrm{GF}(2^{16})$ | at least $2^{-121.4}$ | 19 | 627 | 766 |
| $\mathrm{GF}(2^{64})$ | at least $2^{-134.1}$ | 7 | 589 | 723 |
| all of $F$ | may meet the target | 1 | 575 | 709 |

Our load costs 653 units, and a store and load 829. So in the three rows a better list bound could save at most about 4%, 10% and 12% of a load, and 8%, 13% and 15% of the pair.

### Published list bounds

Recent work bounds Reed–Solomon lists well beyond the Johnson bound. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (Theorem 1.2 and Lemma 7.4) show that lists at agreement $k+\delta n$ have size at most $`C_{\delta}n^{d_{\delta}}`$, with $`d_{\delta}=\lceil\exp(1.5/\delta)\rceil`$ for $`\delta<0.24`$. This holds for large $n$ and characteristic above $k-1$, with any points and any width. In such fields, at a fixed gap $\delta$, the number of pins need not grow with $k$.

At $K=2^{13}$, however, neither this bound nor the three below gives a load cheaper than our 465 calls. At any agreement below the Johnson bound of 1/4, $`n^{d_{\delta}}`$ exceeds $2^{41{,}000}$, far more than $\binom{n}{k}$. The same authors also obtain lists of linear size a little beyond the Johnson bound, again in large characteristic, as does [Gabizon](https://eprint.iacr.org/2026/2048). At rate 1/16, Dao, Kominers and Thaler's threshold for these is an agreement of 0.218. With a margin of 1% on that threshold, one pin and our binary-field prices, a load would open 62 leaves and make 690 calls.

[Arnon, Boneh and Fenzi's](https://eprint.iacr.org/2026/680) survey has two more. [Chen and Zhang](https://arxiv.org/abs/2408.15925)'s bound for folded codes (Corollary 3.5 there) gives 975 calls at best. [Alrabiah, Guruswami and Li](https://doi.org/10.1145/3618260.3649634)'s bound for random points (Theorem 3.6) reaches only an agreement of 0.38 at $q=2^{256}$, with lists of size 4. For points spread over a large binary field, these results leave open how long lists are at agreement near $k$.

## H. Recursion, quantum attackers and privacy

### Recursion

Theorem 1 reads the page's tree and the verifier's transcript out of a log of oracle queries. Once a parent circuit verifies a proof that uses pages, the hash is a concrete function and its calls are in no log. This is the usual obstacle to recursion in the random-oracle model (see [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)), so under recursion we assume the theorem's conclusion. There are two ways to arrange this, and the weaker assumption has the higher cost (Section I).

- **The separate-proof regime.** Give each level of the recursion its own hash key, and keep all stores and loads at one level, whose circuits never evaluate that level's hash. Higher levels verify these proofs, and match each consumed handle with an emitted one. We assume the conclusion of Theorem 1 for that one key. A recursive step that needs a page must hand the operation to a separate proof, and verify it.
- **The in-step regime.** One circuit both loads pages and verifies proofs that use them, as when a step verifies two children and opens their pages. Now we must assume one joint log across all levels, which is stronger. At unbounded depth, the levels cannot have their own keys either.

If the base IOP defers checks to an accumulator, we must assume further that Theorem 1 holds once "accepted" includes deciding it. Until then a handle is not sound.

These assumptions go beyond what rehashing needs, which is knowledge soundness of the recursive proofs and collision resistance. To see the gap, let the function that replaces $G$ be constant on the label pin, and leave $H$ and the other labels alone. Both properties survive, and case 1 of Proposition 1 applies.

Concretely, we ask two more things. First, the extractor for a load of $w'$ must also return $a$ valid paths under $rt$ whose rows agree with $\mathrm{Enc}(w')$. Second, no efficient algorithm may find a vector opened under $\omega$, and a different vector opened on $a$ leaves under $rt$, that meet at the points derived from $\omega$. The second demand is falsifiable, but we know no reduction to a standard assumption. It generalizes Definition 4 of [Khovratovich, Vladimirov and Wagner](https://eprint.iacr.org/2025/1500), on the joint hardness of two hashes and one evaluation.

### Quantum attackers: a sketch

[Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) analyze hash-based proofs against quantum queries. They record the queries in a database, held in superposition, and bound the probability that one new entry makes the database bad. Our bad events form one property of that database, which a new entry creates with probability $\varepsilon^{\ast}+O(Q/2^{\sigma})$. Their technique should therefore give the bound $O(Q^2\varepsilon^{\ast}+Q^3/2^{\sigma})$, which allows about $2^{64}$ queries at P1 and $2^{128}$ at P2. A proof would have to replace the order of sampling in Section E, and supply the constants.

### Privacy

The root is deterministic, a store reveals $s$ linear functionals of $w$, and a load reveals $t$ rows of its encoding. A root or an opened row also names the page, and $\omega$ names the proof that stored it. That can matter even for public data, as when a wallet hides the point at which its note was included. So whenever the data or the choice of page is private, the proof must be wrapped in a zero-knowledge proof before anyone else sees it. A non-recursive zero-knowledge proof that rehashes needs no such wrapping.

## I. Parameters and costs

### Parameters

For a target error of $2^{-\lambda}$ per slot, it suffices to take

```math
t=\Big\lceil\frac{\lambda}{\log_2(n/(a-1))}\Big\rceil,\qquad s=\Big\lceil\frac{\lambda+\log_2\mathcal{L}}{\log_2(q/d)}\Big\rceil,
```

with $2\log_2\mathcal{L}-1$ in place of $\log_2\mathcal{L}$ for a canonical slot. We set $\lambda$ seven bits beyond the profile, which covers $\ell p\le 128$. For 8,192 elements, both profiles use $a=k=1{,}024$, $m=8$ and $n=16{,}384$, so that $\log_2\mathcal{L}=5{,}519.9$.

| Profile | $\lambda$ | $\log_2q=\sigma$ | $c$ | $t$ | $`\log_2\varepsilon_{\mathrm{ld}}`$ | $s$ | $`\log_2\varepsilon_{\mathrm{pin}}`$ | Canonical $s$ | $`\log_2\varepsilon_{\mathrm{can}}`$ |
|-|-|-|-|-|-|-|-|-|-|
| P1 | 135 | 256 | 7 | 34 | −136.0 | 24 | −312 | 46 | −139 |
| P2 | 263 | 384 | 8 | 66 | −264.1 | 16 | −416 | 31 | −462 |

With $\varepsilon=2^{-128}$, $\ell=1$ and $p\le 128$, Theorem 1 gives $`Q\,2^{-128}+2Q(Q+1)\,2^{-256}`$ at P1, which reaches one half at $Q\approx 2^{126.3}$.

The exact load and the Johnson variant are cheaper with narrower leaves: $m=4$, $k=2{,}048$ and $n=32{,}768$. The Johnson variant has $a=8{,}192$, so at most 6,145 candidates by Lemma 2(b). It takes $s=1$, with $t=68$ at P1 and 132 at P2.

### The unit

We price everything by the bits that a prover must commit to. At P1 the unit is one BLAKE3 compression of 64 bytes, priced at 16,384 bits. In a chain the key words hold the chaining value, so the tag, position, shape, index and level share the other 128 bits, and shapes and indices enter as numbers in a fixed list. We assume that [such keyed calls](../systems/hash-modes.md) act as a random oracle.

At P2 the unit is one call of Keccak-f, priced at 40,960 bits, or 2.5 times as much. A call absorbs 136 bytes, and each query spends 16 on its tag and padding. The sponge has capacity 512, so its generic terms are below those of Theorem 1 at $\sigma=384$.

A selection between two digests costs $\sigma$ bits. We estimate a field product at $2\log_2q$ bits, or 1/32 of a P1 unit, which needs a base IOP with a product gate over $F$. We take squaring to be free, as it is if that gate reads $F$-linear combinations of committed bits. Otherwise a P1 store pays 9 units more to square its pin points, and a load pays 19 more, since it also squares the points $\xi_i$ of its opened rows. With bit gates only, a product takes 6,561 ANDs. A P1 load then costs 1,280 units and a store 424, against 1,664 and 144 in the Johnson variant.

All these prices are for binary fields. The theorems also hold in odd characteristic (Section B). That is needed to route set elements into buckets by quadratic residues, as in [the lattice-node design](../systems/lattice-node-design.md), which follows Tachyon's architecture with Module-SIS folding.

### A store and a load

| At P1, in units | Store | Load |
|-|-|-|
| 34 leaves of 4 calls each | | 136 |
| 34 paths of 7 calls each | | 238 |
| Hashing the cap of 128 labels | | 64 |
| Hashing the handle | 13 | 13 |
| Drawing the pin points | 12 | 12 |
| Drawing the positions | | 1 |
| Absorbing the handle, and a store's root | 2 | 1 |
| **Hash calls** | **27** | **465** |
| Selections | | 7 |
| Products, 672 and 1,698 | 21 | 53 |
| Writing the vector into the witness | 128 | 128 |
| **Total** | **176** | **653** |

Only the writing falls on the loader's own circuit. The other 525 units of a load fall on its verifier, and hence on the parent's circuit. The two loads and one store of a union cost 1,482 units, against 12,288 for hashing the three vectors at full length. Rehashing only the elements of the two input sets takes 4,900 or more (Section H.4 of [row carry](../sets/row-carry-set-polynomials.md), another way to pass sets between proofs).

The verifier needs so few products because it never writes out the weights of a claim. When $B$ is the monomial basis or the additive NTT's basis, $z^i$ and $B_r(\xi_i)$ each factor over the bits of their index, $i$ and $r$ respectively. With this, a load needs no more than $2s\log_2K+2t\log_2k+tm+2(s+t)+6$ products. The verifier in the prototype performs 1,606 of them for a load and 648 for a store, slightly fewer than the table allows, since the first factor of each product is free.

Grouped positions keep the selections cheap. Each path must pick its label out of the cap, and in the group of 32 it has only four to choose from. The two groups need $(128-32)+(128-2)$ selections, and the paths need 238 swaps. With uniform positions, the cap alone would take 67 units of selections.

A load adds 21,248 bytes to the proof: 8,704 for the rows, 7,616 for their siblings, 4,096 for the cap and 832 for the handle's contents. At P2 it adds 57,504.

### Other sizes

A load grows slowly with the vector, until the pins and the writing take over. Here are the totals at P1, each at its best $m$ and $c$.

| Elements | Rehashing | Exact load | Load | Load, Johnson | Store and load | Store and load, Johnson |
|-|-|-|-|-|-|-|
| $2^{9}$ | 256 | 305 | 312 | 535 | 330 | 549 |
| $2^{10}$ | 512 | 350 | 363 | 617 | 395 | 638 |
| $2^{13}$ | 4,096 | 572 | 653 | 949 | 829 | 1,083 |
| $2^{15}$ | 16,384 | 1,030 | 1,254 | 1,481 | 1,878 | 1,999 |
| $2^{16}$ | 32,768 | 1,579 | 1,916 | 2,066 | 3,136 | 3,096 |
| $2^{17}$ | 65,536 | 2,639 | 3,179 | 3,163 | 5,487 | 5,218 |

The number of pins grows with $k$, while the Johnson variant keeps one. So that variant wins from $2^{16}$ elements on a store and load, and from $2^{17}$ on a load alone.

At the other end, the shape of a slot is fixed, and a small set bears the slot's full cost. A smaller shape can serve it only if both the handle and the circuit bind that shape, since the pins of a store are counted for that store's own list and degree, and the proof of (W1) relies on the two shapes being equal. Even with the least power of two that holds the set, rehashing is [cheaper than a load](../../code/short-proofs/stored-polynomial-oracle/floors.out) below about 730 elements at P1, and below 1,760 at P2.

Nor is a page the way to ask about one element. An exact load and an evaluation at a private point cost $572+256$ units at $2^{13}$ elements, against 14 to 28 calls for one or two paths in a sorted Merkle tree whose root is likewise checked.

### Work outside the circuit

We [measure this work](../../code/short-proofs/stored-polynomial-oracle/times.out) at P1 with the prototype, on one core of an Intel Xeon Platinum 8375C with AVX-512. It represents $\mathrm{GF}(2^{256})$ as an extension of degree 4 of $\mathrm{GF}(2^{64})$, takes the code's points in the subfield, and uses the basis of the additive NTT. In batches, a compression takes 8 ns and a product 3.3 ns.

Encoding takes 16 transforms of 8,192 elements and hashing about 81,900 compressions, and the tree of 5.2 MB takes 2.2 ms. A loader rebuilds the tree and spends $sK+tk+K$ products on the weights of its claims, for 3.2 ms in all. A storer builds it and spends $2sK$ products on values and weights, for 4.0 ms. The storer hands over the vector and the handle's contents $(rt,\omega,y)$, without which the page cannot be loaded.

Verifying a load outside a circuit takes 0.2 ms, and a stored handle needs no check of the tree. But a store under a junk root is accepted. So anyone who needs the root to be that of a known vector, for an exact load or an export, rebuilds the whole tree, after computing the coefficients if they hold only the set's elements.

### Time saved, in the two regimes

Comparing this work with units requires the proving time of a unit, and we consider two estimates for it. The first, 100 µs, falls within the [42 to 143 µs per call](../recursion/foreign-object-absorption.md) of our binary-field prover. The second, 20 µs, is based on [Osadnik and Seiler's](https://eprint.iacr.org/2026/2103) timings of the [Flock](https://eprint.iacr.org/2026/1329) prover (Table 5). These amount to 18 µs per call for a batch consisting only of BLAKE3 calls, at rate 1/2 and 100 bits. The loader's 3.2 ms corresponds to 32 units under the first estimate and 162 under the second.

A loader that holds only a list of set elements must first compute the coefficients. Row carry's prototype does so in about 3 ms (Section H.5 there), and for our least favorable case we allow 12 ms. The alternative is then to hash the list and multiply its factors in the circuit, for about 4,400 units.

In the in-step regime of Section H, the loader's proof is verified anyway, and we charge nothing more. This assumes that the base IOP already draws its challenges from $F$, and that the vector fills its blocks. In the separate-proof regime, the step must also verify one more proof in its circuit. We take the cost of that from [verify_cost.py](../../code/short-proofs/stored-polynomial-oracle/verify_cost.py), a rough model of a WHIR-style base IOP over $\mathrm{GF}(2^{256})$. At rates from 1/64 to 1/8, with 16 to 20 bits of grinding in the base IOP, it gives 2,100 to 2,600 units for a witness of $2^{22}$ bits, which we allow for one load, and 2,300 to 2,900 for $2^{23}$ bits, which we allow for a union. We assume that a whole recursive step has a witness of $2^{26}$ to $2^{30}$ bits. At rates from 1/256 to 1/4, with 22 to 24 bits of grinding, the model gives 2,700 to 6,000 units to verify it, to which a load's 525 units add 9 to 20%. [floors.py](../../code/short-proofs/stored-polynomial-oracle/floors.py) computes the table.

| Estimates at P1 | Cost with pages | Cost of rehashing | Factor gained, in-step | Factor gained, separate proof |
|-|-|-|-|-|
| A union at full length, in units | 1,482 | 12,288 | 8.3 | 2.8 to 3.3 |
| The same, against rehashing only its input elements | 1,482 | about 4,900 | 3.3 | 1.1 to 1.3 |
| A load, in units | 653 | 4,096 | 6.3 | 1.3 to 1.5 |
| A load, in time at 100 µs per unit | 653 + 32 | 4,096 | 6.0 | 1.3 to 1.5 |
| A load, in time at 20 µs per unit | 653 + 162 | 4,096 | 5.0 | 1.2 to 1.4 |
| The same, from a list of elements | 653 + 762 | about 4,400 | 3.1 | 1.1 to 1.3 |

So a load with a proof of its own gives back most of its gain, and in this model rehashing takes fewer units below 5,500 to 6,500 elements. A union's three slots share one proof, so it keeps a factor of about three against hashing three full vectors. Against rehashing only its input elements, however, it too gains little. A base IOP that defers checks to an accumulator pays more to write the copy, so its gain is smaller than the table shows.

The IOP of Lemma 7 pays for both in-step assumptions. Challenges of four words in place of three [raise its verifier's calls](../../code/short-proofs/stored-polynomial-oracle/base_iop.py) from 1,408 to 1,544 at $2^{11}$ blocks, and from 2,523 to 2,718 at $2^{14}$, whether or not the proof holds a page. These are the two shapes of Section C, which use 49 and 52 of the 64 rows. Using all 64 adds 96 and 176 calls, and otherwise the vector takes a zone of 256 blocks, for 128 units more. Charged to a single load, with the cheaper choice in each case, these costs lower the in-step factor from 6.3 to 4.6 and 4.2. The wider field and any added rows also slow the whole proof, which we do not price, and a load saves only 3,443 units, or 5% of a step of $2^{30}$ bits. For a separate proof, with all 64 rows at $2^{11}$ blocks, the verifier makes 1,640 calls, and counting only these, a load gains a factor of 1.8. The model's 2,100 to 2,600 units hold 1,541 to 1,947 calls, for a witness an eighth the size, and the rest is arithmetic. The counts for this IOP leave out the few calls that changes 2 and 3 of Section C add.

Counting time also favors the Johnson variant, because evaluating the pins directly means $3sK$ products for the two provers. We timed the tree at every width and length, and [add the products](../../code/short-proofs/stored-polynomial-oracle/costs.py) at their measured rate. With each variant at its fastest width and at 100 µs per unit, a store and load need 89 ms, while the Johnson variant needs 114. At 20 µs the two figures are 23 and 27. The Johnson variant is the faster from $2^{16}$ elements at 100 µs per unit, and from $2^{15}$ at 20 µs.

### Two ways to open less

Our costs for pages assume no grinding. A P1 load with 16 bits of grinding has $t=30$ and $c=6$, for a total of 421 calls and 606 units, counting two calls for the nonce. Saving about 48 units in this way adds 0.5 ms of prover time to each proof, which is a net gain if a unit's proving time exceeds 11 µs.

The other way is only a sketch. A ternary tree can use the compression's chaining input as a third child, with three evaluations in each leaf, and so has shorter paths. Its equal intervals have lengths that are not powers of two, so it needs extra index arithmetic, and Theorem 1 does not cover it.

## J. Lean and code

[The Lean files](../../lean/short-proofs/stored-polynomial-oracle) contain the counting lemmas listed in Section A, and they join them for one store and one load. There $f$ and $w$ are fixed, the pin points are drawn, the loader picks its copy by any rule, and then the positions are drawn. A copy other than $w$ passes with probability at most $`\varepsilon_{\mathrm{pin}}+\varepsilon_{\mathrm{ld}}`$, with the counting bound for $\mathcal{L}$, and Lean evaluates this to at most $2^{-136}$ at P1. In the same model, cases 2, 3 and 6 of Proposition 1 always win. The files also prove the counting bounds for leaves holding several evaluations of one polynomial, including the factor $\ell$ in the pin term. For non-adaptive checkers, the counting that underlies the single-layer bound of Theorem 2 is `view_read_pinned`, in the Lean files for [checking an object against its digest](../recursion/foreign-object-absorption.md). Oracles and the base IOP are not modeled.

[The prototype](../../code/short-proofs/stored-polynomial-oracle) implements Sections A, B and D under profile P1, using keyed BLAKE3 and $\mathrm{GF}(2^{256})$. It covers stores, loads, exact loads, canonical slots, public stores, exports, the Johnson variant and a union. From the base IOP it includes the batching of the claims and a sumcheck, and an ideal commitment answers the last query. Its tests reject a false vector that fits the pins, a false vector that fits the tree, a tree mixing two encodings and a false union. They also [run forgeries](../../code/short-proofs/stored-polynomial-oracle/page.out), among them cases 1 to 4 and 10 of Proposition 1, which pass once one check or one absorbed message is removed and fail otherwise.

On toy instances, [the error rates](../../code/short-proofs/stored-polynomial-oracle/toys.py) satisfy Lemmas 3 and 4 and Proposition 2(b) to within sampling error, and cases 1 to 6, 8 and 9 of Proposition 1 play out as described. [A separate toy computation](../../code/short-proofs/stored-polynomial-oracle/subfield_list.py) constructs the list of Proposition 2(a) for the points of $\mathrm{GF}(16)$ inside $\mathrm{GF}(256)$. This list has 715 members. A single pin fails with probability 0.96, compared with the proof's lower bound of $1-256/715\approx 0.64$.

[A second prototype](../../code/sets/row-carry-set-polynomials/prover/src/link.rs), in row carry's code, runs a variant of pages over $\mathrm{GF}(2^{256})$, canonical slots included. Its base IOP commits to a single vector, and it draws one position from each of $t$ equal intervals. It [counts](../../code/sets/row-carry-set-polynomials/prover/links.out) 26 calls for a store and 443 for a load at $t=32$. With a ternary tree over the same eight-element leaves, it counts 24 and 356 at $t=33$.

## K. Related work

**Pins.** Sampling outside the evaluation domain comes from [Ben-Sasson, Goldberg, Kopparty and Saraf's](https://eprint.iacr.org/2019/336) DEEP-FRI. [STIR](https://eprint.iacr.org/2024/390) and [WHIR](https://eprint.iacr.org/2024/1586), by Arnon, Chiesa, Fenzi and Yogev, leave a new oracle unqueried and pin it by out-of-domain samples, and so does [Bünz, Chiesa, Fenzi and Wang's](https://eprint.iacr.org/2025/753) WARP. A store treats its tree in just this way. Our Lemma 3(c) is Lemma 4.5 of STIR, and the canonical slot is that lemma with the counting bound. [Szepieniec's](https://eprint.iacr.org/2024/1752) DEEP commitment has a handle much like ours. It opens the tree when the handle is made, and consumes the handle through quotients and a deferred low-degree test.

**The copy test.** Comparing a recommitted message with an encoded oracle at random positions is [Ron-Zewi and Rothblum's](https://eprint.iacr.org/2019/1062) code switching. It appears in [Xie, Zhang and Song's](https://eprint.iacr.org/2022/1010) Orion, in [den Hollander and Slamanig's](https://eprint.iacr.org/2024/1164) repair and analysis of that system, and in the accumulation scheme of [Baweja, Mishra, Mopuri and Shtepel](https://eprint.iacr.org/2025/737). [Guo, Xiong, Qu and Zhang](https://eprint.iacr.org/2025/865) solve a neighboring problem, proving that each piece of a Reed–Solomon codeword matches a committed message.

**Paying for the binomial.** Feneuil and Rivain's [degree-enforcing commitments](https://eprint.iacr.org/2023/1573) pay for a binomial coefficient by repetition: in Theorem 1 of their [SmallWood](https://eprint.iacr.org/2025/1085), each repetition of the degree test divides that coefficient by the size of the field. [Chojecki](https://eprint.iacr.org/2026/1463) treats the form in which a large field pays instead. Feneuil and Rivain's repetitions are whole polynomials. Ours are $s$ scalars, because a second commitment holds the copy.

**Carrying data between proofs.** The Pedersen analogues of pages are in [Arun and Setty's](https://eprint.iacr.org/2024/1605) Nebula, whose proofs carry a commitment from step to step, and [Nguyen et al.'s](https://eprint.iacr.org/2024/416) Mangrove, which folds relations over committed values. Our public store is close to [Khovratovich, Vladimirov and Wagner's](https://eprint.iacr.org/2025/1500) way of matching data with two hashes and one evaluation. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) treat extraction from many hash-based proofs at once, and [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) bound the length of such proofs from below, where Section G bounds hash calls.
