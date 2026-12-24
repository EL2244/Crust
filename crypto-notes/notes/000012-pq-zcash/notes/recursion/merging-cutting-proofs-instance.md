# A complete Keccak instance for merging and cutting proofs

This page continues [merging and cutting proofs at any depth](merging-cutting-proofs.md), which we call the main page. There, anyone can merge hash-based proofs. A few digests of each merge stay in a public log, so the verifier derives every challenge itself and no circuit calls a random oracle. The main page proves extraction for any proofs that meet its hypotheses. Here we write such proofs out in full.

The first question is whether everything fits. A merge proof must hash all that its children sent, and making room for those hashes makes it longer in turn. With our parameters the loop closes: checking a merge proof takes 1,509 calls of the Keccak permutation, and the same proof has room for 1,520 per child. The count and the fit are [proved in Lean](#lean-and-code), in a plainer layout of the equations. Its gates can also check the three proofs of a payment, under an assumption on the spend's constraints, and a final proof of about 28 kB ends the merging. Our results are for classical attackers and ideal oracles.

We call this page's sections Parts, and its results have an S in their number. Sections, appendices, definitions, other results and the notation are those of the main page.

## What we use from the main page

**The log.** A wallet proof is a *leaf* of a tree, a merge proof is a *node*, and the root is a *top*. Each proof has a short *stub* of digests, which stays in the log, and a long *body* of messages and opened Merkle columns. From the log the verifier V rebuilds each proof's *record*, with challenges from a random oracle $G$. Each answer must pass a small proof of work, the *grinding*, and holds a *link* that the next query quotes. The algorithm Check tests a body against its record, and calls no oracle.

Each *slot* of a node proves that the bodies of some children pass Check. Their records are the slot's *content*. V's test of the node reads the content only through a hash, its *name*, and one field element, the *native value* $\mathsf{nv}$, which V computes outside any circuit. A *cut* deletes the children and keeps these two, and the slot goes from *live* to *dead*. V also enforces *native rules* on the log, such as a cap on its size.

A *port* $y$ is a value that a proof shares with its parent, off chain. Slot $c$ proves a predicate $\varphi_c$ on ports and on *local data* that the merger supplies. The slot's witness, arranged as a matrix $\Omega$, is its *word*. The word is *valid* if its bodies pass Check and $\varphi_c$ holds. In round 3 each slot puts in the log one *evaluation* $\omega=a\Omega a'$ of its word, at a random point $(a,a')$. The extractor reads words from these.

Theorem 1 extracts an *explanation*: valid words for live slots and witnesses for unsimulated leaves, all agreeing on the ports. It asks two things of the proofs. Roughly, (N) says that each slot is sound whatever native values the others have, and (L) that a leaf's witness can be decoded from $v$ of its columns even if $e$ of them are wrong.

**Row systems.** The fields $B\subset K'\subset K$ have $2^{16}$, $2^{64}$ and $2^{128}$ elements. A *symbol* is an element of $B$, and to *pack* bits is to sum them against the basis $`\beta_0,\ldots,\beta_{127}`$ of $K$. A slot is a grid $\Pi_1\times\Pi_2$ of rows. Most are *bit rows*, and a *wide row* has entries in $K$, packed from 128 bit rows. A fixed list of polynomials, the *gates*, is evaluated on each row. An equation is a weighted sum of gate values and of row entries. The weights on gates may depend on the content, and the *fixed weights* $U$ on entries may not.

Theorem 3 turns four kinds of condition into such equations. Kind (a) is an affine relation among the symbols of hashed strings and of their hashes. Kind (b) may also weigh single bits, kind (c) may add gates on a vector over $K$, and kind (d) may read the half of a string that a free bit selects.

**The six rounds.** The node of Section 4 commits to Reed–Solomon encodings of its rows. A sumcheck over the grid, checks (1) to (3), leaves one folded row $\mathbf{v}$ per slot. Check (4) evaluates the gates on $\mathbf{v}$, and is the only one that reads the native value. Checks (5) and (6) bind $\mathbf{v}$ to the commitment, through two polynomials $\mathsf{g},\mathsf{g}'$ and one opened column from each of $t$ disjoint sets, the *strata*.

## 1. Grid and gates

We take the type "two nodes" of Appendix A, which merges two proofs of its own shape. It uses the queries of Definition 2 and the native rules of Part 6, with the small leaf of Part 4 in place of a payment. To meet (L) and (N), these two types borrow just one outside result, the polynomial-multiplier test of round 1, in the general form of Theorem 1G of [testing Reed–Solomon rows](../short-proofs/reed-solomon-polynomial-multipliers.md).

The hash $h$ is TurboSHAKE256, by [Bertoni et al.](https://eprint.iacr.org/2023/342), with 64 bytes of output and a one-byte tag for each use. A *hash call* is one run of its permutation, twelve rounds of Keccak. Round $i$ takes the state $`\mathbf{a}_i`$ to $`\mathbf{a}_{i+1}=\chi(\mathcal{L}\mathbf{a}_i)+\mathsf{RC}_i`$, where $\mathcal{L}$ is linear, $\chi$ has degree 2 and $\chi^{-1}$ has degree 3.

One committed row can cover three rounds, if it sits between them. Row $`i<4`$ of a call holds $`\chi(\mathcal{L}\mathbf{a}_{3i})`$. The map $\mathrm{Bk}=\mathcal{L}^{-1}\chi^{-1}$ goes one round back, to $`\mathbf{a}_{3i}`$, and has degree 3. The map Fw goes two rounds forward, adding three round constants on the way to $`\mathbf{a}_{3i+3}`$, and has degree 4. The input In of a call is Bk of row 0, and its output Out is Fw of row 3. A parent also evaluates these maps on vectors over $K$, so the polynomials themselves matter. All types use those written out in Part 9.

A row has 1,621 entries. Entries 0 to 1,599 are the state. Entries 1,600 to 1,603 are *round bits*, which tell Fw which constants to add. Entries 1,604 to 1,619 are *spare*, and no gate reads them. Entry 1,620 is the *selector*, the free bit of kind (d). There are 196 gates.

| Gates | Number | Use |
| --- | --- | --- |
| The constant 1 | 1 | Constant terms |
| Bk, as 68 symbols of the rate and 4 packs of the capacity | 72 | Inputs |
| Fw, likewise | 72 | Outputs |
| The product of entries $i$ and $64+i$, for $`i<46`$ | 46 | Multiplying in $K$ (Part 8) |
| The selector times the sum of the first and second 64 bytes of Bk, as 4 packs | 4 | Selecting a half (Part 3) |
| The constant 0 | 1 | The mask (Part 6) |

The sides $\Pi_1$ and $\Pi_2$ of the grid have 64 and 102 points, numbered from 0.

| $\pi_2$ | Cell $(\pi_1,\pi_2)$ holds |
| --- | --- |
| $4j+i$, for $`j<24`$ and $`i<4`$ | row $i$ of call $64j+\pi_1$ |
| $96+2i+j$, for $`i,j<2`$ | bit row $64j+\pi_1$ of wide row $i$ |
| $100+i$, for $`i<2`$ | wide row $i$, weighed at $\pi_1=0$ only |

So a slot has $24\cdot 64=1{,}536$ calls. The predicate $\varphi_c$ takes 16, which leaves 1,520 for Check. The word needs only row 0 of each call, in 13 packs: twelve of 128 state bits, and one of 64 state bits and the selector. Each $\pi_1$ thus contributes $k_2=24\cdot 13=312$ packs, and the word is a $64\times 312$ matrix.

**Counting the calls of Check.** A string of $j$ bytes takes $\lceil(j+8)/136\rceil$ calls, since the last 8 bytes of its last block hold tag and padding. The first and last messages take $\lceil j/128\rceil$ instead. The bytes past the end of a string, its *tail*, are zero. The six messages, each with its own tag and padding, go through one sponge, whose output after message $i$ gives the digest $d_i$.

Each of the two slots has 6,400 bit rows, so an opened column of the commitment has $2\cdot 6{,}400/8=1{,}600$ bytes and takes 12 calls. (In round 1, the index $(i_1,i_2)$ of a symbol is its block in the column and its place in that block.) The prover sends a layer of 40 *subroots* in place of a Merkle root, and a path reaches one of them in 9 steps.

| Hashed | Bytes | Calls |
| --- | --- | --- |
| Subroots and port | 2,624 | 21 |
| $\mathsf{g}$ | 14,048 | 104 |
| $P_1,P'$ | 12,160 | 90 |
| $P_2$ | 16,192 | 120 |
| $J,\mathbf{v}$ | 64,384 | 474 |
| $\mathsf{g}'$, with four spare coefficients | 3,504 | 28 |
| 32 columns and their paths | | $32(12+9)=672$ |
| [Total](../../code/recursion/merging-cutting-proofs-instance/counts.py) | | 1,509 |

Of all this the log keeps 421 bytes: six digests of 62 bytes, two evaluations, 14 bytes of nonces, and the type, height and cut marks. V recomputes the sizes of live slots.

## 2. Equations of a slot that holds a node

The equations do three jobs. E0 to E3 make the rows into runs of $h$. E4 and E5 chain those hashes into the child's Merkle paths and digests. E6 to E10 run the child's six checks on the hashed strings, with the child's challenges as weights.

An equation is over $K$, so up to eight relations whose errors lie in $B$ can share one, with weights $`\beta_0,\beta_{16},\ldots`$. A *tie* sets one entry of a wide row equal to an affine form in the hashed symbols.

|  | Equation | Kind | Number |
| --- | --- | --- | --- |
| E0 | The round bits of row $i$ pack to $\beta_i$ | fixed $U$ | 4 per call |
| E1 | The packs of Fw(row $i$) and Bk(row $i+1$) agree | gates | 39 per call |
| E2 | The capacity of In is that of the Out before, or 0 at the first call of a sponge | gates | 4 per call |
| E3 | Tags, padding and tails are their constants | (a) | |
| E4 | The hash of a column or path step is the half of the next In, or the subroot, that the position names | (a) | 40 per column |
| E5 | Out after message $i$ starts with the digest $d_i$ | (a) | 4 per digest |
| E6 | Check (6), with its error in $`K'+\beta_{64}B`$ | (a) | 1 per column |
| E7 | Checks (1) to (3) | (a) | 4 per slot of the child |
| E8 | Entry $I$ of wide row $i$, unless spare, is entry $I$ of $\mathbf{v}^{i+1}$. The spare entries are $`Y_j=\sum_I\mathsf{g}'_I\theta^{I/2^j}`$ in wide row 0, and 0 in wide row 1 | ties | 1,621 per wide row |
| E9 | $`J(\xi_4)=\sum_j\mathsf{nv}\,\xi_4^{j-1}S_j(\text{wide row})`$ | (c) | 1 per slot of the child |
| E10 | $\sum_jY_j^{2^j}$, read on $\pi_2=96,97$, is the right side of (5) | (b) | 1 |

Unused calls keep E0 to E2. By E0, Bk and Fw of row $i$ are $`\mathbf{a}_{3i}`$ and $`\mathbf{a}_{3i+3}`$, and packs are injective on bits, so E1 makes each call a true run of the permutation. The rest is as in the proof of Theorem 3.

Two of the child's checks are not affine in symbols. Check (4) evaluates the gates on $\mathbf{v}$. The parent has the same gates, so E8 copies $\mathbf{v}$ into a wide row, and E9 weighs the gates of that row. Check (5) applies the trace $`\mathrm{Tr}(s)=\sum_{j<16}s^{2^j}`$ to the coefficients of $\mathsf{g}'$. Squaring is additive, so $\mathrm{Tr}(\mathsf{g}')(\theta)=\sum_jY_j^{2^j}$. Each $Y_j$ is linear in the symbols, and each $Y_j^{2^j}$ is a fixed linear form in the bits of $Y_j$, which E10 reads.

One missing tie can cost soundness. Without the tie on the selector, E9 is affine in a free entry, and a prover can solve for it under a false native value. We ran this on [a full-size slot](../../code/recursion/merging-cutting-proofs-instance/slot_edits.py), whose child body is solved for from random data. With all its ties, that slot accepts honest words, and none of the edits that we tried gave a solution with an invalid word.

Round 2 weighs each equation by its own monomial of degree at most 3. An equation at call $64j+\pi_1$ gets one variable each for $\pi_1$, $j$ and its number within the call. A tie gets one each for its row, its lane of 64 entries (of which there are 26) and its place in the lane. The other equations have one variable each.

## 3. The predicate on anchors

Payments are proved against different *anchors*, which are digests of the ledger's state. A merge has a single port, so it must be able to lift a child's anchor to a later one. For this, each anchor commits to earlier ones, and the slot checks a Merkle path.

Let $h^{\circ}$ be $h$ truncated to 62 bytes and followed by the bytes 1, 0, so that no output is zero. A *true anchor* is $h^{\circ}(\mathsf{st},\mathsf{sp})$. Here $\mathsf{st}$ is the 64-byte state after a block, and $\mathsf{sp}$ is the root of a tree of depth 14 over earlier true anchors, under $h^{\circ}$ with its own tag. Empty leaves and subtrees are 0. Each type has one port, and the predicate $`\varphi_{\top}`$ on tops says that the port is a public true anchor.

The local data are sixteen strings $`\mathsf{s}_1,\ldots,\mathsf{s}_{16}`$ of 128 bytes. Write $L$ and $R$ for the halves of a string, and sel for the half that its selector picks. The first fourteen strings are a path up from the child's anchor, the fifteenth is a pair $(\mathsf{st},\mathsf{sp})$, and the last holds the old and new anchors side by side. The predicate $\varphi_c$ says:

- $`\mathrm{sel}(\mathsf{s}_{j+1})=h^{\circ}(\mathsf{s}_j)`$ for $`j<14`$ and $`R(\mathsf{s}_{15})=h^{\circ}(\mathsf{s}_{14})`$, under the tree's tag, and $`R(\mathsf{s}_{16})=h^{\circ}(\mathsf{s}_{15})`$, under the anchor's;
- $`L(\mathsf{s}_{16})=\mathrm{sel}(\mathsf{s}_1)`$ is the child's port, and ends in 1, 0;
- $`\mathrm{sel}(\mathsf{s}_{16})=y`$.

These conditions are of kinds (a) and (d), with fixed weights on $y$. To keep the child's anchor, the merger lets $`\mathsf{s}_{16}`$ select $L$ and fills the path with arbitrary siblings.

**Lemma S1 (anchors).** Let digests have $\sigma'\le 496$ bits, and take an explanation whose tops have true anchors as ports. Then either the port of every occurrence of a proof in the log is a true anchor, no later than its parent's, or the words and the true chain solve $\mathsf{C}'$, that is, they give a collision of $h$ truncated to $\sigma'$ bits.

*Proof.* Go down the live slots. If $`\mathsf{s}_{16}`$ selects $L$, the child has its parent's port. Otherwise $`y=h^{\circ}(\mathsf{s}_{15})`$, so $`\mathsf{s}_{15}`$ is the true pair or collides with it. Descend the true tree in the same way. Each hash on the path ends in 1, 0, so it is not an empty subtree. The child's port is therefore a leaf of the true tree, and since it is not 0 it is an earlier true anchor. ∎

At any length of digest, this collision is on the 62 bytes that $h^{\circ}$ keeps, for which Section 6 takes the work factor $2^{247.5}$. If the program M that runs the experiment keeps the true chain, the words show the collision. So it has probability at most $(2T+T_N)/2^{247.5}$, as under "Using witnesses" in Section 3. A leaf that proves a spend opens its anchor inside its witness, and relying on that opening adds $T_L$ to the numerator. Settings 4 to 6 of Section 6 count both terms. Setting 3 searches only for collisions of whole outputs, and adding the two terms takes it from 115.7 to 114.0 bits at 62-byte digests. Longer digests do not help, since 64 bytes [also give 114.0](../../code/recursion/merging-cutting-proofs/bit_table.py).

## 4. Leaves

### A small leaf

A leaf that runs the same six rounds needs no new kind of slot. We let it prove a miniature spend. The statement is $`x\in\{0,1\}^{512}`$, and a witness has three parts:

- a key $\mathsf{sk}$ of 128 bytes, with $x=h(\mathsf{sk})$ under one tag;
- a path of 32 hidden steps under $h$, from $h(\mathsf{sk})$ under another tag to a string $\mathsf{st}$;
- a string $\mathsf{sp}$ with $y=h^{\circ}(\mathsf{st},\mathsf{sp})$.

These conditions are of kinds (a) and (d), so Theorem 3(i) lays them on the first grid, with $x$ in the weights of the gate 1. The second grid holds unused calls. The parameters are those of "two nodes", and the verifier computes both native values from $x$. Check then has the shape of Part 2, so this leaf and "two nodes" form a closed family, which is setting 1 of Section 6. The leaf serves soundness only, since $\mathbf{v}$ may give $\mathsf{sk}$ away.

Below, $k$ is the length of a row, $\bar{r}$ is the degree of the multipliers in round 1, and $\Theta$ is the threshold of that round's test.

**Lemma S2 (the small leaf).** This leaf meets (L) with the errors of Theorem 2, $v=\Theta+1$ and any $e\ge 0$ with $2e\le v-k-2\bar{r}$.

We prove this from a general lemma, which also serves the leaves of a payment.

### Leaves that name fractions

The test of round 1 multiplies the committed rows by random polynomials. What it guarantees is that, on a large set of passing positions, the rows agree with *fractions* that have one denominator of low degree. Such fractions can be decoded in the manner of Berlekamp and Welch: to forgive $e$ wrong columns, let the denominator have $e$ more roots.

Let the positions of a leaf type be distinct points $z_p$ of a finite field $B$, and let $`f_1(p),\ldots,f_{w_0}(p)\in B`$ be entries of the column $f(p)$. Fix $k\ge 1$, $\bar{r}\ge 0$ and $\Theta\ge k+2\bar{r}-1$. Let Fr be the set of tuples $`(\hat{f}_i/D)_i`$ of fractions over $B$ with $D\ne 0$, $\deg D\le\bar{r}$ and $`\deg\hat{f}_i<k+\bar{r}`$. The prefix $`\mathsf{pre}_r`$ is the transcript before the last challenge $\rho_r$, which opens the positions $\mathrm{pos}(\rho_r)$. A pair $(p,f(p))$ is *clean* if some accepted $\rho_r$ opens $p$.

The type *names fractions* if there are bad sets of challenges for the rounds $`i<r`$, an efficient map Rd on Fr that may read $`\mathsf{pre}_r`$ without $f$, and a set $\mathcal{G}'$ of positions for each $`\mathsf{pre}_r`$, such that:

- **(F1)** Every accepted $\rho_r$ has $\mathrm{pos}(\rho_r)\subseteq\mathcal{G}'$.
- **(F2)** If no $\rho_i$ is bad, some $\rho_r$ is accepted and $|\mathcal{G}'|>\Theta$, then some $`D,\hat{f}_i`$ of these degrees have $`D(z_p)f_i(p)=\hat{f}_i(z_p)`$ for all $i$ and all $p\in\mathcal{G}'$, and $\mathrm{Rd}(\hat{f}/D)$ is a witness for $(x,y)$.

**Lemma S3 (columns).** Let $\varepsilon_r$ bound the probability that $\mathrm{pos}(\rho_r)$ lies in a fixed set of at most $\Theta$ positions.

(a) A type that names fractions meets (L), with its bad sets, $v=\Theta+1$ and any $e\ge 0$ with $2e\le v-k-2\bar{r}$. The decoder Dec solves one linear system over $B$ and calls Rd.

(b) Take the compiled IOP of Theorem 2 of [testing Reed–Solomon rows](../short-proofs/reed-solomon-polynomial-multipliers.md) on the statement $(x,y)$, with the points as its last challenge, $\bar{r}$ for its $r$, and a $\Theta$ in the range of that theorem that is at least $k+2\bar{r}-1$. It names fractions, with the errors and the map Rd of that theorem. This stays true if the verifier refuses further challenges.

*Proof.* (a) As $k\ge 1$, we have $`e<v`$. Let no $\rho_i$ be bad, and let the accepted $\rho_r$ have density above $\varepsilon_r$. By (F1), $|\mathcal{G}'|>\Theta$ and clean pairs have their positions in $\mathcal{G}'$. Take $`D,\hat{f}_i`$ from (F2). Given $v$ pairs with entries $`f'_i(p)`$, all but $e$ of them clean, Dec takes any nonzero solution of

```math
D'(z_p)f'_i(p)=\hat{f}'_i(z_p),\qquad\deg D'\le\bar{r}+e,\qquad\deg\hat{f}'_i<k+\bar{r}+e.
```

There is one: multiply $D$ and all $`\hat{f}_i`$ by the product of $X-z_p$ over the pairs that are not clean. Every nonzero solution has $D'\ne 0$, since otherwise each $`\hat{f}'_i`$ would have $v\ge k+\bar{r}+e$ roots and be 0 too.

At a clean pair, $`D'\hat{f}_i`$ and $`D\hat{f}'_i`$ both take the value $D(z_p)D'(z_p)f_i(p)$. Their difference has degree below $k+2\bar{r}+e\le v-e$, so it is 0, and $`\hat{f}'_i/D'=\hat{f}_i/D`$. Dividing $`D',\hat{f}'_1,\hat{f}'_2,\ldots`$ by their greatest common divisor leaves a denominator that divides $D$. So the tuple has the degrees of Fr, and Rd returns a witness by (F2).

(b) In the letters of that page, let $\mathcal{G}'$ hold the points of $S(g)$ that pass, and take the bad sets of the proof there. They read only the oracle, the statement, messages and earlier challenges. (F1) is the verifier's rule. For (F2), let no challenge be bad. An accepted $\rho_r$ makes the checks hold. That theorem has $`\Theta\ge\max(A-1,\deg^{*}E_l)`$. Since $|\mathcal{G}'|>\Theta$, there are $`D,\hat{f}_i`$ on $S(g)\supseteq\mathcal{G}'$, and more than $`\deg^{*}E_l`$ passing points make every $E_l(X,\hat{f}/D)$ zero. Off the bad sets, Rd then returns a witness. Further refusals keep (F1) and (F2). ∎

*Proof of Lemma S2.* Take the bad sets and the set $\mathcal{G}'$ from the proof of Theorem 2, and let Rd read the witness from the bit rows $`\mathrm{pp}\,\tilde{\phi}`$ that this proof derives from the fractions. (F1) is check (6). If some $\rho_6$ is accepted, then (1) to (5) hold. If also $|\mathcal{G}'|>\Theta$ and no challenge is bad, that proof shows that the rows solve the equations, which is (F2). All positions lie in a fixed set of $\Theta$ points with probability at most $\varepsilon_6$, so Lemma S3(a) applies. ∎

### The two leaves of a payment

A payment has one spend proof and two approval proofs. The *spend proof* is the row proof of Section D of [batching across provers](cross-prover-batching.md). Its witness is a table of bits that meets quadratic gates of its own and *glue equations*, which here are affine in the bits, $x$ and the ports $y$. We borrow that section's letters $`m,m_1,m_Q,n_o,d_{\vartheta},w_0,a^{*}`$, and write $\bar{r}$ for its $r$.

The *approval proof* shows knowledge of the secret behind a blinded key. It is the key proof of Appendix E of [the ledger with an end-to-end theorem](../systems/end-to-end-theorem.md), with any string as its statement and the blinded key as its port. Its $m=k$, $w_0$ and $`a^{*}`$ are those of that appendix. Both proofs have four rounds and equal strata, and their verifiers refuse challenges that are not valid in the sense of those pages.

**Corollary S4 (payment leaves).** Both types meet (L) with $`v=a^{*}`$ and $`2e\le a^{*}-k-2\bar{r}`$, where a witness of the spend proof is a table of bits that meets its gates and glue equations. The spend proof has the errors of Theorem D1 of its page, and the approval proof those of Theorem (key proof, knowledge) of its own. In particular, let the spend proof have $w_0\le 1{,}996$, $m_1\le 912$, $m_1+m_Q+n_o\le 2{,}061$ and $`d_{\vartheta}\le 2{,}513`$, and let the approval proof have 12 rounds per call. With the number $\ell$ of columns and the $t$, $k$ and $\bar{r}$ below, [we compute](../../code/recursion/merging-cutting-proofs-instance/counts.py) the rest of the table.

| Proof | $\ell$ | $t$ | $k$ | $\bar{r}$ | $v$ | $e$ | $-\log_2\varepsilon_i$ for rounds 1 to 4, at least |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Spend | 65,536 | 16 | 512 | 98 | 866 | 79 | 165.41, 116.70, 115.23, 99.89 |
| Approval | 6,400 | 25 | 160 | 19 | 307 | 54 | 145.45, 119.59, 117.37, 109.66 |

*Proof.* We show that both types name fractions, and apply Lemma S3(a). Put $`\Theta=a^{*}-1`$. Both theorems define $`a^{*}`$ as a maximum that is at least $k+3\bar{r}$, so $\Theta\ge k+2\bar{r}-1$. Let $\mathcal{G}'$ hold the points at which the column fits all four of the verifier's linear identities, and none if $\rho_2$ or $\rho_3$ is not valid. Then (F1) is the verifier's rule. Rd reads coefficients 0 to $m-1$ in the Laurent expansions at 0 of all components, which exist even if $D(0)=0$. For an approval proof, Lemma (key rows) of that appendix turns bits that meet gates and glue into a witness.

The bad sets are those of the two soundness proofs, taken on the whole oracle, and we check that they depend on the prefix alone. The first reads $f$. The second and third are empty unless the first challenge is not bad, the response $\mathsf{g}$ fits at least $`a^{*}`$ columns, and the bits read break a gate or glue equation. The third is also empty if $\rho_2$ is bad or not valid. These two read the fractions that $(f,\rho_1,\mathsf{g})$ names, the later messages and challenges of the prefix, and $x,y$, which precede $\rho_1$ and enter only the constant terms of equations.

Now let no $\rho_i$ be bad, some $\rho_4$ be accepted and $`|\mathcal{G}'|\ge a^{*}`$. Then $\rho_2,\rho_3$ are valid and the check on messages holds. The set that $\mathsf{g}$ fits contains $\mathcal{G}'$, so the fractions exist on it. If the bits broke a gate or glue equation, the last step of those proofs would leave fewer than $`a^{*}`$ points in $\mathcal{G}'$. This is (F2).

For equal strata $`\varepsilon_4=((a^{*}-1)/\ell)^t`$ serves, by the inequality of means. In the table, the spend proof has $`a^{*}=k+256+\bar{r}`$, and its middle errors are at most $2{,}513/2^{128}$ and $6{,}982/2^{128}$, since a row has only 32 components for its gates to read. The approval proof has $`a^{*}=k+128+\bar{r}`$ and $w_0=92$, and its middle errors are $339/2^{128}$ and $1{,}576/2^{128}$. ∎

To pass from such bits to a spend, we assume that the relation of a spend can be written as gates and glue within these sizes, whose solutions give its witnesses. Assumption P of Section 6 states this exactly, and settings 2 to 6 there rest on it.

## 5. Four slots, one vector

The longest message in Part 1 is the one with the vectors $\mathbf{v}$. Each slot sends 1,621 elements of $K$, which the parent must hash and then copy into a wide row. To merge more proofs at once, we pass a polynomial through the slots' vectors and send only its value at a random point. This costs two more rounds.

Check (3) reads each vector too, so we first move its linear term into the gates. After round 4, add to $\hat{S}$ one linear gate $\langle(U+\xi_3U')(\xi),\cdot\rangle$ for each family $U$ of fixed weights that a slot can have. In $\hat{\Gamma}$, weigh it by 1 for slots with that family and by 0 for the others. Check (3) then reads only $J$. The number $\bar{m}$ of gates includes the new ones. The type below has four of them, one for each class of child types.

Now fix distinct $z_c\in K$ for the $\bar{c}$ slots, and let $\mathbf{v}(Z)$ have degree below $\bar{c}$ and $\mathbf{v}(z_c)=\mathbf{r}^c(\xi)$, the folded row of slot $c$. With $\bar{d}$ the degree of the gates, the last rounds become these.

| Round | Message | Challenge |
| --- | --- | --- |
| 5 | $J^c$ for every slot | $\xi_4$ |
| 6 | $J'(Z)=\hat{S}(\xi_4;\mathbf{v}(Z))$, of degree at most $\bar{d}(\bar{c}-1)$ | $\xi_5$ |
| 7 | $\mathbf{v}=\mathbf{v}(\xi_5)$ | $\theta$ |
| 8 | $\mathsf{g}'$, with the Lagrange weights at $\xi_5$ in place of $\xi_5^{c-1}$ | the positions |

Check (4) becomes $`J^c(\xi_4)=\mathsf{nv}_cJ'(z_c)`$ for each $c$, together with $\hat{S}(\xi_4;\mathbf{v})=J'(\xi_5)$. Check (5) reads the one vector $\mathbf{v}$.

**Theorem S5 (one vector).** Theorem 2 holds for these eight rounds, with $\varepsilon_1,\ldots,\varepsilon_4$ as there, $\varepsilon_8$ equal to its $\varepsilon_6$, and

```math
\varepsilon_5=\frac{2\bar{m}-2}{|K|},\qquad\varepsilon_6=\frac{\bar{d}(\bar{c}-1)}{|K|},\qquad\varepsilon_7=\frac{k+16\bar{r}-1}{|K|-2^{64}}.
```

In the encoding of Theorem 3(ii), Check is hash-linear (a list of conditions of the four kinds) with one form on bits and one vector.

*Proof.* Take the rows $`\mathrm{pp}\,\tilde{\phi}`$ for all slots, let stars mark the honest messages for them, and let an equation or the evaluation of slot $c$ be false. As for Theorem 2, off the bad sets $`P_2(\xi_2)\ne P_2^{*}(\xi_2)`$ at $c$, so $`J^c\ne J^{c*}`$. Off the fifth bad set,

```math
\mathsf{nv}_cJ'(z_c)=J^c(\xi_4)\ne J^{c*}(\xi_4)=\mathsf{nv}_cJ^{\prime*}(z_c).
```

So $`J'\ne J^{\prime*}`$, and off the sixth $`\hat{S}(\xi_4;\mathbf{v})=J'(\xi_5)\ne\hat{S}(\xi_4;\mathbf{v}^{*})`$. Hence $`\mathbf{v}\ne\mathbf{v}^{*}=\mathrm{pp}\,\mathbf{u}`$ for the folded fraction $\mathbf{u}$, and the proof ends as there. We used no other slot's native value. In the encoding, the linear gates are read on the message, so they are of kind (a). ∎

Check (4) has to be made slot by slot. Nobody recomputes the native value of a dead slot, so if the checks were summed, a prover could choose that value last and cancel the error of a live slot. [A toy with two slots](../../code/recursion/merging-cutting-proofs-instance/eight_rounds.py) carries out this forgery.

**Parameters.** Our four-slot type has $\bar{c}=4$ and $\bar{m}=200$, with $28\cdot 64$ calls and two wide rows per slot. It packs 32 bit rows into each polynomial, of length $2k$, by the dual form of Theorem 3 of [testing Reed–Solomon rows](../short-proofs/reed-solomon-polynomial-multipliers.md), with $`B_0=\mathbb{F}_2`$, $\mu=2$ and $H=k$. That theorem reads the bit rows from the fractions and replaces the last step of the proof. It gives $`\deg\mathsf{g}'<2k+255`$ and the same $\varepsilon_7$, if $\Theta\ge 2k+254+\bar{r}$. Check stays hash-linear: (5) now applies the trace to every second coefficient of $\mathsf{g}'$, which is still one form on bits, and (6) is of kind (a) for any multipliers. The type draws $\psi',\psi''$ from $`\mathbb{F}_{2^{32}}`$, and has $\ell=65{,}536$, $t=29$, $\bar{r}=690$ and $\Theta=2k+3\bar{r}-1$. So $\varepsilon_1$ is that of Section 4 with $2k$ for $k$ and $2^{32}$ for $|K'|$. [We compute](../../code/recursion/merging-cutting-proofs-instance/four_slots.py) these errors.

| Round | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $-\log_2\varepsilon_i$ | 116.7 | 126.4 | 119.7 | 118.8 | 119.4 | 124.4 | 114.4 | 105.1 |
| Grinding bits $b_i$ | 10 | 18 | 10 | 10 | 10 | 10 | 10 | 17 |

This type also fits in itself. With 64 subroots, Check [takes 1,736 calls](../../code/recursion/merging-cutting-proofs-instance/counts.py) by the rule of Part 1, and a slot has room for 1,776. One such merge leaves 581 bytes in the log, where three merges of two leave 421 each.

It costs little in the bound. For ideal oracles and under Assumption P, adding this type to setting 4 of Section 6 [takes it](../../code/recursion/merging-cutting-proofs-instance/four_slots.py) from 114.0 to 113.7 bits with 62-byte digests, and from 102.8 to 102.3 with 56-byte digests. These are $\log_2$ of the work at which the extraction bound reaches 1/2, rounded down.

## 6. The prototype's formats

[The prototype](../../code/recursion/oracle-free-merging) of Section 6 asks its oracle in a slightly different way from Definition 2. Chiefly, a node's query comes in two steps. An *inner* query hashes the round's fields once, and a short *outer* query is repeated for each try of the grinding. We show that extraction survives this. [A second verifier](../../code/recursion/oracle-free-merging/tests/reference.py) tests the prototype's objects against the queries and rules below.

A type byte names a slot's list of children: one node, the three proofs of a payment, or the empty list of a *void* slot.

| Query to $G$ | Input, in order |
| --- | --- |
| id of a node type | a chain over all types, parameters and both caps, then the type's own number and parameters |
| inner, round 1 | id, label, height; the type, size and $`\mathsf{nm}_c`$ of every slot, live, dead or void; $d_1$ |
| inner, round $i>1$ | the link $`\mathsf{lk}_{i-1}`$, label, $d_i$; all evaluations $\omega_c$ if $i=3$ |
| outer, once per try | inner answer, nonce, $b_i$. It gives $`g_i,\mathsf{lk}_i,\rho_i`$ in disjoint parts |
| child's name | for a node, $`\mathsf{lk}_r`$, label, all native values; for a payment, ids and last links, with a label. A void slot makes no query and uses 0 |
| $`\mathsf{nm}_c`$ | the parent's id, label, the parent's height, type, $c$, size, child's name, the parent's $d_1$ |
| leaf, round $i$ | id, $`x,d_1,\mathsf{lk}_1,\ldots,d_i`$, $i$. It gives $`\mathsf{lk}_i`$, which contains $g_i$, and $\rho_i$ |

Each round and use has its own label, and the outer query is known by its length, which no labeled query shares. The ids of leaves are fixed strings. The $x$ of an approval proof is a hash of the transaction, which we take as a string.

Leaf queries go to SHA-256 and the others to keyed BLAKE3, as two parts of $G$. A leaf needs a long answer, so it hashes its query with a counter $0,1,2,\ldots$ appended and joins the outputs. We treat the joined string as one answer of $G$, both when it is read and when M programs it. The final proof uses other keys. We assume that these calls [act as random oracles](../systems/hash-modes.md).

**Native rules.** Every slot has a type that id allows. At a live slot V takes the type from the child, and tests that the child's height, which is 0 unless it is a node, is below the parent's. It sets the slot's size to $\sum(1+\mathsf{sz}')$ over all slots of a child node, and to 0 otherwise. A dead slot stores its type and size in 3 bytes. It may not be void, and over a payment its size is 0. Every node has $\mathsf{ht}\le 64$ and $`\bar{c}+\sum\mathsf{sz}_c\le 8{,}190`$, and some slot that is live and not void. The word of a void slot holds only local data, and its $\varphi_c$ omits the child's port.

M is the program that runs the whole experiment of Definition 4. A *clash* there is a new link or name that equals an earlier one, or that equals a field parsed as a link or name in its own query or an earlier one. In the new formats more answers point from one query to the next, so we widen that event. Call node ids with their chain, inner answers, links and both kinds of names *heads*. Each has 256 bits.

**Lemma S6 (the prototype's queries).** Let a clash range over heads and fields parsed as heads, and let M ask the ids first. Let M program only leaf queries, in the order of Definition 4, with links that are uniform given the past and $\rho_i$, their grinding bits $g$ included. (So a simulator grinds as a prover does.) Read the outer query as $q_i$ if its last field is the $b_i$ of its type and round, as in all queries of V. Then the results of Section 3 hold. A query under a further label whose first field, parsed as a head, is a node's $`\mathsf{lk}_i`$ may be read as an entry of $\rho_i$, if V uses only entries whose index is fixed by $q_1$.

*Proof.* A query gives one head, which is uniform given the past while $g$ is not yet drawn, so the bound of Lemma 1 stands. The label and the id, if any, fix the places of heads in a query. Without a clash, each head that V computes has one preimage, asked earlier. So an outer query fixes type, header, digest and clear part before it is answered, and $q_1$ fixes the contents as in Lemma 1. Only outer queries with the right $b_i$ become fork points, so Lemma 2 stands. The type byte tells a void slot, and heads met in naming count as part of the content. Finally, no query that starts with $`\mathsf{lk}_i`$ is asked before $`\mathsf{lk}_i`$ is drawn, and none is programmed, so its answer may be drawn along with the link. The entries that V uses are named before that, so the prover has no choice among them. ∎

The extractor weighs each slot by its declared size, and the condition (Wt) of Section 2 asks that a live slot's weight cover those of the slots just below it. A cut must not be able to change these numbers.

**Lemma S7 (sizes survive cuts).** Without a clash, $q_1$ of a node fixes its height and the type and size of every slot. Both weights of Section 2 meet (Wt), however a node is cut.

*Proof.* The inner query of round 1 holds these fields. So weights, layouts and all $U$ are fixed before $\rho_1$, and other bytes in a dead slot give another $q_1$, last link and name. Let $c$ be live over a node. Through $`\mathsf{nm}_c`$, the child's name and its links, $q_1$ fixes the child's first query, with its height and its sizes $\mathsf{sz}'$. V summed the sizes that it hashed there, over live, dead and void slots. So $`\mathsf{sz}_c=\sum(1+\mathsf{sz}')`$ and the height falls, as Section 2 asks. Over a payment or a void slot, the sum in (Wt) is 0. ∎

It would not be enough to hash sizes only in $`\mathsf{nm}_c`$, because V never opens the name of a dead slot. An attacker could show a node over two different merges of the same size twice, each time with the other slot dead at size 0. Both merges would need explaining, and the parent's size would count one. [A toy that tries such cuts](../../code/recursion/merging-cutting-proofs-instance/size_rule.py) breaks the size rule in that format, and never in ours.

**Smaller differences.** The prototype adds a *mask* to each native value, as the weight of the gate 0. The mask is an entry of $\rho_4$, indexed by $c$ and the child's name, which $q_1$ fixes at a live slot. It lies in $`\mathsf{pre}_5`$ and leaves check (3) unchanged, so Theorem 2 holds. We claim no hiding from it, since $J$ and $\mathbf{v}$ reveal it. Also, polynomials are written in a binary basis graded by degree, the spare coefficients of $\mathsf{g}'$ stay within the threshold $\Theta$, and positions have a relative bias below $2^{-20}$. Last, $\theta$ is drawn from $K$ and refused if it lies in $K'$, so every record that gets a name has a good $\theta$.

## 7. A lie under a lie

An example shows why a slot must carry the weight of those below it. The extractor's routine Read learns a word from its evaluations in reruns. A run is *true* if its evaluation is right, and *false* otherwise. By Lemma 4, Read may miss the word on true runs, with a probability of up to about $\alpha$ times that of the false runs. Here $\alpha$ is a small parameter of Read.

Let top 3 hold node 2, which holds leaf 1. After seeing the point at which node 2 must evaluate its word, the prover is honest with probability $z$. Otherwise it sends a false evaluation, so that body 2 fails Check. It then shows the object only if a challenge of proof 3 is bad, which has probability $\varepsilon$. In such a run, in the terms of Section 3, item 3 is caught, and item 2 is false but not opened.

Read at item 2 thus sees true and false runs in the ratio $z:\varepsilon$, and it misses if $z$ is below about $\alpha\varepsilon$. Those honest runs go unexplained although nothing went wrong in them, and the only event that can pay for them is the bad challenge one level up. So the caught item costs $\alpha\varepsilon$ more than its own $\varepsilon$. This is the condition $\Psi\ge w'-1=\alpha$ that (Wt) puts on the slot of 3.

## 8. The slot of a payment

At the bottom of the tree, a slot holds the spend proof and the two approval proofs of Part 4. Their verifiers differ from a node's, yet the slot has to check them with the same gates. It can, because each makes only one nonlinear test of the body besides hashing, and that test is a sum of products in $K$. This is what the 46 product gates are for.

**The two verifiers.** We borrow the letters of the pages cited in Part 4, with $K$ for their $F$ and $K'$ for their $`K_{64}`$. So $g$ indexes a leaf's gates. The *step* $\mathsf{s}$ is 2 for the spend proof and 1 for an approval proof, and a leaf's rows have length $k=\mathsf{s}m$. A column holds $w_0$ symbols and one element of $K'$. After the commitment come three messages: $\mathsf{g}$, with $k+\bar{r}$ elements of $K'$; then $P$, with $2m-1$ elements of $K$; then $z_1,z_2,z_3$, with $k+128\mathsf{s}$ symbols each.

A polynomial $z=\sum_I\varsigma_IX^I$ over $B$ interleaves $16\mathsf{s}$ binary polynomials, its *components*, indexed by $c'=(p,u)$ with $`p<\mathsf{s}`$ and $`u<16`$. With $`(e_u^{*})`$ the trace-dual of the leaf's basis of $B$, put

```math
z_{c'}(Z)=\sum_j\mathrm{Tr}(e_u^{*}\varsigma_{\mathsf{s}j+p})Z^j,\qquad\mathrm{rd}(z)(Z)=\sum_j\mathrm{Tr}(\varsigma_{\mathsf{s}j+\mathsf{s}-1})Z^j.
```

Both verifiers make three tests.

- **(V1)** The challenges are valid. This reads nothing else.
- **(V2)** At each opened point, $\mathsf{g}$ and $z_1,z_2,z_3$ are combinations of the column, with weights from the record. The error lies in $K'$ for $\mathsf{g}$, and in $B$ for the others.
- **(V0)** The messages satisfy

```math
P(\xi)=\sum_g\kappa_gA_g(z_{1c'}(\theta_1))B_g(z_{2c'}(\theta_2))+\xi\sum_{c'}\gamma_{c'}z_{1c'}(\theta_1)+\mathrm{rd}(z_3)(\theta_2).
```

Here $A_g,B_g$ are linear forms on the components, fixed by the type, and $`\xi,\theta_1,\theta_2,\kappa_g,\gamma_{c'}`$ come from the challenges. The constant term of $P$, called pub, is not sent. It is a function of the record, plus a sum of the ports' bits with weights from the record. Nothing else in the three tests reads a port, since ports enter only the glue equations. Those are affine in the bits of rows and ports together, with coefficients fixed by the type and a constant term computed from $x$.

**Paths and digests.** Elements of $K'$ and $K$ are written as 4 and 8 symbols on the basis $`\beta_{16i}`$. A Merkle leaf hashes a 32-byte salt, the column and its position (one symbol). A path ends in one of $2t$ subroots, two per stratum. Let $`\mathsf{rt}_1`$ be the hash of the ports and subroots, and $`\mathsf{rt}_2,\mathsf{rt}_3,\mathsf{rt}_4`$ those of the three messages. As in Part 1, a string of $j$ bytes takes $\lceil(j+8)/136\rceil$ calls. Of these strings, only that of $`\mathsf{rt}_1`$ takes $\lceil j/128\rceil$ instead.

The digests come from a chain. It starts at $`\mathsf{c}_0`$, a free 32-byte string followed by a 32-byte id, and continues with $`\mathsf{c}_i=h(\mathsf{c}_{i-1},\mathsf{rt}_i,\text{nonce})`$. This is a single call, with a 6-byte nonce and with tag and padding in the last symbol of the rate. The digest $d_i$ is $`\mathsf{c}_i`$ truncated to $\sigma'$ bits, where $16\mid\sigma'$. With the free string and the nonces counted in $\tau_i$, it meets Definition 2: two $\tau_i$ with the same $d_i$ differ in the input of the last call or, going back, in the inputs of a hash with equal outputs.

**The predicate.** Unlike the types of Part 3, the spend proof has three ports of 64 bytes, an anchor and two blinded keys. Each approval proof has one. The slot's $\varphi_c$ applies the predicate of Part 3 to the anchor, and says that the port of approval proof $i$ is blinded key $i$. Lemma S1 holds, with the same proof, for nodes and for the anchor of a spend proof.

**The layout.** Calls, gates and the word are as in Part 1. The work is in (V0), whose factors are made of traces and so are not linear in the symbols. We reach them in two hops, both inside wide row 0. First we tie a *group* of 16 entries $`Y_0,\ldots,Y_{15}`$ to linear forms in the symbols, as for E10. Then fixed weights on the bits of the groups give the factors $A_g$ and $B_g$, which we store as *operands* where a product gate multiplies them.

Each gate $g$ of the three proofs has its own $`i<46`$, and its operands are entries $i$ and $64+i$. The groups start at entry 128. A proof has one group for each pair $(z_a,p)$ with $a\le 2$ and $`p<\mathsf{s}`$, which serves all 16 components $(p,u)$. It also has a *last* group, for the last two terms of (V0) and the port terms of pub. Write the sum of these as $`\sum\gamma_{I,j}\mathsf{bit}_{I,j}`$, over the bits $`\mathsf{bit}_{I,j}=\mathrm{Tr}(\beta_j^{*}\varsigma_I)`$ of hashed symbols $\varsigma_I$.

The slot keeps E0 to E3, where E3 now also fixes positions and ids, and unused calls keep E0 to E2. It adds the following equations. If (V1) fails for a proof, the weights that P3, P4 and P6 take from its record are 0.

|  | Equation | Kind | Number |
| --- | --- | --- | --- |
| P1 | E4, ending at the subroot that the position names in the string of $`\mathsf{rt}_1`$ | (a) | 4 per hash |
| P2 | In of the call for $`\mathsf{c}_i`$ has the halves $`\mathsf{c}_{i-1}`$ (if $i>1$) and $`\mathsf{rt}_i`$, and its Out starts with $d_i$ | (a) | 12 per call, 8 for $i=1$ |
| P3 | (V2), with its errors in $`K'+\beta_{64}B+\beta_{80}B+\beta_{96}B`$ | (a) | 1 per column |
| P4 | In the group of $(z_a,p)$, $`Y_i=\sum_j\theta_a^{j/2^i}\varsigma_{\mathsf{s}j+p}`$ over the symbols of $z_a$. In the last group, $`Y_i=\sum\gamma_{I,j}^{1/2^i}\beta_j^{*}\varsigma_I`$ | ties | 16 per group |
| P5 | The operands of $g$ are $A_g$ and $B_g$ of the values $`\sum_i(e_u^{*}Y_i)^{2^i}`$ in the groups of $z_1$ and of $z_2$, read on the bit rows of the wide row. Entries of wide rows outside operands and groups are 0 | fixed $U$ | 1 per entry |
| P6 | $P(\xi)$ without its port terms is $\sum_g\kappa_g\cdot(\text{product gate of }g)$, plus $\sum_iY_i^{2^i}$ over the last group | gates, fixed $U$ | 1 per proof |
| P7 | The gate 1, weighed by 1 if (V1) fails and by 0 otherwise, is 0 | (a) | 1 per proof |
| P8 | $\varphi_c$ | (a), (d) | |

As in Appendix A, a slot has $64j$ calls and $j'$ wide rows.

**Proposition S8 (payment slot).** Let the three proofs have at most 46 gates in all, and let their calls and the 16 of $\varphi_c$ fit a slot with $j'\ge 1$. Then E0 to E3 and P1 to P8 are a row system on the 196 gates, with its layout and all $U$ fixed by the types. For each content, the word of every bit solution is valid, and all passing bodies and local data extend to a solution. So (N) holds for such slots, with the errors of Theorem 2 or S5.

With the parameters of Appendix A, a spend proof with $w_0\le 1{,}996$ and at most 26 gates, and two approval proofs with $w_0=92$ and 10 gates each, take at most 1,443 calls. They fit every slot with $j\ge 23$ and $j'\ge 1$.

*Proof.* As in Theorem 3(i), the bit solutions of E0 to E3 are runs of $h$ on strings that the word gives, and the symbols of these strings and of their hashes are sums of gates. So P1 and P2 are the tests of paths and digests. The sum of spaces in P3 is direct, since the $`\beta_{16i}`$ are a $B$-basis of $K$ whose first four elements span $K'$. So P3 is (V2). P7 is (V1), and P8 is $\varphi_c$, with fixed weights on $y$.

An entry of a wide row is $Y=\sum_j\beta_jb_j$, where the $b_j$ lie in bit rows that have cells of their own. For a constant $e$, weights that do not depend on the content can therefore read $(eY)^{2^i}=\sum_j(e\beta_j)^{2^i}b_j$. By P4,

```math
\sum_{i<16}(e_u^{*}Y_i)^{2^i}=\sum_j\theta_a^j\,\mathrm{Tr}(e_u^{*}\varsigma_{\mathsf{s}j+p}),
```

which is component $(p,u)$ of $z_a$ at $\theta_a$. In the last group, likewise, $`\sum_iY_i^{2^i}=\sum\gamma_{I,j}\mathsf{bit}_{I,j}`$. So by P5 the operands are the factors in (V0), and P6 is (V0). Records enter only the weights of gates. Conversely, given passing bodies, run the calls and set each entry to the value that P4 or P5 names. Any finite list of equations can be given distinct monomials of degree at most 3, so Theorem 2 applies.

The $5+3+3$ groups fill entries 128 to 303. [We count](../../code/recursion/merging-cutting-proofs-instance/final_proof.py) these calls.

| Hashed | Spend, bytes | Calls | Approval, bytes | Calls |
| --- | --- | --- | --- | --- |
| Columns | 4,034 each | $16\cdot 30$ | 226 each | $25\cdot 2$ |
| Path steps | 128 each | $16\cdot 11$ | 128 each | $25\cdot 7$ |
| Ports and subroots | 2,240 | 18 | 3,264 | 26 |
| $\mathsf{g}$ | 4,880 | 36 | 1,432 | 11 |
| $P$ | 8,176 | 61 | 5,104 | 38 |
| $z_1,z_2,z_3$ | 4,608 | 34 | 1,728 | 13 |
| The chain | | 4 | | 4 |
| Total | | 809 | | 317 |

Finally, $809+2\cdot 317=1{,}443$, and there is room for $64\cdot 23-16=1{,}456$. ∎

The slot sees a leaf's relation only through its sizes, ports and weights. The spend's sizes here are those of Assumption P.

## 9. The final proof

The body of a two-slot merge proof [has 176 to 191 kB](../../code/recursion/merging-cutting-proofs/bit_table.py). Once no more merges are wanted, a final proof of about 28 kB can replace it. Like a slot, it proves knowledge of bodies that pass Check. A merge proof must have few rounds, since each leaves a digest in the log. V hashes the final proof's messages itself, so this proof can afford over two hundred short rounds, and it uses them to commit to less.

A slot commits to four states of each call, and needs equations to join them. The final proof commits to one state, from inside the call, and *defines* the input and output by running Keccak backward and forward from there. Any 1,600 bits then describe a true call. We reduce all of Check to one linear claim on the inputs and outputs. Sumchecks walk this claim inward from both ends until it is a linear claim on the committed states, which one opening of the commitment settles.

[Kostrzewa et al.](https://eprint.iacr.org/2025/1764) also check batches of Keccak calls by sumchecks through uncommitted rounds, and [Baum et al.](https://eprint.iacr.org/2026/109) use the low degree of the inverse round to approach Keccak from both sides. [Diamond and Posen](https://eprint.iacr.org/2024/504) show how to open claims on bits from a commitment to packed symbols. Section D of [the short batch proof](../short-proofs/short-batch-proof.md) is a close relative that commits to each call's input.

The letters of this Part are its own, except for $`B,K',K,\beta,\chi,\mathcal{L},\mathsf{RC},\mathbf{a}_i,h,G,G',T,\kappa,\varphi_{\top}`$, V and M. Here $G'$ is the final proof's own random oracle, independent of the log's $G$. We write $\mathsf{p}$ for the permutation and $q$ for $|K|$.

### The equations

The tops are nodes of Section 4 or Part 5, on the gates of Part 1 and encoded as in Theorem 3(ii), and $`\varphi_{\top}`$ is of kind (a). The statement lists the public values and, for each top in order, its id and the name of its record, which V computes. The ids give each call in the tops' Check its own *site* $`c<J`$, where $16\mid J$, and $`\mathrm{Out}_c=\mathsf{p}(\mathrm{In}_c)`$. Put $l=\lceil\log_2J\rceil$.

Nearly all of Check is affine in the bits of these states. The exception is check (4), which evaluates the gates on a vector over $K$, so we must say which polynomials the gates are. On five entries, take

```math
\chi(y)_i=y_i+(y_{i+1}+1)y_{i+2},\qquad\chi^{-1}(y)_i=y_i+(y_{i+1}+1)\chi(y)_{i+2}.
```

On bits these maps are inverse, as the 32 cases show. For $x,\varkappa_0,\varkappa_1\in K^{1600}$, one round back and two rounds forward are

```math
\mathrm{Bk}(x)=\mathcal{L}^{-1}\chi^{-1}(x),\qquad\mathrm{F}(x;\varkappa_0,\varkappa_1)=\chi\mathcal{L}(\chi\mathcal{L}(x+\varkappa_0)+\varkappa_1).
```

Let a vector $\mathbf{v}\in K^{1621}$ have state $x$, round entries $\delta_j$ and selector $\varsigma$. Its Fw is $\mathrm{F}(x;\varkappa_0,\varkappa_1)+\varkappa_2$, with $`\varkappa_i=\sum_{j<4}\delta_j\mathsf{RC}_{3j+i}`$. So a combination of gates is an affine form in $\mathbf{v}$ plus a *carried term*

```math
\langle U,\mathrm{F}(x;\varkappa_0,\varkappa_1)\rangle+\langle U'+\varsigma U'',\mathrm{Bk}(x)\rangle+\sum_{i<46}U'''_ix_ix_{64+i}.
```

Let $`\mathbf{v}_1,\ldots,\mathbf{v}_m`$ be the vectors that the tops send, one for each slot of a six-round top and one for an eight-round top.

**Lemma S9 (equations).** There is a list of equations, with coefficients computed from the records and public values, that the states $`(\mathrm{In}_c)`$ meet exactly when they are the runs of $h$ on bodies that pass Check and $`\varphi_{\top}`$. Unused sites are free, and the bodies are read off In and Out. Each equation is $K$-affine in the bits of all $`\mathrm{In}_c,\mathrm{Out}_c`$, except for carried terms on the $`\mathbf{v}_j`$, whose entries are such affine forms.

*Proof.* The ids fix which sites start a sponge, and there we take the Out before as 0. On the rate, a block of a string is In plus the Out before, and the capacity of In must be that of the Out before. Capacities, tags, padding and tails, packed on $\beta$, give affine equations, which hold exactly when the calls are sponges on strings of the right form. By Theorem 3(ii) and Part 5, the other tests are of kinds (a) and (b), which are affine in bits, or of kind (c), on the vectors sent. ∎

### The table and the two stages

The *table* holds a state $`w_c\in\mathbb{F}_2^{1600}`$ at each site $`c<2^l`$, with $w_c=0$ for $c\ge J$. Where in the call should it sit? Two layers of multiplications go two rounds forward, but only one round back. So we take $`w=\chi(\mathcal{L}\mathbf{a}_3)`$, which has eight rounds ahead of it and four behind, and reach both ends in four moves. Put $f^0=b^0=w$, $`\mathsf{RC}_{-1}=0`$ and, for $`d<4`$,

```math
f^{d+1}=\mathrm{F}(f^d;\mathsf{RC}_{3+2d},\mathsf{RC}_{4+2d}),\qquad b^{d+1}=\mathrm{Bk}(b^d)+\mathsf{RC}_{2-d}.
```

Then $`f^d=\chi(\mathcal{L}\mathbf{a}_{3+2d})`$ for $d\le 4$ and $`b^d=\chi(\mathcal{L}\mathbf{a}_{3-d})`$ for $d\le 3$, so $\mathrm{In}=b^4$ and $`\mathrm{Out}=f^4+\mathsf{RC}_{11}`$. The map $w\mapsto\mathrm{In}$ is a bijection, so every site holds a true call.

Each move splits into two quadratic stages, (B) and then (A). A linear form on the outputs of a stage is a single inner product in its inputs, which we call *wires*.

**Lemma S10 (two stages).** For $x,y,\varkappa_0,\varkappa_1\in K^{1600}$, let $\mathbf{t}=\mathcal{L}(x+\varkappa_0)$ and $\mathbf{t}'=\mathcal{L}(\chi(\mathbf{t})+\varkappa_1)$. On each five entries, let $`n_i=\chi(y)_i`$ for $`i<4`$, and $`n'_4=y_1(y_3+1)`$.

(A) $\langle U,\mathrm{F}(x;\varkappa_0,\varkappa_1)\rangle+\langle U',\mathrm{Bk}(y)\rangle$ is an inner product $\langle\mathbf{a},\mathbf{b}\rangle$ of length 1,921, with entries affine in the wires $`\mathbf{t}',y,n,n'_4`$.

(B) An affine form in those wires is such a product, with entries affine in the wires $\mathbf{t},y,\varkappa_1$.

In both, one entry of $\mathbf{a}$ is 1. The entry of $\mathbf{b}$ beside it, the *rest*, can take any further summand.

*Proof.* Expanding gives

```math
\chi^{-1}(y)=(n_0+n_2+y_2+y_4n'_4,\ y_1+(y_2+1)n_3,\ n_2+(y_0+1)n'_4,\ y_3+(y_4+1)n_0,\ y_4+(y_0+1)n_1).
```

In each case, three wires cover five products. Each product here has a factor among $y_0,y_2,y_4$. Each product in $`n_0,\ldots,n_3,n'_4`$ has one among $y_1,y_3,y_4$, and each in $\chi(\mathbf{t}')$ or $\chi(\mathbf{t})$ has one among entries 0, 2 and 4. Put a stage's $2\cdot 3\cdot 320$ such wires in $\mathbf{a}$, their weighted cofactors in $\mathbf{b}$, and all terms of degree at most 1 in the rest. ∎

**The committed rows.** We write polynomials over $B$ in the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), whose element $X_I$ is the product of the $s_i$ over the bits $i$ that are set in $I$, where $s_0=X$ and $`s_{i+1}=s_i^2+s_i`$. Fix a row length $k=64k'$. A symbol packs the same bit of 16 sites: for bit $`z<64`$ of Keccak's lane $`\lambda<25`$, and $`\eta<J/16`$,

```math
\sigma(\eta;\lambda,z)=\sum_{u<16}\beta_u(w_{16\eta+u})_{\lambda,z}.
```

With $\eta=k'R+\eta'$ and $`\eta'<k'`$, this symbol is the coefficient of $`X_{z+64\eta'}`$ in a row $`F_{R,\lambda}\in B[X]`$ of degree below $k$. There are $n_F=25\lceil J/(16k')\rceil$ rows, and their other coefficients are *spare*. Any such rows define a table.

### The protocol

The verifier holds a running claim with value $\nu$, into which constants always move. Challenges are uniform, and lie in $K$ unless we say otherwise. The vectors of (A) and (B) are padded with zeros to length $2^{11}$. To *fold* a vector at $Z$ is to add $1+Z$ times one half to $Z$ times the other. Folding over all sites at $\mathbf{r}$ gives site $c$, with bits $c_i$, the weight $\mathrm{eq}(\mathbf{r},c)=\prod_i(1+r_i+c_i)$.

Most rounds are of three kinds. In the first two, the prover names a polynomial $C=C_0+C_1Z+C_2Z^2$. The verifier draws $\varrho$, everything is folded at $\varrho$, and $\nu$ becomes $C(\varrho)$.

- A *sum round* halves the vectors in a claim $\nu=\langle\mathbf{a},\mathbf{b}\rangle$. The honest $C$ is the inner product of their folds at $Z$. The prover sends $C_0,C_2$, and the verifier sets $C_1=\nu+C_2$.
- An *eq round* removes bit $i$ of the site from a claim $\nu=\sum_c\mathrm{eq}(\mathbf{r},c)\Phi(\text{wires of }c)$ with $\deg\Phi\le 2$. The honest $C$ is the sum over the other bits, with their factors of eq, of $\Phi$ on the wires folded at $Z$. The prover sends $C_1,C_2$, and the verifier sets $C_0=\nu+r_i(C_1+C_2)$.
- *End* removes the product from a claim $\nu=\hat{a}\hat{b}$ on fully folded vectors. The prover sends $\tilde{a}$, honestly $\hat{a}$, and the verifier draws $\theta$. The new claim is $\theta\hat{a}+\tilde{a}\hat{b}=\theta\tilde{a}+\nu$, which is affine in the wires.

A *parameter set* fixes $J$, $m$, $k$, a power of two $\mu\le 64$, a degree $\bar{r}$, the number $t$ of openings, the grinding bits and the number of variables in step 2. A fixed list assigns it from the tops' ids, with $m$ their number of vectors and $J$ at least their number of calls. V refuses tops that have none. Put $H=k/\mu$, and pad $m$ to a power of two, $m'$. The $\ell=2^{16}$ points of $B$ are the leaves of a binary tree, and $t$ fixes subtrees $\Sigma_1,\ldots,\Sigma_t$, of one height or two adjacent ones, that partition them.

1. *Commit.* The prover commits to the column $`(F(x))_F`$ at each $x\in B$. It also sends $`\tilde{\varsigma}_j`$ for $j\le m$, honestly the selector $\varsigma_j$ of $`\mathbf{v}_j`$. The verifier draws multipliers $`Z_{a,F}\in B[X]`$ of degree at most $\bar{r}$, for $`a<2`$.
2. *Sum the equations.* The prover sends $`g_a=\sum_FZ_{a,F}F`$, of degree below $k+\bar{r}$. In the carried terms the constant $`\tilde{\varsigma}_j`$ replaces $\varsigma_j$, and the equations $`\tilde{\varsigma}_j=\varsigma_j`$ join those of Lemma S9. The ids give each equation its own monomial of degree at most 3, and the verifier draws the variables. The weighted sum is one carried term per vector plus an affine form $\Lambda$. The claim is that it is 0.
3. *Remove the carried terms.* Apply (A) with $y=x$ to the $m'$ terms side by side, with $\Lambda$ and the products $`x_ix_{64+i}`$ in a rest. Run $11+\log_2m'$ sum rounds and End. Do the same with (B), using 46 more places per vector for the products. The claim is now affine in the $`\mathbf{v}_j`$ and $\Lambda$, so it reads $`\nu=\sum_c\langle W_c,(\mathrm{In}_c,\mathrm{Out}_c)\rangle`$, with $W_c=0$ at unused sites.
4. *Give all sites the same form.* After $l$ sum rounds on the bits of $c$, the claim is $\nu=\sum_c\mathrm{eq}(\mathbf{r},c)(\langle U,f_c^4\rangle+\langle U',b_c^4\rangle)$.
5. *Walk inward.* For $d=3,\ldots,0$, take $x=f_c^d$ and $y=b_c^d$. With (A) and then with (B), run $l$ eq rounds, 11 sum rounds and End. Each time, the challenges of the eq rounds become the new $\mathbf{r}$. This leaves $\nu=\sum_c\mathrm{eq}(\mathbf{r},c)\langle U,w_c\rangle$.
6. *Pass from bits to symbols.* Split $\mathbf{r}=(\mathbf{r}',\mathbf{r}'')$ along $c=16\eta+u$. The prover names 16 values $\psi_u$, honestly $`\sum_{\eta}\mathrm{eq}(\mathbf{r}'',\eta)\langle U,w_{16\eta+u}\rangle`$. It sends the 15 nonconstant coefficients of their multilinear polynomial, and $\sum_u\mathrm{eq}(\mathbf{r}',u)\psi_u=\nu$ fixes the constant one. The verifier draws $`\gamma_0,\ldots,\gamma_{15}`$. It puts $`\nu=\sum_{j,u}\gamma_j\psi_u^{2^j}\beta_u`$ and $`A(\eta;\lambda,z)=\sum_j\gamma_j(\mathrm{eq}(\mathbf{r}'',\eta)U_{\lambda,z})^{2^j}`$, with $A=0$ on spare coefficients. The claim is $\nu=\langle A,\sigma\rangle$.
7. *Fold the rows.* Write the index of a coefficient as $p+\mu j$, with $`p<\mu`$. Sum rounds on the bits of $R$, $\lambda$ and $p$, where absent rows are zero, give weights $u_F,\epsilon_p$ and fold $A$ to $\hat{A}\in K^H$. The prover sends $Y\in K^H$, honestly $`Y_j=\sum u_F\epsilon_pF_{p+\mu j}`$. The verifier draws $\zeta\in K\setminus K'$.
8. *Open.* Write any $e\in K$ as $`\sum_{j<8}e^{(j)}X_j(\zeta)`$ with $e^{(j)}\in B$, and let $`[e]=\sum e^{(j)}X_{\mu j}`$. The prover sends $g_2=\sum[u_F]F$, of degree below $k+7\mu$. The verifier draws one point in each $\Sigma_i$.

The polynomials $g_0,g_1,g_2$ must be over $B$, and all messages must have exactly these lengths. The verifier checks that the three polynomials fit the opened columns, and that

```math
\langle\hat{A},Y\rangle=\nu,\qquad\sum_jY_jX_j(\zeta)=\sum_{p,j}\epsilon_p(g_2)_{p+\mu j}X_j(\zeta).
```

**Queries.** The random oracle $G'$ gives both the Merkle tree and the challenges. An input has only one of these readings.

| Query | Input | Answer |
| --- | --- | --- |
| column | point, symbols | a label of $\omega$ bytes |
| inner | height and index, two labels | a label |
| cap | the $t$ labels of the $\Sigma_i$ | a 256-bit root |
| chain | parameter set, round $i$, pointer, message, nonce | grinding bits, a 256-bit state, challenge $i$ |

In round 1 the pointer is the root, and the message starts with the statement. After that the pointer is the previous state. The final proof consists of the root, the messages and nonces, and the opened columns with their paths to the roots of the $\Sigma_i$. V recomputes everything, and tests that the grinding bits vanish. M indexes each answer, as it draws it, by its value and its place in the tree or chain.

### Extraction

The final proof's extractor, Unseal, must recover the bodies from the queries alone, without rewinding. In Definition 4, $T$ bounds the time of a run, and $\kappa$ is the probability that a run has no clash and yet Unseal fails on an accepted proof.

**Theorem S11 (final proof).** For each parameter set, fix $`A^{*}\ge k+2\bar{r}+1`$ and put $`\Theta=\max(A^{*},k+7\mu+\bar{r})-1`$. Multiply each error below by $2^{-b}$, for the $b$ grinding bits of its round, and let $\varepsilon$ be the largest result over all rounds and parameter sets.

| Challenge | Error |
| --- | --- |
| Step 1 | $`\vert B\vert^{-2(\bar{r}+1)}\binom{\ell}{k+2\bar{r}+1}/\binom{A^{*}-\bar{r}-1}{k+\bar{r}}`$ |
| Step 2 | $3/q$ |
| Sum and eq rounds | $2/q$ |
| $\theta$ and $\gamma$ | $1/q$ |
| $\zeta$ | $(H+\bar{r}-1)/(q-2^{64})$ |
| The points | $(\Theta/t)^t/\prod\vert\Sigma_i\vert$ |

(a) In Definition 4, $\kappa\le T\varepsilon+T^22^{-8\omega-1}+T^22^{-257}$.

(b) Let $N=k+2\bar{r}$. Up to additions and inversions, Unseal needs for one proof at most $2^{18}$ lookups, $J$ calls, the reading of $n_F(\ell+2\bar{r}+2)+2(k+\bar{r})$ symbols, and $n_FN(N+4\bar{r})+4N^2+(2n_F+2)2^{19}+n_F2^{17}$ products in $B$.

(c) If the tops have a parameter set, bodies that pass Check and $`\varphi_{\top}`$ have a final proof, provided that some nonce grinds in each round. A cut below a top leaves the final proof valid.

*Proof.* We treat fixed rows first, then arbitrary committed columns, and then the queries to $G'$.

*Fixed rows.* Fix the records, $\tilde{\varsigma}$ and rows $F$ of degree below $k$, and give all wires their values on the table. Let the table break an equation of Lemma S9. Then it breaks one of step 2, since those force $\tilde{\varsigma}=\varsigma$, and the weighted sum is a nonzero polynomial of degree at most 3 in the challenge. It remains to see that a false claim stays false.

Rewriting by (A) and (B) changes no value. For the honest $`C^{*}`$, the true value of the claim is $`C^{*}(0)+C^{*}(1)=C_1^{*}+C_2^{*}`$ in a sum round, and $`(1+r_i)C^{*}(0)+r_iC^{*}(1)=C_0^{*}+r_i(C_1^{*}+C_2^{*})`$ in an eq round. So a false $\nu$ makes $`C\ne C^{*}`$, and the new claim is false at all but two challenges. At End the error is $\theta(\hat{a}+\tilde{a})+(\tilde{a}\hat{b}+\nu)$, a nonzero polynomial in $\theta$ because $\nu\ne\hat{a}\hat{b}$. Step 5 keeps the form of its claim: the weights of $\Phi$ do not depend on $c$, affine maps commute with folds, and constants get the weight $\sum_c\mathrm{eq}(\mathbf{r},c)=1$, since all $2^l$ sites hold calls.

In step 6, squaring fixes bits, so the honest $`\psi^{*}`$ gives $\langle A,\sigma\rangle$. A false $\nu$ makes $`\psi'=\psi+\psi^{*}\ne 0`$. If $`\sum_u(\psi'_u)^{2^j}\beta_u=0`$ for all $`j<16`$, then $`\sum_u\psi'_u\beta_u^{1/2^j}=0`$ for all $j$. The matrix of the 16 conjugates of a basis of $B$ is invertible, so this would force $\psi'=0$. Hence the error is a nonzero linear form in $\gamma$. After the rounds of step 7, the honest $Y$ then fails the check $\langle\hat{A},Y\rangle=\nu$. The same identities keep true claims true under honest messages, at all challenges.

*Arbitrary columns.* We use Section 5 of [testing Reed–Solomon rows](../short-proofs/reed-solomon-polynomial-multipliers.md), and the theorems in this paragraph are from that page. Since $`s_{i+i'}=s_i\circ s_{i'}`$, we have $`X_{p+\mu j}=X_p\cdot X_j(s)`$ for the monic $`s=s_{\log_2\mu}`$ of degree $\mu$. In that section, take $B_0=B$, the field $K$ of degree 8 for $F$, $s$ for $\sigma$, and the basis $X_p$. We have just shown that steps 2 to 7 are sound for fixed arrays, with weights $u_F\epsilon_p$ and with $\sum Y_jX_j$ as its $h$. Every proper subfield of $K$ lies in $K'$, so $B(\zeta)=K$, and step 8 is its product form, with $k_2=k+7\mu$. Step 1 is line S1 of Theorem 1G, with two repetitions over $B$, multipliers of degree at most $\bar{r}$ and no offset. Uniform coefficients form one group, which is coprime, so the common denominator needs only $`A^{*}\ge k+2\bar{r}+1`$, where the tensor seeds of Section 4 need $k+3\bar{r}$. So Theorems 1G, 2 and 3 give bad sets of the stated densities, whatever columns are committed. Theorem 3 also shows that an honest prover passes step 8, which proves (c), since a cut changes no record.

Let the last bad set hold the accepted tuples of points if their probability is at most the last error, before grinding. If a proof is accepted off all the bad sets, then the set $S$ that $g_0,g_1$ fit has at least $`A^{*}`$ points, the committed rows are fractions $P_F/D$ on $S$, and the rows $(P_F\operatorname{div}D)\bmod s^H$ give a table that meets the equations.

*The queries.* Each query has a place. Column and inner queries lie in the tree, all cap queries share one place above the $\Sigma_i$, and the rounds of the chain follow in order above that. A query holds at most one pointer for each place, and none for its own. Call it a *hit* if the label, root or state of a new query equals that of an earlier query at its place, or the pointer for its place in an earlier query. Each pair of queries offers at most one target, and $G'$ gets at most $T$ queries and is never programmed. This gives the last two terms of (a).

Call a well-formed chain query of round 1 *rooted* if it has the parameter set of its ids, and each name in it leads back, by earlier answers of $G$, to a whole record of that id. One of round $i>1$ is rooted if its pointer is the state of an earlier rooted query of round $i-1$ that has the same parameter set and vanishing grinding bits. Before a hit or clash, a rooted query fixes the records (Lemma 1), the messages and the earlier challenges. It also fixes the committed columns: descend from the root through the queries asked before its ancestor of round 1, and put zero columns where descent or parsing fails. Long answers may be taken as drawn whole. All this is fixed before the answer, so each query has vanishing grinding bits and a bad challenge with probability at most $\varepsilon$.

Suppose that there is no clash, hit or such query, and that V accepts. The names that V computes were answered before the first chain query, and a query whose answer is a pointer in another was asked first. So V's chain queries are rooted at its records, the opened columns are committed ones, and a descent at the end of the run gives the same committed columns. No challenge is bad, so the table above meets the equations, and Lemma S9 gives the bodies.

*Time.* Unseal descends the tree, and evaluates the $`Z_{a,F}`$ and $g_a$ on $B$ by halving along the $s_i$, at $8\ell$ products each. It takes $N$ points of $S$, with their vanishing polynomial $V_0$ and Lagrange basis. For each row it interpolates, and runs Euclid's algorithm on $V_0$ and the interpolant, up to the first remainder $P'$ of degree below $k+\bar{r}$. The cofactor $D'\ne 0$ has degree at most $N-(k+\bar{r})=\bar{r}$, and $P'$ is $D'$ times the row at these points. So $P'D+P_FD'$ has $N$ roots and degree below $N$, and $P'/D'=P_F/D$. Euclid's algorithm and one division take at most $4\bar{r}N$ products, and $s^H$ and the $X_I$ are binary. ∎

### Sizes

The quoted tops below are types of Appendix A. Take labels of $\omega=31$ bytes. Grind 10 bits in step 1, $`b_{\zeta}`$ at $\zeta$, 21 at the points and none elsewhere. For each line, [we compute](../../code/recursion/merging-cutting-proofs-instance/final_proof.py) $`\Theta=A^{*}-1`$ and $\varepsilon\le 2^{-120}$, so $\kappa$ is at most its value in Appendix A. Counting 16 products as one step, Unseal takes fewer than $2^{30}$ steps.

| Tops | $J$ | $m$ | $k$ | $\mu$ | $\bar{r}$ | $t$ | $`A^{*}`$ | $`b_{\zeta}`$ | Bytes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| "any one" | 896 | 1 | 448 | 16 | 197 | 16 | 900 | 0 | 23,739 |
| "two payments" or "two nodes" | 1,536 | 2 | 768 | 32 | 290 | 18 | 1,397 | 1 | 28,013 |
| Four slots | 1,792 | 1 | 896 | 32 | 298 | 19 | 1,689 | 1 | 29,507 |
| "any two" | 1,792 | 2 | 896 | 32 | 298 | 19 | 1,689 | 1 | 29,587 |
| Several | 3,120 | 4 | 960 | 32 | 337 | 19 | 1,689 | 1 | 35,325 |
| Several | 6,240 | 8 | 1,664 | 32 | 481 | 22 | 2,729 | 2 | 45,973 |
| Several | 10,240 | 8 | 1,984 | 64 | 561 | 23 | 3,127 | 2 | 56,637 |

The 28 kB fall into four similar parts: 8.0 kB of elements of $K$, 6.2 kB for $g_0,g_1,g_2$, 7.2 kB of columns and 6.6 kB of paths. The errors do not depend on $J$ or $m$. So a line gives a parameter set for any tops with at most its $J$ calls and $m\le 8$ vectors, and only the bytes change.

### Limits

The rounds of $\mathsf{p}$ stay uncommitted. This is the setting in which [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir, with a circuit that computes its own challenge hash. So $G'$ must be instantiated by a primitive other than Keccak, and even then replacing the random oracle by a hash is a heuristic. Section E of [the batch Keccak prover](../short-proofs/batch-keccak-prover.md) discusses this choice.

V must recompute the names in the statement. The claim of step 2 is affine in the native value of a top's dead slot, and a name taken as given would leave that value undetermined.

A final proof cannot serve as an identifier, since unused sites, spare coefficients and nonces can all vary. Nor does it hide. It sends functions of the bodies, dead slots included, and $`\tilde{\varsigma}_j`$ is a linear form in the selectors of Part 3.

[The prototype](../../code/recursion/oracle-free-merging) makes payment slots and final proofs of the sizes above, and its tests alter bodies, messages and proofs bit by bit. That its equations are those of Parts 8 and 9 rests on these tests. V refuses a leaf whose challenges fail (V1), as a native rule, so P7 is not laid. The chain of the final proof differs from ours in three ways. It draws $\zeta$ from $K$ and refuses one in $K'$, so under the set for "any one", which has no nonce there, an honest proof fails with probability $2^{-64}$. Before a round with grinding, the message goes into a round of its own with no challenge, so that a try costs one compression. Such a round has error 0, and Theorem S11 is unchanged. In step 3, it divides the claim by the weight that $\Lambda$ has picked up, a product of folding weights and of the two $\tilde{a}$ that the prover sent, and refuses if that product is 0. That keeps false claims false, and makes an honest proof fail with negligible probability. Unseal, which only the extractor runs, is not implemented.

## Lean and code

[The Lean development on nesting](../../lean/recursion/merging-cutting-proofs/nesting) builds "two nodes" and the small leaf on Keccak, with the gates, grid and counts of Part 1 and the predicate of Part 3. Its slot follows Part 2 in a plainer layout, which writes the equations symbol by symbol and keeps the bits of the $Y_j$ in rows of their own. It proves that Check and the predicate take $1{,}509+16$ calls (`keccak_calls`), that on this grid the node meets (N) and the leaf (L), which is Lemma S2 at $e=67$ (`keccak_types_meet`), and that honest provers pass. It also proves the step of Lemma S1 from parent to child (`anchors_sound`). The leaf's decoder is defined by the axiom of choice, as some solution of its linear system.

In [the logged ledger's development](../../lean/systems/logged-ledger-theorems), `seal_gates` covers the core of the table and of Lemma S10, for any invertible linear layer and any round constants. Each stage is an inner product of affine entries, and repeating the two stages from any state of bits, placed in both halves of the input, gives the input and output of a true call. The other results have the proofs given here.

[The code](../../code/recursion/merging-cutting-proofs-instance) computes this page's counts and errors, and tests constructions from Parts 1 to 6.
