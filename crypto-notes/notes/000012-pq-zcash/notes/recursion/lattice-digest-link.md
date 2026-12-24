# Checking an extractable lattice digest inside a binary-field proof

A recursive proof is usually trusted through an extraction assumption: whoever merged some proofs must have known them, and so on all the way down. [A ledger from one-proof soundness](../systems/one-proof-ledger.md) takes another road. Each merge carries a digest $D$ of the objects that it merged, its *children*, and the security reduction decrypts one child out of $D$. It can then follow a fault down the tree, asking of each merge proof only that it is sound. But the digest is a lattice computation modulo a prime, and our recursive proofs work over binary fields, where hashing is cheap and integer arithmetic is not. Can one proof check both, and at what cost?

This page gives the digest, and a protocol X that links it to a binary-field proof. The digest is about 1.16 times as long as the largest child, and it decrypts exactly even when a malicious prover made it. The protocol reduces the lattice equations to one inner product on bits that the proof has committed to, and checks that inner product in the exponent of the binary field.

As an interactive oracle proof at the shapes of Section 5, X has a knowledge error of $2^{-132}$ per round, with grinding counted, on the same coding results as our binary-field proof. We prove this, that its masked form hides the witness, and that one proof stays sound when its verifier's hash is ideal, unless the attacker solves SIS or finds a collision or a preimage in the other hashing, all for classical attackers. The last two assume that circuits and provers are built as described. Hiding is proved for true randomness, and sketched for seeded randomness. Recursion needs an assumption, that X's verifier can be written as a circuit of the sizes that we allow, and soundness on a real hash is assumed too. Guessing the path to a fault then costs bits: at depth 4, the bound keeps about 122 against the hash and about 111 against LWE. X is a design on paper. We estimate that merging with it takes 6 to 16 times the bytes of our 81 kB recursive proofs, which assume extraction, and about 45 times their work per payment.

## 0. The idea

**A digest that holds any one child.** Write each child as a vector of 16-bit numbers, and join the children into one vector $u$. The key is a matrix $A$ modulo $q$, with one more row $b_i$ for each position in a child. The digest is the *header* $Au$ and the values $b_iu$. To aim at child $j$, the reduction draws each row as an LWE sample, $b_i=s_iA+e_i+P_i$, where $P_i$ picks out entry $i$ of child $j$ and scales it by $\Delta\approx q/2^{16}$. Then

```math
b_iu-s_i(Au)=\Delta\cdot(\text{entry }i\text{ of child }j)+e_iu,
```

and the noise $e_iu$ is small because $u$ is short. This is a reply in private information retrieval, with the query hidden in the key. Under LWE the key looks uniform, so the prover cannot tell which child will be read. The real ledger uses uniform keys and adds random entries to $u$, and then nobody can decrypt: $D$ is an encrypted witness that is there for the reduction alone.

**Integers in the exponent.** A binary field cannot add integers, but its multiplicative group can. Let $g$ generate that group. If $u_1$ is a bit, then $g^{3u_1}=1+u_1(g^3+1)$, which is linear in $u_1$. So for two committed bits, the integer equation $3u_1+5u_2=8$ says that a product of two linear expressions is $g^8$. An inner product with millions of terms becomes a large product, which sumchecks can verify layer by layer with no commitment to carries or partial sums. We take this method from BitZ, by [Bloemen et al.](https://eprint.iacr.org/2026/2141) It also gives shortness for free, since a number made of 16 bits is below $2^{16}$.

**Hints.** The keys take tens to hundreds of megabytes, too much to read inside a circuit. So wherever the verifier needs an evaluation of the keys or the circuits, it takes the value on trust, as a *hint*. A parent proves that its children's hints are true, and leaves ten such hints of its own. Whoever holds the last proof decides those in one pass over the keys and circuits. This is accumulation, but its rounds belong to the proof and use the proof's challenges, so it needs no separate assumption about folding.

**The ledger's terms.** An *object* is a proof with its instance. Wallet proofs have *rank* 0. A merge proof has $K$ *slots* for children of lower rank, and the highest rank is the depth $d$. It proves that the children pass Check, the full verifier, and that $D$ is a digest of them. Of the merges, the ledger's Theorem U asks *culpable soundness* on a real hash: nobody can find an accepted proof together with evidence, such as a decrypted child that fails, that its statement is false. The merges also need uniform keys and collision resistance, and LWE to hide the aim.

X is meant as that merge proof. It adds SIS, to bind $D$, and it shows $D$ in the clear, where the ledger's first form encrypts it once more. Lemma 2′ of the ledger covers this form, given Assumption (rows) and Lemma C below.

## 1. The digest

The ledger asks three things of the digest, under the name Sel. Every opening of $D$ must agree with what the reduction decrypts (E1). Aimed keys must look uniform (E2). And an honest prover must be able to digest any input (E3). Two refinements of the scheme above bring its size close to that of one child.

The first is to send only the top 16 bits of each value $b_iu$. That moves the value by as much as the gap $\Delta$ between two messages, so with the noise, decryption narrows an entry $m_i$ only to two neighbors, $a_i$ and $a_i+1$. One more row settles fifteen such doubts at once. It holds $`\sum_{i<15}2^im_i`$ modulo $2^{15}$, at twice the spacing, so it decodes exactly. If it exceeds $\sum 2^ia_i$ by 5, say, then entries 0 and 2 take their upper neighbor.

The second concerns the header. To keep the keys small we cut the children into *columns* that share one key, and each column then has a header of its own. So we digest the headers of a *group* of columns once more, and send only the upper half of the result.

### The construction

Let $q=2^{63}+99$, a prime that is 3 modulo 8, and let $R=\mathbb{Z}[X]/(X^f+1)$. A *cell* is an integer in $[0,2^{16})$, and the input consists of ring elements whose coefficients are cells. Put $\Delta=\lceil q/2^{16}\rceil$ and $\Delta_2=\mathrm{round}(q/2^{15})$. A residue is written as four cells, with one of two *gadgets* as weights:

```math
g_h=(1,\ 2^{15},\ 2^{31},\ \Delta)\ \text{ for headers},\qquad g_r=(1,\ 2^{16},\ 3\cdot 2^{30},\ \Delta)\ \text{ for rows}.
```

The first reaches every value in $[0,q)$. The second reaches every $\Delta\cdot\mathrm{top}+\mathrm{low}$, for a cell $\mathrm{top}$ and $`0\le\mathrm{low}<1.5\Delta`$. A superscript $+$ keeps the two upper cells.

A child is cut into $T$ columns of $l$ ring elements, where 15 divides $l$, and $\varphi$ columns form a group. The vector $u_t$ holds column $t$ of all $K$ slots, and $\mathit{bl}$ further elements called *blinders*. The keys $A$, with $\kappa$ rows, and $B$, with $l'=16l/15$ rows, act on each $u_t$. The keys $A'$, with $\kappa$ rows, and $B'$, with $\varphi l'$ rows, act on the upper cells $\mathrm{hd}^+$ of a group's headers. Write $`B'_t`$ for the $l'$ rows that belong to column $t$.

The relation $\mathrm{Op}(D;u)$ says that there are cells $`\mathrm{hd}_t`$, $`\mathrm{out}_t`$ and, for each group, $H$ with

```math
Au_t=g_h\cdot\mathrm{hd}_t,\qquad A'\,\mathrm{hd}^+=g_h\cdot H,\qquad Bu_t+B'_t\,\mathrm{hd}^+=g_r\cdot\mathrm{out}_t\pmod q,
```

and that $D$ consists of each $H^+$ and the top cells of each $`\mathrm{out}_t`$. A group that covers $P$ bytes of a slot adds $\frac{16}{15}P+4\kappa f$ bytes to $D$.

The ledger's *map* says which child vouches for each listed *item* (there, a claim). The reduction must read it whichever child it aims at, so the second stage of group 0 gets $m'\le 15$ more input elements, with 15-bit coefficients, and $m'$ more rows. The new elements enter $H$ and all rows of that stage.

The honest algorithm Com draws uniform blinders. For each value $v$ of a row it draws a *dither* $\omega$, uniform in $[0,2^{46})$, and takes $\mathrm{top}=\lfloor((v-\omega)\bmod q)/\Delta\rfloor$. The remainder is below $1.5\Delta$, so Com meets Op on every input. This is E3.

### Aiming at a child

To aim at slot $j$, draw ternary secrets and Gaussian errors, and let the rows of $B$ and $`B'_t`$ be

```math
b_i=s_iA+e_i+P_i,\qquad b'_{ti}=s'_{ti}A'+e'_{ti}-s_i\cdot(2^{31},\Delta),
```

where the last term acts on $`\mathrm{hd}_t^+`$. It removes from $b_iu_t$ the large part of the first header, which the reduction never sees. Rows come in blocks of 16. In the first 15, $P_i$ is $\Delta$ on one element of slot $j$. In the last it gives $`\Delta_2\sum_{i<15}2^i\cdot(\text{element }i)`$. Each map row has its own secret and puts $\Delta_2$ on one element of the map, for every $j$. Keys that miss the bound of the next lemma are drawn again.

The rows of $B'$ encrypt the secrets of $B$, but there is no cycle, so we can replace $B'$ by uniform rows first and $B$ afterwards. This gives E2, at a cost of $(1+\varphi)l'+m'$ LWE advantages and the probability of drawing again.

**Lemma X′ (exact decryption, E1).** Suppose that for every row and column the secrets and errors satisfy

```math
\bar\eta=2^{15}\big(\Vert e_i\Vert_1+\Vert e'\Vert_1\big)+(2^{30}+2^{14})\big(\Vert s_i\Vert_1+\Vert s'\Vert_1\big)<2^{45}-2^{31}.
```

Then $\mathrm{Op}(D;u)$ implies that decrypting $D$ gives slot $j$ of $u$ and the map.

*Proof.* Write $\mathrm{low}(\cdot)$ for the value of the two lower cells of a header, or of the three lower cells of a row. From $D$ the reduction computes the left side of

```math
\Delta\cdot\mathrm{top}-s'(g_h\cdot H^+)=P_iu_t+e_iu_t+e'\,\mathrm{hd}^++s_i\,\mathrm{low}(\mathrm{hd}_t)+s'\,\mathrm{low}(H)-\mathrm{low}(\mathrm{out}_t).
```

Each unknown after $P_iu_t$ lies in a known range, whatever the prover chose. With the centers of these ranges removed, the error lies in an interval of length $`1.5\Delta+2^{30}+2\bar\eta<2(\Delta-2^{16})`$. The points $\Delta m$ are at least $\Delta-2^{16}$ apart modulo $q$. So the reduction finds an $a_i$ such that $m_i$ is $a_i$ or $a_i+1$ modulo $2^{16}$.

The sixteenth row holds $\Delta_2y$, where $`y=\sum 2^im_i<2^{31}`$. This is within $2^{30}$ of $(q/2^{15})(y\bmod 2^{15})$, and those points are at least $2\Delta-2$ apart. The whole error is below $0.75\Delta+2^{29}+\bar\eta+2^{30}$, less than half that spacing, so the row gives $y\bmod 2^{15}$. The bits of $y-\sum 2^ia_i\bmod 2^{15}$ are the fifteen choices. Map rows decode like a sixteenth row. ∎

The bound is nearly tight for this decoder, which fails on extreme errors once $\bar\eta$ is 0.1% larger ([script](../../code/recursion/lattice-digest-link), [output](../../code/recursion/lattice-digest-link/digest.out)).

### Under uniform keys the digest hides

**Lemma Hide (statistical hiding).** Let $f$ be a power of two with $256\le f\le 4{,}096$ and $(\kappa+l')f\le 2^{50}$. Let group 0 be full, and suppose that

```math
16\,\mathit{bl}\,f\ge(63\kappa+17l')f+512,\qquad 32\varphi\kappa\ge 63\kappa+17m'+3.
```

Then for all but a share $2^{-255}$ of uniform keys, and for every input, Com's output has squared Hellinger distance at most $(T+1)2^{-256}$ from a fixed distribution.

The first condition counts entropy. The blinders must cover 63 bits for each coefficient of the header, but only 17 for each of a row, where the dither supplies the other 46.

*Proof.* As $q$ is 3 modulo 8, $X^f+1$ has two irreducible factors modulo $q$. A nonzero element of either ideal has algebraic norm at least $q^{f/2}$, and hence Euclidean norm at least $\sqrt q$, as in [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523). A nonzero difference of two elements made of cells has Euclidean norm below $2^{22}$, so it is a unit.

So the map $`(r,\omega)\mapsto(Ar,\ Br-\omega)`$ on blinders and dither is pairwise uniform for $r\ne r'$, and it is injective in $\omega$. By the leftover hash lemma, in the form of Lemma C1 of [the lemmas on dithering](sampling-folding-encoding-lemmas.md), its output is within $\chi^2\le 2^{-256}$ of uniform, except for the bad keys counted there. The input only shifts that output.

Replace the pairs $`(Au_t,\ Bu_t-\omega_t)`$ by uniform ones, column by column. Columns are independent, so the relative entropies add, and a squared Hellinger distance is at most half the relative entropy. Now $D$ depends on the input only through the map, in $H$ and the map rows of group 0. Apply the same lemma there with $\mathrm{hd}^+$ as the blinder, whose collision probability is at most $2^{-32}(1+2^{-15})$ per coefficient. One use of the triangle inequality joins the two steps. ∎

### Parameters

We take the LWE instance from Table 5.3 of the security guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463), which target 128 classical bits with dimension 2,048, modulus $q_0=2^{64}$, ternary secrets and $\log_2\sigma=12.4$. We use it as Module-LWE, of rank $\kappa=8$ and degree $f=256$. [Our estimator](../../code/shared/lattice_size.py) gives it the block size [343](../../code/recursion/lattice-digest-link/digest.out), below the 423 of ML-DSA-44. That is about 100 bits by core-SVP, a more conservative count than theirs, or 91 at the quantum rate.

To move it to our modulus, draw keys modulo $q_0$, add the scaled payloads there, and replace each entry $a$ by $\mathrm{round}(qa/q_0)$. Then E2 is LWE modulo $q_0$, and an entry's noise is $(q/q_0)e$ plus at most $1+\Vert s\Vert_1/2$. The real keys are now rounded from uniform ones. For $N$ entries their density is at most $(q/2^{63})^N$ times the uniform density, which is below $1+2^{-29}$ for $N\le 10^8$. That factor multiplies the share of bad keys in Lemma Hide and the advantage against SIS below.

We set $l=60$, $\varphi=3$ and $\mathit{bl}=100$, which meet Lemma Hide and give the rate 1.16. For 6 to 16 slots, each secret has about $2^{17}$ to $2^{18}$ samples. Almost always the Gaussian errors average under 0.85 standard deviations in size, and at most 85% of each secret is nonzero. With these values and the worst rounding, we [compute](../../code/recursion/lattice-digest-link/digest.out) $\bar\eta\approx 2^{44.0}$ at $K=6$ and $2^{44.9}$ at $K=16$, inside the bound of Lemma X′. For up to 16 slots, keys are drawn again with probability below $2^{-200}$.

### A short digest of the digest

A parent that hashed each child's $D$ into that child's transcript would spend most of its circuit doing so. At rank 4 in Section 5, its children [would take](../../code/recursion/local-merge-verifier/cost.out) 66,000 blocks in place of 17,500. The proof therefore takes as its statement a short lattice digest $h=\mathrm{Dg}(D)$, which the parent checks with its other lattice equations.

A key $A_d$ with seven rows acts on the cells of $D$, padded to the size of the slot. From each output we keep the 64 coefficients whose index is a multiple of $f/64$. We write each as four cells with weights $2^{16i}$, which a residue allows in at most two ways, and $h$ holds the upper three. That makes 2,688 bytes, sent with the proof. The verifier tests that $A_dD-h$ lies in $[0,2^{16})$ modulo $q$, on the whole padded string. All ranks share $A_d$, and the padding is not sent. Data that the ledger itself reads stay under an ordinary hash.

Two strings with the same $h$ solve Module-SIS in normal form, with degree 64, rank 7 and maximum norm $2^{16}$. By the core-SVP estimate for that norm, the block size is 711, against 638 for ML-DSA-65; rank 6 would give 579 ([output](../../code/recursion/lattice-digest-link/digest.out)).

## 2. The language

### The base proof

X extends [our self-verifying binary-field proof](self-verifying-proof-format.md), which we call the *base proof*. The rounds that X adds are the *link*.

The base proof commits to a table $W$ of 64-bit words, in $2^b$ blocks of 256 words. Its clause (bits) makes each block one hash call, and *glue* constraints over $`F=\mathbb{F}_{2^{192}}`$ connect the words. The circuits are stored in a public table $M_F$, with $m_F$ index bits. Rounds N0 to N4 are a zerocheck of the constraints, and rounds L1 to L4 reduce the resulting linear claims to one opening of the commitment, which takes a few *levels* of folding. In a hiding proof the first 64 blocks, the *zone*, hold masks. A tilde is a multilinear extension, $\mathrm{eq}$ is the extension of equality, and $\rho^{[n]}=(\rho,\rho^2,\rho^4,\ldots)$ has $n$ entries.

### Reading cells out of the table

A child's proof already lies in $W$, scattered over the hash calls that verify it. The digest reads it in place, through a *view*: a map $\sum_s\Pi_s\otimes\beta_s$ on the bits of $W$, linear over $`\mathbb{F}_2`$. Each $\Pi_s$ is a sparse 0/1 matrix on words, stored in $M_F$, and each $\beta_s$ is a fixed map on the bits of a word: the identity, clearing some bits, or a shift by half a word. Words that belong to no hash call lie in a *data region*, which (bits) reads as zero.

Views give a matrix $U$ of $2^n$ cells $U[i,j]$, where $n\ge b+2$, $`i<2^a`$ and $a\le 16$. Its first $l_2$ columns are in use. A word supplies four cells that differ in $j$ or, in a *sliced* view, one bit plane of 64 rows $i$, which allows cells of any width. One word of $U$ is the constant 1, tied to the public input. A word that is read with some bits cleared appears twice, so that the digest covers all of it.

The lattice side of the proof works in $`E=\mathbb{F}_q[\mathrm{i}]`$, where $\mathrm{i}^2=-1$. A *wire* is eight cells read as an element of $E$. A second public table $M_E$, with $m_E=36$ index bits, holds the keys and gadgets by row, element, coefficient and rank, with $A_d$ in each rank's part. It also holds three constraint matrices $A_E,B_E,C_E$.

An element of $E$ enters the exponent as two halves with room to grow. With $g$ a generator of $`F^*`$, put

```math
\mathrm{pack}(e_0+\mathrm{i}e_1)=e_0+2^{96}e_1,\qquad\exp(e)=g^{\mathrm{pack}(e)}.
```

Inside a table, $\exp$ reads $e$ through a view that clears bit 63 of each word. For a 192-bit integer $\mu$ we put $\exp(\mu)=g^\mu$.

### Valid tables

An instance consists of a circuit id, a rank, $D$ and the ledger's public data $u^\circ$, which hold the items and the anchor (a past ledger state). The proof's public input is $h$ and $x=(1,\mathrm{key},\mathrm{id},\mathrm{rank},\text{hash of }u^\circ)$, where $\mathrm{key}$ is a hash of all public tables and parameters. A slot holds everything that the constraints read of a child: its type, $u^\circ$, $h$, proof and padded $D$, and the *lift* that moves it to the parent's anchor.

The table $W$ is *valid* at $(x,h)$ if the base proof's constraints hold, $x$ and $h$ are in their places, and six clauses hold. Two are arithmetic modulo $q$:

- **(L)** The linear equations of Op, and of Dg for this proof and its children, hold on $U$.
- **(Q)** $A_EU\circ B_EU=C_EU$, where $\circ$ is the entrywise product.

Glue and (Q) together run each child's verifier $V^\circ$, which takes its hints on trust. The other four clauses say that the hints are true:

- **(TE)** $`\langle M_E,\ \mathsf{A}_{j1}\otimes\cdots\otimes\mathsf{A}_{j6}\rangle=v_j`$ for two claims $j$ per child, where each $`\mathsf{A}_{j\nu}`$ is a table of 64 wires.
- **(TF)** $`\tilde M_F(p_{jk})=v_{jk}`$ for each child $j$ and $`k<8`$.
- **(X)** $`\sum_\xi\mathsf{A}(\xi_{\mathrm{lo}})\,\mathsf{B}(\xi_{\mathrm{hi}})\exp(e_\xi)=v`$.
- **(Y)** $`\sum_{w,i}\mathsf{A}'(w_{\mathrm{lo}})\,\mathsf{B}'(w_{\mathrm{hi}})\,\mathsf{C}'(i)\cdot(\text{bit }i\text{ of word }w)=v`$.

In the last three, the short tables, points and values are words of $W$. Clauses (TE) and (TF) cover a child's ten hints about the public tables. The others are hints about the child's own transcript, which spare the circuit from computing exponentials or splitting words into bits. Clause (Y) serves hiding children.

A child reads the public tables cut down to its own rank and below. For this, the short table on the rank bits is tied to the child's rank: it clears the higher ranks, or is a unit vector for the claim about the child's own keys. In (TF) that short table enters as one factor.

The language $\mathcal{L}$ consists of the instances for which some valid table holds $u^\circ$ and $D$, with zero padding. It is in NP, and by Lemma X′ every witness holds the child that the reduction decrypts. Nonzero padding is itself evidence against an instance. Check is $V^\circ$ with the hints evaluated and $h$ tested. Wallet proofs end in hints of the kind (TF) too. One that verifies an inner proof runs only the link's fold over $F$ and that fold's forest (Section 3).

The circuits keep the base proof's branch for the [simulation trapdoor](../../08-zero-knowledge.md), which $\mathcal{L}$ omits. That branch frees the hash of $u^\circ$ for a prover who knows a preimage of a public constant. Nobody generates such a secret, and whoever found one could forge proofs.

### The verifier as a circuit

**Assumption (rows)** says that there are constraints for $V^\circ$, within the sizes that we allow, which hold exactly when every step of $V^\circ$ does. Appendix A states it in full. The next lemma adds one point, that the two fields agree about what a word means. A residue can have two words, which are equal in $E$ but differ in the exponent.

So the verifier reads messages and challenges in $E$ modulo $q$, and refuses any challenge that puts a coordinate of an exponent $e_i$ of Section 3 in $[2^{63},q)$. As $q$ is just above $2^{63}$ this is rare, about $2^{-41}$ at $a=14$, and the prover then tries another nonce.

**Lemma C (the circuit is Check).** Under Assumption (rows), the constraints on a slot can be satisfied if and only if Check accepts its contents. So any accepted children that fit the slots can be merged. An empty slot takes a public object.

*Proof sketch.* Clause (Q) and $\exp$ read each exponent through the same view, and the integer sums of Section 3 from the same words. That view has 63 bits per word, so each exponent has one representation, and the verifier's refusal ensures that it exists. All other wires matter only as residues. By E3, the digest never obstructs a merge. ∎

## 3. The rounds

The link has three movements. Rounds X0 to X3 are sumchecks over $E$ that reduce (L), (Q) and (TE) to one evaluation of $\tilde U$. Round X4 checks that evaluation in the exponent, over $F$. Round X5 hands what is left to the base proof, as linear claims on $W$.

A *sum round* is an ordinary sumcheck round, and an *eq round* is one whose sum is weighted by $\mathrm{eq}$. A number in square brackets is the degree of a round. A challenge in $E$ is two hash words reduced modulo $q$. Since $E$ has only 126 bits, each such challenge comes with grinding: 8 bits up to degree 3, 9 bits up to degree 6 and 10 bits up to degree 12. As in the base proof, the message before it ends in a nonce word.

### From the clauses to one evaluation

**X0 (pin the table).** The commitment fixes $W$ only up to a list of at most $L_0$ tables, and $E$ is too small to pay a factor $L_0$ in each round. So after $(x,h)$ and the commitment, the verifier draws $\zeta\in F$ and the prover sends $y=\tilde W(\zeta^{[b+8]})$, with weight zero on the zone. This answer, the *pin*, singles out one table.

The verifier then batches the children's hints with $\lambda\in E^k$ and $\lambda'\in F$ [$`k`$; $16K$]. Here $k$ bits index the $2K$ claims of (TE), and one more claim in a hiding proof. Two running claims start at

```math
c=\sum_j\mathrm{eq}(\lambda,j)\,v_j\in E,\qquad c'=\sum_{jk}\mathrm{eq}(\lambda'^{[\cdot]},jk)\,v_{jk}\in F.
```

The verifier does not know these values, which belong to the witness. It keeps $c$ as an affine form in $U$, and $c'$ as one in $W$.

**X1 (fold the hints).** Run $m_E$ sum rounds on $`M_E\cdot\sum_j\mathrm{eq}(\lambda,j)\prod_\nu\mathsf{A}_{j\nu}`$, with challenges $\tau_1,\tau_2,\ldots$ [2]. The first half of $\tau$ also serves as the random point at which (Q) is tested. With $`\tau_{m_E/2}`$ the verifier draws $\eta$, and the remaining rounds add the term $`\eta\,\mathrm{eq}(\tau_{1..m_E/2},\cdot)(\mathsf{ab}-\mathsf{c})`$, where $\mathsf{a},\mathsf{b},\mathsf{c}$ are the three vectors of (Q) [3]. Three disjoint parts of $\tau$ supply the points $\alpha_E,\beta_E,\gamma_E$ for X3.

The *fold over $F$* treats $c'$ alike, in $m_F$ sum rounds that share the messages of X1 and X3 and end at a point $p'$ [2]. Clause (Y), batched by the challenges of X0, runs in the same rounds [5 on the bits that index its claims]. The prover sends the hint $`v'_F=\tilde M_F(p')`$ and the four values of (Y).

**X2 (open the products).** The prover sends the hint $v'=\tilde M_E(\tau)$ and the values of $\mathsf{a}$ and $\mathsf{b}$. Run $k$ eq rounds on $`v'\sum_j\mathrm{eq}(\lambda,j)\prod_\nu\tilde{\mathsf{A}}_{j\nu}`$ [6]. The prover sends the six factors, and the verifier draws $\eta_1$ [10].

**X3 (one linear claim).** Every claim over $E$ is now linear in $U$. Let the weights $\mathsf{Wt}$ be the linear part of $c$ plus distinct powers of $\eta_1$ times ten other forms: the definitions of the eight values just sent, the equations of Op, and those of Dg.

The equations of Op are batched over rows by $\beta_E$ and over coefficients by $\alpha_E$. They also repeat under the same keys, with one *copy* for each column or group of the digest. Errors in two copies could cancel in a plain sum, so $\gamma_E$ batches the copies. Copy $t$ adds to coefficient $k'$ of its element $o$ the weight

```math
w(t,o,k')=\mathrm{eq}(\gamma_E,t)\sum_{\mathrm{row},\,k''}\mathrm{eq}(\beta_E,\mathrm{row})\,M_E(\mathrm{row},o,k'')\,S(k'',k'),\qquad S(k'',k')=\pm\mathrm{eq}(\alpha_E,\ k''+k'\bmod f),
```

with the minus sign when the index wraps. Where copies need different keys, as with $`B'_t`$ and the map rows, $M_E$ stores those keys under different indices $o$, and each copy uses only its own. Dg is batched alike, with one copy for each string that it digests, and with $\alpha_E$ cut to the coefficients that are kept. Run $n$ sum rounds on $\mathsf{Wt}\cdot U$, ending at $`r=(r_{\mathrm{lo}},r_{\mathrm{hi}})`$ [2].

It remains to evaluate $\tilde U(r)$. Put $`e_i=\mathrm{eq}(r_{\mathrm{lo}},i)`$, and sum each column over the integers:

```math
S_j=\sum_i\mathrm{pack}(e_i)\,U[i,j].
```

Each half of $S_j$ adds at most $2^{16}$ products of 63 and 16 bits, so it stays below $2^{95}$. Let $\mathrm{dec}$ split an integer at bit 96 and read the halves modulo $q$, as an element of $E$. Then $`\tilde U(r)=\sum_j\mathrm{eq}(r_{\mathrm{hi}},j)\,\mathrm{dec}(S_j)`$.

The prover sends the 192-bit integers $\mu_j=S_j+1$ for $`j<l_2`$, and the other $\mu_j$ are 1. Adding 1 avoids the pair 0 and $2^{192}-1$, which $g$ cannot tell apart. The prover also sends $\mathsf{ka}$, the part of $\widetilde{\mathsf{Wt}}(r)$ that reads $M_E$. The verifier checks that

```math
c=\widetilde{\mathsf{Wt}}(r)\Big(\sum_j\mathrm{eq}(r_{\mathrm{hi}},j)\,\mathrm{dec}(\mu_j)-1\Big).
```

**X3′ (the keys).** The value $\mathsf{ka}$ is an inner product $\langle M_E,\Omega\rangle$ on this rank's part of $M_E$, and $m_E-3$ sum rounds reduce it to a hint [2]. The sum over the copies reads no key, and goes into $\Omega$. The verifier evaluates $\tilde\Omega$ itself, since $\tilde S$ is a carry automaton with two states, at seven products per bit. These rounds share the messages of X5 and L1, which needs $a+b+8\ge m_E-3$. No challenge in $E$ comes later.

### From the evaluation to the base proof

**X4 (the exponent).** Put $t_i=\exp(e_i)$, and write $`U[i,j]_\iota`$ for bit $`\iota<16`$ of a cell. Then $g^{S_j}=G(j)$, where

```math
G_\iota(j)=\prod_i\big(1+U[i,j]_\iota\,(t_i+1)\big),\qquad G(j)=\prod_{\iota<16}G_\iota(j)^{2^\iota}.
```

The verifier draws $\rho$ [$`2^{n-a}`$] and takes the hint $v_G=\sum_j\mathrm{eq}(\rho^{[n-a]},j)\exp(\mu_j)$. The claim is that $`v_G=g\,\tilde G(\rho^{[n-a]})`$.

The products form a *forest*, one tree for each $j$, which the verifier descends by *layers*. A layer runs eq rounds on a product of four tables [4]. The prover then sends the four values for each forest in play, and the verifier checks them and merges them all with a fresh challenge [13]. The descent has five steps.

1. Two layers over $j$ split $G$ into its 16 factors, at a point $\xi$. The prover sends their values $`H_\iota`$, and the verifier draws $\gamma$ [15].
2. The powers $2^\iota$ need no layers, because squaring is an automorphism of $F$: $`\tilde G_\iota(\xi^{2^{-\iota}})=H_\iota^{2^{-\iota}}`$. One layer of sum rounds brings these 16 points together, with weight $\gamma^\iota\mathrm{eq}(\xi^{2^{-\iota}},j)$ on plane $\iota$, and fan-in 2 or 4 [3 or 5].
3. Ordinary layers continue toward the leaves.
4. Four layers above the leaves, two more forests *join*, batched by fresh challenges. Both have trees of 256 leaves. One is clause (X), as an exponential is a product over the bits of its exponent; it may have at most $n-4$ variables. The other finishes the fold over $F$, whose claim is $`v'_F\sum\mathrm{eq}(\lambda'^{[\cdot]},jk)\prod_e(1+p'_e+p_{jk,e})`$. This layer uses sum rounds [5, or 7 on the bits that index claims]. Each forest sends its own values, and (X) also sends those of $\mathsf{A}$ and $\mathsf{B}$.
5. The last layer shares the rounds of N2 from round 6 on, and its point supplies the zerocheck's $`r_{6..}`$. This follows the product lane in Appendix G of [the standard-parts design](../systems/standard-parts-design.md), and Appendix B gives the details.

**X5 (hand over).** In round N4 the prover also sends the values of the leaves. That round's challenge $\alpha$ merges their definitions with the pin, the public inputs $x$ and $h$, and all linear claims kept so far, each with a power of its own [40]. Claims on words read copies at aligned places of the data region, so their weights are tensors that the verifier evaluates itself. The words of $h$ are aligned too, so N2's challenges $`y_{0..8}`$ batch them and the verifier adds $\tilde h$.

A leaf is linear in $U$ but carries the factor $t_i+1$. So $a$ sum rounds follow on two tables, the public $\mathrm{eq}(\cdot,i)(t_i+1)$ and the bits of $U$, ending at a point $r'$ [2] and a hint $v_t$ on the table $t$. L1 then runs $b$ more rounds, over the blocks, as in G.3 of the same appendix.

Round L3 needs five values $v_3,\ldots,v_7$ beside the base proof's $v_1,v_2$. They evaluate the views: on words, sliced, for the late cells of Section 4, for $\exp$ and for (Y). Each weights $\Pi_s$ by $\langle\beta_s^{T}w,s'\rangle$, where $w$ holds the weights on a word's bits ($`\mathrm{eq}(r'_{0..5},\cdot)`$ if sliced) and $s'$ is the message of L3. After the base proof's last round, the prover sends $v_1,\ldots,v_7$, and one challenge merges them [6]. Their weights on $M_F$ have the form $\mathrm{eq}$ on all but 17 index bits, and sum rounds on those bits leave seven hints of the kind (TF) [2].

[A script](../../code/recursion/lattice-digest-link/link.py) runs X0 to X5 at the true fields on a table of 1,024 cells, without masks or the forests that join in X4, and with the last claim checked directly. It [accepts an honest prover and refuses each planted fault](../../code/recursion/lattice-digest-link/link.out), however far the prover carries it. Without $\gamma_E$, or without the shift of $\mu_j$ by 1, it accepts a false claim.

### Soundness

The base proof's page defines four layouts, which it calls *shapes*. Ours differ in size and add a data region and the extra claims of X5. Appendix B specifies the base proof's rounds at a shape of this kind, and calls such a shape *admissible at $\lambda$* when its integers satisfy a list of inequalities. Lemmas F and O of that appendix extend the analysis to these shapes.

**Theorem X (round-by-round knowledge soundness).** Take a shape that is admissible at $\lambda\le 132$, with $k\le 12$ in X0, and let the proof's hints be true. Then each round has a bad set of challenges, and an accepted transcript with no bad challenge yields a valid table. With grinding counted, the bad sets have density at most $2^{-\lambda}$. For a round of degree $\delta$, the bounds are:

| Round | Density of bad challenges |
|-|-|
| The pin $\zeta$ | $\binom{L_0}{2}2^{b+8-192}$ |
| Over $E$ | $`\delta\,2^{-126}`$ before grinding, and at most $2^{-132.4}$ with it |
| Over $F$, up to L3 | $`L_0\,\delta\,2^{-192}`$, with $\delta\le 2^{31}$ |
| From L4 on | As in Lemma O, and $6\cdot2^{-192}$ in the last 18 rounds of X5 |

*Proof.* Fix a table. The *defect* of a claim is the difference between its claimed and true values. We follow Section 3 of [the base proof's analysis](self-verifying-proof-format.md), where a round is built from *moves* that keep some defect nonzero, except at the roots of a polynomial of the round's degree. Move (M) merges defects with random weights, (I) is a sumcheck round, (O) opens a claim into sent values, and (R) rewrites it injectively.

*The end.* The last 18 rounds of X5 are (M) and (I) on the public table $M_F$. So with true hints, $v_1,\ldots,v_7$ are true. By Lemma O, an accepted transcript then gives a table in the list $\Lambda_0$ whose claim after L4 is true. It remains to show that this fails for every listed table that is not valid.

*The pin.* Two listed tables that differ off the zone give different polynomials in $\zeta$. So outside the first bad set, all tables that match $y$ agree off the zone. Every other table has a defect at $y$ that only challenges in $F$ touch, and those pay the factor $L_0$. Fix a matching table $W$. It determines $U$, the wires and the short tables.

*Over $E$.* A residue has at most two words, so a challenge hits one of $\delta$ roots with probability at most $`\delta\,2^{-126}`$. The challenges $\lambda,\lambda'$ are (M), and the rounds of X1 to X3 are (I). The defects of (Q) and (L) are fixed by the commitment, so batching them with X1's challenges costs one root per round. The challenges $\eta,\eta_1$ are (M) on distinct monomials, after (O). The defects of Op form a table indexed by copy, row and coefficient, and $\langle w,U\rangle$ is its multilinear extension at $(\gamma_E,\beta_E,\alpha_E)$, because $X^{k''}X^{k'}=\pm X^{k''+k'\bmod f}$. The same holds for Dg.

If X3's check passes with a defect, there are three cases. The hint $v'$ is false, which we have excluded. Or $\mathsf{ka}$ is false, and X3′ keeps that defect by (I), even where the weight is zero. Or some $\mu_j\ne S_j+1$. Since $g$ has order $2^{192}-1$, while $`\mu_j<2^{192}`$ and $1\le S_j+1\le 2^{191}$, this gives $`g^{\mu_j}\ne g\,G(j)`$.

*Over $F$.* The values $\mathrm{eq}(\rho^{[n-a]},j)$ are independent polynomials in $\rho$, so the defect survives $\rho$. Each layer is (I), (O) and (M). The map $\xi\mapsto\xi^{2^{-\iota}}$ is an automorphism that fixes 0 and 1, so its use is (R). Clause (Y) is merged by X0's challenges, on other monomials than (TF), and then passes through (I) and (O); its definitions wait for $\alpha$. The defects of (X) and $c'$ wait for the join's (M), and a false $`v'_F`$ is a false hint. A term that does not depend on a round's variable passes an eq round unchanged, and a sum round multiplied by the challenge. So an invalid table fails a constraint of the base proof, or enters the last layer with a false claim, or has a false claim among those kept for $\alpha$. Lemma F does the rest. ∎

Lemma O rests, like the base proof's own 132 bits, on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) and [the analysis of folded openings](../short-proofs/folded-tower-openings.md). At the base proof's four shapes, published bounds for unique decoding give the last level a weaker guarantee, of 31 to 43 bits. The shapes of Section 5 use the same test, and our figures rest on it: they [are admissible at 132](../../code/recursion/local-merge-verifier/cost.out).

### Larger moduli

Packing works because two 95-bit sums fit into one exponent. Take a larger modulus, again just above a power of two, so that a parent can read each weight in one *canonical* way, with its high bits cleared as in Lemma C. We can then cut the weights into limbs and give each limb a random base, and one pass over $U$ still checks them all. [The verifier for fixed-size merging](local-merge-verifier.md) uses this.

**Lemma RB (random bases).** After the pin, cut each $e_i$ into canonical limbs $`e_{ik}<2^w`$, and put $`S_{jk}=\sum_ie_{ik}U[i,j]`$. The prover sends integers $`0\le\mu_{jk}<2^{w+16+a}`$. The verifier then draws independent uniform $`y_k\in F^*`$, and X4 runs on $`t_i=\prod_ky_k^{e_{ik}}`$. If $`\mu_{jk}\ne S_{jk}`$ for some $k$, then $`\prod_ky_k^{\mu_{jk}}=G(j)`$ with probability at most $2^{w+16+a}/(2^{192}-1)$.

*Proof.* Fix the other bases. The equation becomes $y_k^{\delta}=\text{constant}$ for $`\delta=\mu_{jk}-S_{jk}`$, and has at most $\vert\delta\vert$ solutions. ∎

With $w=32$ and $a=14$ this gives 130 bits. The bound is on one round, so $g$ bits of grinding before the $y_k$ multiply it by $2^{-g}$. A parent commits to the powers $y_k^{2^\iota}$.

### The step to a hash

We compile with the base proof's hash format. The first hash steps absorb $x$ and $h$, every message of the link is absorbed like one of the base proof, and a round of the link reads its challenges and grinding bits from all eight words of output block 0 and then from later blocks. As in Section 6 there, an ideal function $\mathcal{O}$ answers the verifier's calls, all parties make $Q$ classical queries, and circuits and all other hashing are fixed code.

**Theorem $\mathrm{X}^h$ (one step, with an ideal hash).** Assume part (f) of Assumption (rows). Take a shape as in Theorem X, with $r\le123$, with $t_l\le 512$ and $d_l\le30$ at every level and $\kappa_l\le5$ above level 0, and with hash keys distinct from all others in use. Except with probability $Q(2^{-\lambda}+2^{-243})+\frac32Q^22^{-256}$, every proof that Check accepts on recorded queries, for an instance outside $\mathcal{L}$, such as one with nonzero padding, yields a preimage of the trapdoor's constant, a collision in the hash of $u^\circ$, or a solution of SIS for $A_d$.

*Proof.* We check that the proof of Theorem 3(a) there applies. The bounds on the shape keep all counters below 32 and each column within one chunk, so every call lies in the slice on which $\mathcal{O}$ answers. The link adds hash steps but no Merkle tree, so the classes and windows are the same, and an entry bars at most three values. A round's challenges and grinding bits are disjoint parts of one entry's output, drawn after its prefix and nonce are fixed. So each entry is bad with probability at most $2^{-\lambda}$. A refusal only rejects. Hints that are not absorbed do no harm, since no challenge reads them and the bad sets are defined with their true values.

So the proof reads as an accepted transcript with true hints and no bad challenge, and Theorem X gives a table that is valid at $(x,h)$, for the circuit with its trapdoor branch. If the table takes that branch, it holds a preimage. Off the branch, it holds some $u'$ with the hash of $u^\circ$, and some $D'$ with zero padding and $h=\mathrm{Dg}(D')$, by part (f) of Assumption (rows) and clause (L). If $u'\ne u^\circ$ this is a collision, and if $D'\ne D$ a solution of SIS, since Check has tested $h$ on $D$. Otherwise the instance is in $\mathcal{L}$. ∎

Under Assumption (rows), Lemmas C and X′ show that an instance in $\mathcal{L}$ has no evidence against it. So in this model X is culpably sound, given SIS for $A_d$ and that nobody finds such a collision or preimage. Without grinding, the rounds over $E$ have 122.7 to 125 bits.

On a real hash, soundness is an assumption about the proof, Dg and the hash of $u^\circ$ together, for a verifier that reads all of $u^\circ$ and $D$. It differs from the base proof's. That proof commits to every wire, while X4 has $\lceil a/2\rceil+2$ uncommitted layers, nine at the shapes of Section 5. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir for a protocol with uncommitted layers. Ours only multiply, and the wires of every hash call stay committed. Whether that excludes their attack is open.

These bounds are for classical attackers. The round error of $2^{-256}$ in [our larger profile](../../conventions.md#security-bounds) is also out of this protocol's reach, since $E$ has 126 bits and its packed sums already fill the exponent.

## 4. Hiding

A merged object should not show which children went into it. Lemma Hide takes care of $D$, and the base proof [masks its own messages](../zero-knowledge/proof-cycle-node-hiding.md). The hiding protocol $\mathrm{X}^z$ masks the link's.

The usual way is to add a committed mask to each message, and let the verifier's equations become linear claims on the masks. The obstacle here is $\mu_j$, which is at once an integer, an element of $E$ and an exponent. So the prover sends it XORed with a mask from the table. Since views are linear over $`\mathbb{F}_2`$, the true value is then a view of the table shifted by public bits. Its cells behave like those of $U$, although they were fixed after the commitment, and we call them *late cells*. X4 checks the verifier's equation on them.

### The masks

Masks are uniform and used once. Assumption **(Z′)** says that no constraint or view reads a mask, except as described here. Additive masks fill blocks 64 to 127. Like the zone, these blocks are skipped by (bits) and read as zero by the base proof's bit vector $z$ and weights $\mathsf{t}$. The public input $x$ moves from block 64, to 11 aligned words that $`y_{0..3}`$ batch. All other masks lie in the data region.

**Over $E$.** The round messages of X1 to X3 and all $\mu_j$ are sent XORed with masks. Their late cells are $m_k$, and $m_0=1$ is unmasked. The running claim $c$ is now affine in $U$ and $m$. The same $m$ serves every use below.

The values $v'$, $`v'_F`$, $\mathsf{ka}$, $\mathsf{a}$, $\mathsf{b}$ and the six factors are sent in the clear and absorbed. The first three depend only on challenges. The others are blinded by dummy entries that hold uniform residues: (Q) gains a constraint $`\mathsf{a}^*\mathsf{b}^*=\mathsf{c}^*`$, and (TE) gains a claim $`j^*`$ whose six tables hold $`t^*_\nu`$ at index 0 and zero elsewhere. We set $M_E[0]=0$, so that claim's value is 0. The residues are drawn by rejection, as words below $q$. A uniform word read modulo $q$ is $2^{-56.4}$ from uniform, and 16 such words per attempt could add $Q\,2^{-51}$ to the bounds of Corollary W and Theorem S.

X3's check becomes $\sum_kw_km_k=0$. Arrange the late cells with one row for each masked element or $\mu_j$, and 12 columns for the places of its cells. Then each public weight $w_k$ is a row weight times a place weight, just the form that X4 handles. So the late cells, which are not part of $U$, go into 12 columns of X4's forest where $U$ is zero, under the table $t'=\exp(\text{row weights})$. Its exponents are read and refused like the $e_i$, and it has its own hint $`v_{t'}`$. There is room if $a\ge 9$, $l_2+16\le 2^{n-a}$ and $l_2+5m_E/2+6k+2n+1\le 2^a$, with $k$ as in X0.

The sums $\mu'$ of these columns must be hidden in turn, and one last column ends the regress. Before $\rho$, the prover sends the $\mu'$ and two 32-bit quotients $k_0,k_1$, all XORed with masks. The last column holds the cells of the $\mu'$ on constant weights, and those of $k_0,k_1$ on the weights $`-q\,2^{16i}`$ and $`-q\,2^{96+16i}`$. Its sum is known in advance, so nothing more is sent: its $\mu$ is $\mathrm{pack}(\text{sum of the place weights})+1$. The three tables of exponentials are told apart only in X5, as three terms.

**Over $F$.** Additive masks cover the pin $y$, the value $v_G$ and each element of the round messages in the fold over $F$, X4, the $a$ rounds of X5 and L1's new rounds. Where X4 shares a round with N2, the two lower coefficients keep their pads from $G$, and the two upper ones take additive masks. The pin gives weight zero to its own mask, and the checks of the layers become linear claims on masks. Check can no longer compute $v_G$, so the prover puts $\sum_j\mathrm{eq}(\rho^{[n-a]},j)\exp(\mu_j)=v_G$ among its own claims (X). The verifier needs three extensions of the bits that were sent, and takes them as hints of the kind (Y).

The values that end a layer get multiplied, so the forests blind them from inside. Each level of each forest, the leaves and $`G_\iota`$ included, becomes the product of the level below plus an offset read from $W$. The offsets lie under one unused output, also called $`j^*`$. An honest prover puts one uniform offset under each value that it will send, and a top offset that restores the output to 1, or to 0 in the fold over $F$. Unused leaves are 1, so the offsets depend on no challenge. The forest of (X) has no top offset. Instead its tables $\mathsf{A},\mathsf{B}$, and the tables $\mathsf{A}',\mathsf{B}',\mathsf{C}'$ and bits of (Y), each get a uniform entry of $F$ in a dummy claim $`j^*`$, with a matching $v$.

**Stops.** The prover abandons an attempt when a challenge would cancel a mask, and the next attempt draws anew. It keeps the base proof's stops T1 and T3 to T6, stops at once if N3's challenge $\lambda_1$ is 0, and tests the challenges $\vartheta$ of L4 as soon as it has them. A new stop T7 is tested after each challenge, before the next message: an $\mathrm{eq}$ factor of an offset or a dummy entry is 0. A challenge has at most two such values, and over $E$ there are $3m_E/2+k$ in all. So on uniform challenges T7 has probability about $(3m_E/2+k)2^{-126}$, which is below $2^{-120}$. A search for a nonce stops the attempt as in T5, after $2^{\mathsf{g}+8}$ tries for $\mathsf{g}$ bits. There is no grinding from L2 to L4's $\lambda_3$.

### Masks keep soundness and hide the witness

**Theorem $\mathrm{X}^z$ (soundness with masks).** Under the hypotheses of Theorem X, its conclusion holds for $\mathrm{X}^z$, with the same degrees.

*Proof.* Lemmas F and O cover hiding shapes. Masks and offsets are read from $W$, which is the base proof's move (Z). So $W$ and the transcript so far fix $m$, and the rounds over $E$ are (I) on the true elements. An output under $`j^*`$ is compared only with its own committed value. The pin still works, although each table brings its own mask for $y$. Its weights vanish on the zone, so two tables that differ in a weighted word give a non-constant difference in $\zeta$, which the masks, being constants, cannot cancel.

As before, X4 forces $\mu'=S+1$ on the 12 late columns. In the last column, let $`S'_0`$ and $`S'_1`$ be the two halves of its sum, less $qk_0$ or $qk_1$ and less the known constant. Both are below $2^{95.01}$ in absolute value. So $`S'_0+2^{96}S'_1\equiv 0\pmod{2^{192}-1}`$ forces both to vanish over the integers, and $\sum_kw_km_k=0$ in $E$. ∎

Below, (Z), (S), (C) and (D) are the assumptions of [the base proof's hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md): circuits do not read the zone, they have the stated structure, honest provers compute as stated and satisfy them, and a seeded attempt is determined by its listed inputs. Numbered results are also from there.

**Theorem Z (the view).** Assume (Z), (Z′) and the second part of (C). Let $W$ be valid for all values of its masks, and fix challenges that pass the stops. Then some messages of the view are jointly uniform, as words or in $F$ or $E$, namely those in the table below with $E_0$ in place of $I$. The others are functions of these, the challenges, the circuit, $x$ and $h$.

*Proof.* The view is as in Theorem 6: all messages but the salt key, the commitment, the salts and the Merkle paths. We first extend the identity of Lemma 5, $c=\langle\mathsf{W}',f\rangle+\langle\mathsf{G},G\rangle$ after the sum rounds of L4. Validity gives the base constraints, (L), (Q) and the claims (TE), (TF), (X) and (Y). The honest prover sends true values, with $\mu=S+1$. Its quotients are integers because $\sum_kw_km_k=0$ in $E$, and lie in $[0,2^{32})$ because each half of the last column's sum is below $2^{87}$. So every defect in the proofs of Theorem X and Lemma F is zero, at all challenges, and the identity follows. The verifier multiplies only values that were sent, so $\mathsf{W}$ and $\mathsf{G}$ are functions of the messages and challenges. The link's weights vanish on the zone, so there $\mathsf{W}$ lives on positions 64 to 96, and $`\mathsf{W}'[96]=\lambda_2\,\mathrm{eq}(\vartheta,42)\ne0`$.

As in Theorem 6, take $f_1=f+\lambda_3G$ as a mask in place of $G$, and put $I=\langle\mathsf{W}',f\rangle$. Now order the messages in groups, so that each group is made uniform by its own masks and reads no mask of a later group. Lemma 1 there calls this a *sweep*.

| Group | Messages | Their masks | What their true values read |
|-|-|-|-|
| 1 | $f_1$ | $f_1$ | |
| 2 | $\mathsf{a}$, $\mathsf{b}$ and the six factors | $`\mathsf{a}^*,\mathsf{b}^*,t^*_\nu`$ | $U$, each with one dummy entry |
| 3 | The XORed words, in the order of sending | One word each | $U$, and for $\mu',k_0,k_1$ the late cells before them |
| 4 | The values of $\mathsf{A},\mathsf{B}$, and the four of (Y) | Their dummy entries | Short tables, and bits of the children |
| 5 | The values sent in each forest, from the leaves up | One offset each | $U$, late cells, and offsets at or below their level |
| 6 | The elements with additive masks, and then $y$ | One mask each | $W$ from block 128 on; for $y$, all of $W$ off the zone but its own mask |
| 7 | $s'$ | Positions 64 to 95 | These, and $W$ from block 128 on |
| 8 | $I$ | Position 96 | $W$ off the zone, and positions 64 to 96 |
| 9 | The elements padded from $G$, with N4 before N3 | Their positions, in rows below 16 | The same, and for N3 the pads of N4 |
| 10 | The $Rt_0$ opened values of $W$ | Positions below $t_0$ | All of $W$ |

In groups 2, 4 and 5 a mask enters with an $\mathrm{eq}$ factor that T7 keeps nonzero, and $`H_\iota`$ holds its weighted offset raised to the power $2^\iota$, a bijection. The only masks in $U$ are those of group 2 and their function $`\mathsf{c}^*`$. In group 6, the terms of a claim that are linear in earlier additive masks, offsets or words are free of the round's variable. So they enter only the coefficient that is not sent, $`h_0`$ in an eq round and $`h_1`$ in a sum round. The tables of L1 read blocks below 128 as zero. Groups 7 to 10 are uniform for the reasons given in Theorem 6, with $t_0\le64$ points in the last. The values $v$ of the dummy claims and the top offsets are functions of the masks of groups 4 and 5, and are read only from group 6 on.

By the identity, $E_0=\langle\mathsf{G},f_1\rangle+\lambda_3(c+I)$, so $E_0$ may replace $I$. As in Theorem 6, $E_2$ and the opened values of $G$ solve the verifier's equations, and the messages after L4 are functions of $f_1$ and the weights. The values $v'$, $`v'_F`$ and $\mathsf{ka}$ and the rounds of X3′ read only public tables and challenges. The values $v_1,\ldots,v_7$, the rounds after them and the hints read these, $s'$ and other words that were sent. ∎

**Corollary W (witness indistinguishability).** Assume (Z), (Z′) and (C), and uniform draws. For each $(x,h)$ there is a distribution within relative entropy $n_02^{-256}$ of the record of an attempt on any table that is valid for all values of its masks, where $n_0$ is the length of the first level's code. So for any hash, an attacker tells proofs on two such tables apart with advantage at most $\sqrt{2Qn_0}\,2^{-128}$ over $Q$ attempts.

*Proof.* First, Proposition 7(a) holds. A prefix that ends before $E_0$ is handled by the sweep above, without groups 1, 8 and 10 and with each $G[p]$ as its own mask. It needs T7 for the values sent so far, $\lambda_1\ne0$ from N4 on and T3 from L3 on. From $E_0$ on, the challenges extend to ones that pass the stops, so the prefix is a marginal of the view. Stops, refusals and least nonces depend only on the transcript so far, so Lemma 2 there applies. The proof of Theorem 9 uses Lemma 3, which holds for columns of any length $R+3$ with a key of $R+10$ words, and that each column is uniform, which holds because position 0 is a mask in every row and in $G$. There is no accumulator to pay for. ∎

At the shape of Section 5 [this is](../../code/recursion/local-merge-verifier/cost.out) $2^{-117.5}\sqrt Q$, for 73 MB of random draws per proof, of which 66 MB are salts. Given Lemmas C and Hide, Theorem C2 of [the lemmas on dithering](sampling-folding-encoding-lemmas.md) then adds $D$: objects with the same id, rank and $u^\circ$ have nearly the same distribution. The rank stays visible.

### Seeded randomness

A practical prover expands a seed, and a cloned prover may use one twice. In Section 7 of the hiding analysis, the seed is a hash of the prover's input $\mathrm{in}$ and three strings: a stored key, a string from the caller and bytes from the system. One of them must be uniform, secret and used nowhere else. We keep that derivation, with these changes.

- The key is that of Section 2, and covers all tables and parameters, down to the shapes and the places of the masks. The input $\mathrm{in}$ covers the rank, $u^\circ$, the map and all slots in order.
- The stream that yields the attempt's seed $sd_i$ also draws the blinders and dither.
- The mask key $mk_i$ draws all masks. Beside the seed and its other inputs there, it hashes $h$, the *outer words* (inputs and outputs) of the hash blocks, and every data word that is neither a mask nor a function of masks (as $`\mathsf{c}^*`$, the values $v$ of $`j^*`$ and the top offsets are). Assumption **(D′)** says that these words and the masks fix $W$.

Two requests are *alike* if they agree in everything that enters the seed, and *equal* if they also agree in everything that enters $mk_i$. The XOR masks must come from $mk_i$. If they came from $sd_i$, two alike runs would put one mask on two different values of $\mu_j$ and leak their XOR.

**Theorem S (seeded provers).** Assume the hypotheses of Theorem 11 of the hiding analysis, read with Com for the fold and with (D′) for the clause on outer words, and those of Corollary W and Lemmas C and Hide. Then parts (a) to (c) of that theorem hold with $D$ in place of the accumulator. That is, if both sides of the game have the same alike and equal pairs, the advantage over $Q$ attempts is at most $\varepsilon+2(\mathsf{prf}+\mathsf{col})$, for its PRF and collision terms and

```math
\varepsilon=2\sqrt{Q\,(n_0+2T+2)}\cdot 2^{-128}+2^{-254}.
```

The last term is the share of bad keys, with room for their rounding in Section 1. Alike requests share $D$, and equal ones share the whole attempt. If all three strings behind the seed are known, $D$ is a known function of $\mathrm{in}$.

*Proof sketch.* Replace the three PRF families by random functions. Blinders are then uniform and new unless requests are alike, and masks unless they are equal. Barring a collision, equal $mk_i$ means equal tables, commitments and challenges, so no mask meets new challenges. Squared Hellinger distances add along the game: $(T+1)2^{-256}$ for each new $D$, by Lemma Hide, and $`n_0\,2^{-257}`$ for each new proof. Theorem Z holds for every valid table, and so also given earlier proofs on that table. Hints are functions of the challenges and the words sent. ∎

At the shape of Section 5, $\varepsilon$ is about $2^{-117}\sqrt Q$. With seeded randomness, $D$ too hides only computationally.

## 5. What it costs

[A cost model](../../code/recursion/local-merge-verifier) solves for the size of a proof whose circuit verifies proofs of that size. Its sizes and counts of hash calls follow from the protocol, with allowances for the verifier's wires and helper values. Its times are estimates for one core. They add the [measured time](../../code/recursion/local-merge-verifier/base/base_times.out) of the base proof at the same shape to operation counts for the link, at the [measured rates](../../code/recursion/local-merge-verifier/kernels/kernels_times.out) of its inner loops. They leave out the filling of the table.

X4 dominates the link. Our prover for it [takes 3.8 products](../../code/recursion/local-merge-verifier/kernels/kernels.out) in $F$, or about 10 ns, per bit of $U$.

### Merging

A payment here has up to four actions and two wallet proofs with their encrypted witnesses, [259 kB for value and 142 kB for spend authority](../../code/systems/one-proof-ledger/price.out). Rank 1 merges two payments, and each later rank merges four objects. All four ranks use one hiding shape, with 22,528 blocks, 63 queries at the first level and $a=14$. Its proofs take 156 kB, of which the link is 36 kB and $h$ 2.7 kB. The last row is the 81 kB variant of [the recursive design](../systems/recursive-design.md), which is the base proof alone, with [its own timings](../systems/build-timings.md). The other rows are [the model's](../../code/recursion/local-merge-verifier/cost.out).

| Rank | Payments | Object (kB) | Blocks to verify it as a child | Proving (s) | Checking the children (s) | Check (ms) | Keys (MB) |
|-|-|-|-|-|-|-|-|
| 1 | 2 | 460 | 3,900 | 1.6 | 0.04 | 25 | 79 |
| 2 | 8 | 706 | 4,100 | 2.2 | 0.10 | 52 | 156 |
| 3 | 32 | 986 | 4,400 | 2.6 | 0.21 | 84 | 234 |
| 4 | 128 | 1,312 | 4,700 | 3.1 | 0.34 | 123 | 313 |
| 81 kB variant | any | 81 | 1,824 | 0.7 | 0.02 | 11 | |

A child costs 2.1 to 2.6 times as many blocks as in that variant. The base proof's part grows from 1,800 hash calls to 2,800. The link adds about 790 calls and 250 blocks of wires and helper values, while $D$ takes only one block per 1,664 bytes. At rank 4, the base proof takes 1.0 s of the proving time and X4 takes 1.1 s.

The bytes are mostly the digest's doing. An object must have room for a wallet proof and every merge proof on the path above it, since aimed keys would decrypt them, so it grows with each rank. Every merge or rerandomization spends a rank. Over all the merges, the work is 1.25 s per payment, against 0.027 s for the 81 kB variant, which can merge 64 at once. A fifth rank needs a larger shape, of 25,600 blocks. Its code has a lower rate and needs only 55 queries at the first level, so its proofs are shorter, at 151 kB. There an object holds 512 payments in 1.7 MB and takes 4.3 s to prove, and the work per payment is 1.6 s.

### What the guessing costs

The reduction guesses a path, and so loses a factor $W_1$, the product of the arities. As in Lemma 2′ of [the ledger](../systems/one-proof-ledger.md), the terms of rank $r$ count $W_r$ times, the product of the arities from $r$ up, except that the LWE terms of the map rows count $`W_{r+1}`$ times. At rank 1 the arity is 2, the number of slots for one kind of wallet proof. The ledger's bound on theft follows two paths.

At our arities, collisions are then counted about $17W_1$ times, with those inside each proof's soundness (Theorem $\mathrm{X}^h$). We [compute](../../code/recursion/lattice-digest-link/digest.out) that for an ideal 256-bit hash the classical bound on these keeps 123.5, 122.5 and 121.5 bits at depths 3, 4 and 5, that on the round errors 124.6, 122.6 and 120.6, and their sum 123.2, 121.8 and 120.3, each counted to where it reaches 1.

SIS and LWE come on top, and LWE keeps fewer bits than the hash. A key is aimed about $10W_1/3$ times, and has $(1+\varphi)l'=256$ secrets beside those of the map. That takes about 15 to 19 bits from the guidelines' 128, if time $t$ gives an advantage of at most $t/2^{128}$. Of the 100 bits by core-SVP in Section 1, it leaves 81 to 85.

## 6. Related work and open problems

The link owes most to BitZ. Bloemen et al. split the weights as a tensor, send one integer $\mu_j$ per column, and check those in the exponent with product trees. They also have views under XOR, and the early sample that we call the pin. Checking integer arithmetic in the exponent comes to them from [Binius64](https://www.binius.xyz/blueprint/). Here we adapt the method to recursion and hiding. [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) cross between the two worlds in the other direction, proving claims over a binary field about a lattice commitment.

Somewhere statistically binding hashes are due to [Hubáček and Wichs](https://eprint.iacr.org/2014/669). Pairing an extractable one with a sound argument is a folklore way to make a batch argument, which [Nassar](https://eprint.iacr.org/2026/1785) discusses in Section 1.2. [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) reach rate 1 from LWE, and so can compose batch arguments repeatedly. Our digest has the form of the trapdoor hash functions of [Döttling et al.](https://eprint.iacr.org/2019/639): a short hash, a key that hides an index, and a short value from which, with the hash, a trapdoor recovers that entry. It is also akin to the high-rate encryption of [Brakerski, Döttling, Garg and Malavolta](https://eprint.iacr.org/2019/720) and the private information retrieval of [Menon and Wu](https://eprint.iacr.org/2022/368).

[Frigo and shelat](https://eprint.iacr.org/2024/2010) hide sumcheck messages with committed pads, and [Xie et al.](https://eprint.iacr.org/2019/317) mask layered sumchecks. [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) accumulate evaluations of public polynomials, as our hints do, and [Chen](https://eprint.iacr.org/2025/1905) folds lattice statements without hashing inside the circuit.

The main open problems are a circuit for the verifier that meets Assumption (rows), and soundness on a real hash with uncommitted layers. Also, the link asks little of its base: a short list of bit tables, one pin, free words, and a few linear claims on bits and words. Does it fit the base proof's wide shapes, or a proof in the style of Ligero?

## Appendix A. Assumption (rows)

Here $V^\circ$ is the verifier for the type in a slot. It checks the base proof, the link and, for a hiding child, the additions of Section 4, with challenges from the real hash. For a wallet proof it is the verifier of Section 2, and the slot's $u^\circ$ is the proof's whole instance, the encrypted witness included, so the parent hashes all of it. It outputs its claims of the kinds (TE), (TF), (X) and (Y) as hints.

The sizes allowed are these. The views take 13 matrices of $M_F$, under their own ids, and $m_F=(n-2)+(b+8)+9$. Clause (Q) has at most $2^{m_E/2}$ constraints, in one sub-cube per child, with the groups in $M_E$ aligned. At the shapes of Section 5 a child has [about 20,000](../../code/recursion/local-merge-verifier/cost.out), so $m_E=36$ serves 8 slots, and 16 slots need 38, with two short tables of 128 wires in (TE).

**Assumption (rows).** For each merge circuit there are glue constraints, views and matrices $A_E,B_E,C_E$, fixed by the id and within these sizes, such that the following hold for every slot.

- **(a)** Each input, intermediate value, advice value and hint of $V^\circ$ has a place in $W$ fixed by the id. Inputs are words of the slot, values in $E$ are wires, and the wire of a message or challenge is a view of the words that are hashed.
- **(b)** The child's $x$ is built from the parent's word $\mathrm{key}$, the id and rank in the slot's type, and the hash of the child's $u^\circ$. That rank picks the hash tweaks, and is below the parent's.
- **(c)** The slot's constraints hold, for some choice of the helper words that only they read, if and only if every step of $V^\circ$ holds at these places. This covers hash calls, operations in the two binary fields, comparisons of words and operations in $E$ on wires modulo $q$. Every test passes, no refusal occurs, and advice equals the value that $V^\circ$ computes (modulo $q$ on wires).
- **(d)** The tables, points and values that (TE), (TF), (X) and (Y) read for the slot are those at the places of its hints, with $M_E$ and $M_F$ cut to the child's rank and below. Clause (Q) and $\exp$ read $e$, and the weights $w$ of Section 4, through one view, and read the same words of $\mu$. The equations of Dg in (L) read the slot's $h$ and its whole padded $D$.
- **(e)** The constraints (c) of distinct slots share only public words, and read no mask, blinder or auxiliary cell of Op. The equations of Op in (L) read, whole, the slot words and the map that (a) to (f) read.
- **(f)** Off the trapdoor branch, further constraints hold, as in (c), if and only if $x$ holds the id, the rank and the hash of the $u^\circ$ in $W$, and $u^\circ$, the lifts and the map meet the application. This is the ledger's relation $N_r$ with $D$ blinded and sent in the clear, side tests included, apart from Op and the Checks. The proof's own equations of Dg read $h$ and the $D$ of Op.

This is Hypothesis (F) of the base proof, made two-sided and taken at these shapes.

## Appendix B. The base proof at other shapes

Here letters such as $R$, $G$, $f$, $c$, $\eta$, $\vartheta$, $\mathsf{W}$ and $\mathsf{G}$ are those of [the base proof](self-verifying-proof-format.md), and so are the names of its rounds. Theorem I in Appendix G of [the standard-parts design](../systems/standard-parts-design.md) treats that protocol at general shapes, with lanes much like ours, and we follow its proof.

### Shapes

A *shape* is narrow, with $2^b$ blocks, $R=52$ rows and $\kappa_0=6$. It has levels $l=0,\ldots,J$ with $J\ge1$, and its last level is checked by the polynomial-multiplier test, with integers $k,r,\mu,A$. These satisfy $A\ge k+3r$, $\mu\mid k$, $k\le2^{m_J}$ and $`A\le n_J<2^{64}`$. The last step of the openings uses the least $m'\ge m_J$ with $2^{m'}\ge\max(k+r,k^+)$. The matrix $U$ has $n\ge b+2$ and $a\le16$. A hiding shape has a zone, a row $G$ and salts as in the base proof's shape Pool, $t_0\le64$ and $b\le21$, so that the $2b+53$ pads after N1 fit in positions 97 to 127 and 191 to 255.

For each level $`l<J`$, take a threshold $`\mathsf{a}_l`$ and an integer $`M_l\ge3`$ with $`\sqrt{n_l(k_l-1)}\,(1+1/2M_l)\le\mathsf{a}_l\le n_l`$. Put

```math
\mathcal{J}_l=\Big\lfloor\frac{n_l(\mathsf{a}_l-k_l+1)}{\mathsf{a}_l^2-n_l(k_l-1)}\Big\rfloor,\qquad N_l=\frac83\,\frac{n_l^2(M_l+1/2)^3}{k_l-1},
```

and $`\mathcal{J}_J=1`$, $`L_0=\mathcal{J}_0`$. The shape is *admissible at $\lambda$* if these quantities are all at most $2^{-\lambda}$:

| Round | Quantity |
|-|-|
| The pin | $\binom{L_0}{2}2^{b+8-192}$ |
| Rounds over $F$ up to L3 | $`L_0\,2^{31-192}`$, given $b+4\le31$ and $n-a\le31$ |
| A round of the row fold at level $`l<J`$ | $`N_l/(2^{192}-1)+2\mathcal{J}_l2^{-192}`$ |
| The point $\zeta$ after oracle $l+1$, for $`l+1<J`$ | $`\binom{\mathcal{J}_{l+1}}{2}(k_l-1)2^{-192}`$ |
| Test $`l<J`$ | $`2^{-\mathsf{g}_l}\big(((\mathsf{a}_l-1)/n_l)^{t_l}+(t_l+1)\mathcal{J}_{l+1}2^{-192}\big)`$ |
| The seeds | $\epsilon_1$, from Section 4 of the base proof |
| The point $\zeta$ at the last level | $(k/\mu+r-1)2^{-192}$ |
| Test $J$ | $`2^{-\mathsf{g}_J}\big(((\max(A,k^++r)-1)/n_J)^{t_J}+t_J2^{-192}\big)`$ |

[A script](../../code/recursion/local-merge-verifier/shapes.py) searches for such shapes and evaluates the list.

### The front

The constraints (bits) read $z_u$ as zero on the data region, and in a hiding shape on all blocks below 128. The weight $\mathsf{b}(u)$ is zero there too. The rounds change as follows.

- **In place of N0.** The last layer of X4 has $n+2$ variables. Its point consists of $n$ round challenges of the layer before, and the pair $(\gamma,\gamma^2)$ from the merge after it. Take $b+2$ of the round challenges as $`r_{6..}`$, and run the eq rounds for the other $n-b$ coordinates first. Let $p$ be the last of their challenges [7], let $c''$ be the layer's running claim, and put $\eta=p$.
- **N1.** As in the base proof, and add $\eta^3c''$ to $c$.
- **N2.** The rounds also carry $\eta^3\Phi$, where $\Phi$ is the layer's sum of products of four tables. Rounds 6 to $b+7$ have degree 4.
- **N4.** Also send the values of the leaves, and add $\eta^3$ times the value of $\Phi$ that they give. The powers of $\alpha$ from 9 on go to the definitions of the twelve leaves, the pin, $h$ and the claims kept. These are the checks of at most $\lceil a/2\rceil+1$ layers, and the definitions of the values of $\mathsf{A},\mathsf{B}$ and (Y). So the degree is at most $\lceil a/2\rceil+29$.
- **After N4.** Run the $a$ sum rounds of X5. The claim is now $`c=\sum\mathsf{N}(i,u,j)W[u,j]_i+\langle\Gamma,W\rangle+\langle\mathsf{G},G\rangle`$. Here $\mathsf{N}$ is a multiple of $\mathsf{b}(u)N(i,j)$ plus the weights of the views, and $\Gamma$ collects the weights on words.
- **L1.** Run $b$ sum rounds on $u$, drawing $\varrho$, and then eight on $j$, drawing $\ell$. In a hiding shape the table of bits is read as zero on blocks below 128. Put $`\mathsf{n}_i=\tilde{\mathsf{N}}(i,\varrho,\ell)`$, and let $\mathsf{t}(u,j)$ be $\mathrm{eq}(\varrho,u)\,\mathrm{eq}(\ell,j)$ on the blocks that are read.
- **L2 to L4.** As in the base proof, with $\langle\mathsf{n},s'\rangle$ in place of $v_1$. It is a combination of $v_1,v_3,\ldots,v_7$ whose factors the verifier computes from challenges and hints. Sum rounds scale $\Gamma$ and $\mathsf{G}$ by their challenges.

**Lemma F (the front).** Fix a table $(W,G)$ before X0, and let the hints and $v_1,\ldots,v_7$ be true. Suppose that a constraint of the base proof fails on $W$, or $x$ or $h$ is not in its place, or the last layer starts from a false claim, or one of the claims kept for $\alpha$ is false. Then each round of degree $\delta$ has a bad set of density at most $\delta2^{-192}$, outside which a check fails or the front ends with $c\ne\langle\mathsf{W},f\rangle$.

*Proof.* As in Lemma 2 of the base proof, packing 64 bit defects by the fixed $`r_{0..5}`$ is (R). This leaves tables of defects on $b+2$ variables: $`T_0`$ at each of the 64 points of the skip, and $`T_1,T_2`$ for the glue. They are fixed with the table. If one is nonzero, we follow it through the rounds whose challenges become $`r_{6..}`$. It is linear in each variable, so its restriction becomes zero for at most one value of each. These challenges are distinct and uniform, and moves on disjoint defects share a round.

At $p$, let $`\mathsf{h},\mathsf{h}^*`$ be the sent and true polynomials of the layer's round. The merged defect at point $i$ of the skip is $`T_0(i)+pT_1+p^2T_2+p^3(\mathsf{h}+\mathsf{h}^*)(p)`$, where the restricted tables are constants fixed before $p$. The terms have disjoint ranges of degrees, up to 7, so all 64 polynomials vanish only if the tables and the layer's defect do. N1 is (I) as before, since a constant term is a polynomial in $Z$. N2 is (I): a term free of a variable passes an eq round unchanged, and $`w_3`$, $x$ and $h$ ride on its challenges. N3 is unchanged. N4 is (O) for the values sent, and (M) on distinct powers of $\alpha$.

The $a$ rounds of X5 are (I), and with a true $v_t$ the factor that they leave is the true one. In L1, the tables $\mathsf{N}$ and the bits are fixed by $W$ and the transcript, and the round polynomial is a sum over $i$ of products of two linear functions, so these rounds are (I) of degree 2. A view is $`\sum_s\Pi_s\otimes\beta_s`$, so a tensor of weights on its words and bits pulls back to $`\sum_s(\Pi_s^T\cdot)(u,j)\,(\beta_s^Tw)(i)`$. At $(\varrho,\ell)$ and paired with $s'$, this is that view's value among the $v_3,\ldots,v_7$ of X5. L2, L3 and L4 are as in Lemma 2, whose argument for L3 holds for any weights $\mathsf{t}$ and $\mathsf{n}$. ∎

### The openings

**Lemma O (the openings).** The list $\Lambda_0$ is fixed by the first oracle and has at most $L_0$ tables. From L4 on, each round has a bad set whose density is at most the quantity listed for it, or $2\cdot2^{-192}$ for the other sum rounds. Let $v_2$ and the verifier's other weights be true. Then an extractor maps each accepted transcript with no bad challenge to a member of $\Lambda_0$ whose claim $c=\langle\mathsf{W},f\rangle$ after L4 is true.

*Proof.* This is the proof of Theorem 1 of the base proof, without its use of Lemma 2. The two facts that it imports are stated for all sizes. For upper levels we use the count $`N_l`$ of Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), which costs a factor $2^{192}/(2^{192}-1)$ for many rows, as in Theorem I. It holds for sets of $`\sqrt{n_l(k_l-1)}\,(1+1/2M_l)`$ points or more, and so for those of $`\mathsf{a}_l`$. The step for a middle level uses only the lists of two neighboring levels, so it repeats for each $`l+1<J`$. The row $G$ counts as equal rows of a last variable at level 0. The step for the last level uses $A\ge k+3r$ and $\mu\mid k$, and the choice of $m'$ lets the last sum rounds cover $g$ and $g_2$. Nothing reads $\mathsf{W}$ except through the claim and its final value. ∎
