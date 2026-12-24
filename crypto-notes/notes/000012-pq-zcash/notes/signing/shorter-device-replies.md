# Shortening a device's proof from 30 kB to 22 kB

In [Tachyon](../../01-tachyon.md), a signing device approves a payment with 128 bytes of curve signatures. In [the logged design](../systems/logged-design.md), our hash-based ledger that leaves a few digests of every proof on chain, the device sends a zero-knowledge proof instead. This *reply* proves knowledge of the secret key behind $rk$, a commitment made with AES, and takes 30.5 kB. How much shorter can the reply be, without asking more of the device?

Two changes bring it to 21.9 kB. We redraw the opened columns until their Merkle paths overlap enough to fit under a cap. And we split the circuit into four quarters that share one short quotient polynomial, which about halves the table that the device commits to. We show that the new protocol, run interactively, is sound and hiding (Lemma 1), and at our parameters no round's error grows. On our test chain an emulated device takes about as long as before, and can do so in 36 kB of RAM, where it used 43.

The price falls on the proofs that check this one inside a circuit, since the verifier now multiplies values from the prover 192 times. We show that the design's merge proofs, which combine several proofs into one, and its block proofs, the final proofs that go into a block, remain able to check it, with new rows and constraints (Lemmas 2 and 3 for merges, Lemma 2 for blocks). We compute that the classical bounds on theft keep their figures. The design's theorems are stated for the 30 kB proof, so the 22 kB proof is an option beside them.

## Two ideas

The 30 kB proof is in the style of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The prover writes its witness in a table, encodes each row with a Reed–Solomon code, and commits to the 1,024 columns in a Merkle tree. It answers two challenges with messages, and a third by opening 37 columns. The columns take 11.8 kB, their Merkle paths 11.2 kB, and the messages 7.3 kB.

### Cap the Merkle paths

In a tree of eight leaves, opening two siblings takes two hashes, whereas opening one leaf in each half takes four. We call the hashes that open a set of leaves its *co-path*. Its length is a matter of luck, and a reply of fixed length must have room for the worst case, at 64 bytes a hash. Sending a co-path in place of separate paths is the *Octopus* of [Aumasson and Endignoux](https://eprint.iacr.org/2017/933).

Our trees stop short of the root, at a level of *subroots* that are hashed together, so a co-path includes every subroot with no opened column below it. The 30 kB proof has 64 subroots and takes each column from a different one, so it always sends 175 hashes.

We will use 32 subroots, and draw 29 columns freely. Their co-path has between 33 and 148 hashes, and 129 on average. So we cap it at 129. When a draw exceeds the cap, prover and verifier both discard it and read on in the oracle's answer. This keeps 52% of the draws, so it costs less than one bit of soundness. Applied to the 30 kB proof, this *capped draw* over 32 subroots gives a third of our saving, partly because a free draw needs two fewer columns.

[Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778) proposed such a cap for hash-based signatures, and [Abri and Katz](https://eprint.iacr.org/2025/2069) develop it under the name *forced pruning*. [Baum et al.](https://eprint.iacr.org/2024/490) use one to shorten FAEST. Their signers search for a counter that gives a good draw. Our verifier repeats the draws itself, so there is no counter to keep on chain.

### Add the quotients

The circuit has 2,112 AES S-boxes, and each is a gate of the form $XB=C$ over a binary field. Give each gate a point, let the polynomials $X$, $B$ and $C$ interpolate the gates, and let $Z$ vanish on the points. The gates hold exactly when $(XB+C)/Z$ is a polynomial. So the prover commits to this quotient $Q$, and the verifier tests $XB+C=ZQ$ at random points. But $Q$ has a coefficient for every gate, and fills half of the table.

Suppose that there were just two gates, at $y_1$ and $y_2$, and that they were wrong by $\delta_1$ and $\delta_2$. The sum $\delta_1/(Y-y_1)+\delta_2/(Y-y_2)$ is a polynomial in $Y$ only if both errors are zero, because poles at different points cannot cancel. The same goes for sets of gates. We split the gates into four quarters, each with its own $X_p$, $B_p$, $C_p$ and $Z_p$, and commit only to the sum of their quotients:

```math
Q=\sum_{p=1}^{4}\frac{X_pB_p+C_p}{Z_p}.
```

This $Q$ is a quarter as long, and a false gate anywhere still leaves a pole.

The test at a point $r$ now has four products. Revealing and masking both factors of each would use up the saving, so the prover reveals only $X_p(r)/Z_p(r)$, under a mask. Once that factor is public, the product is linear in the witness, and joins a linear test that the proof runs anyway. In all, the table falls from 4,320 cells to 2,191. Its rows can then be half as wide, which lowers the rate of the code, and under the capped draw 29 columns do the work of 35.

The catch is that the weights of the linear test now depend on a message. The verifier must multiply one value from the prover by another 192 times, where before it did so once. That is cheap to do directly, but it matters when a circuit runs the verifier.

## The protocol

We give the protocol as a change to the 30 kB *approval proof* in Section S3 of [the logged ledger's proof systems](../systems/logged-ledger-theorems-soundness.md). Section and result numbers that begin with S refer to that page. Whatever we do not mention stays, and formats bound every degree. The proof's *type*, the digest of its parameters, now also covers the choice of this variant, the split into four, the cap and the bound on draws.

### What stays

The table holds 16-bit *symbols* of a field $\mathbb{B}$, whose extension $\mathbb{K}$ has $q=2^{128}$ elements. Write $\sigma$ for squaring. An $`\mathbb{F}_2`$-affine function of the symbols has the form $`\sum_{j<16}\sigma^j(f_j)`$, where the *parts* $f_j$ are affine over $\mathbb{K}$, and the prover claims a value by sending its parts. The factor $X$ needs only parts 0 and 8, whereas $B$ needs all 16, which makes $X$ the one to reveal. The relation asks that the gates hold, and that seven affine functions $cl_j$ of the witness equal the seven elements $rk_j\in\mathbb{K}$ of the commitment.

The verifier opens $l$ of the $\ell=1{,}024$ columns. A row is a polynomial of degree below $k_0+l$. Its *cells* are its values at $k_0$ points, with vanishing polynomial $Z_0$. The second message includes $R$, which combines the rows under a random matrix $\Gamma$ and adds $\eta$ mask rows. The next challenges combine the parts into one affine form in the cells, with constant $c_0$ and weights $`w_{\mathrm{row}}`$. The third message is $`V=M_0+Z_0M_1+\sum w_{\mathrm{row}}\cdot\mathrm{row}`$, of degree below $A=2k_0+l$, where $M_0$ and $M_1$ are masks. A column *fits* $R$, or $V$, if combining its entries in the same way gives that message's value at the column's point.

The verifier has two halves. *Derive* makes the oracle queries, and writes the statement, the three rounds' digests and the challenges in a *record*. *Check* tests the rest of the proof, its *body*, against the record. Only Check ever runs in a circuit.

### What changes

**The table.** Split the $n=2{,}112$ gate points, which lie in $\mathbb{B}$ as in S3, into quarters $D_1,\ldots,D_4$ of 528. Let $Z_p$ vanish on $D_p$, let $X_p$, $B_p$ and $C_p$ interpolate the gates there, and put $Z=\prod Z_p$.

The prover will send 24 parts at each point, indexed by $`e_{p,0}`$, $`e_{p,8}`$ and $`v_0,\ldots,v_{15}`$, where the last subscript is the exponent $j$. In place of S3's pad gates, each index but $v_0$ has $8s$ uniform pad symbols $a$, where $s$ is the number of points. They give a pad polynomial $\Pi=\sum_a\sigma^j(a)N_a$, on a basis $N_a$ of the polynomials over $\mathbb{B}$ of degree below $8s$. Put $`E_p=X_p+Z_p(\Pi_{e_{p,0}}+\Pi_{e_{p,8}})`$ and

```math
Q=\sum_p\frac{E_pB_p+C_p}{Z_p}+\sum_{j>0}\Pi_{v_j},\qquad\deg Q<q'=528+8s-1.
```

The cells of $Q$ follow the pads with no gap. They are its values on $q'$ further points, whose monic vanishing polynomial is $T$.

**Round 1.** Once it has committed to the table, the prover receives $\Gamma$ and points $r_1,\ldots,r_s\in\mathbb{K}$. Each $r_i$ is uniform subject to $b$ fixed bits of its trace to $\mathbb{B}$ encoding $i$, with $2^b>s$. That condition excludes the points at which the pads would not hide. It also keeps $r_i$ outside $\mathbb{B}$, on which the trace is 0, and hence no $Z_p(r_i)$ is zero.

**Round 2.** The prover sends $R$. At each $r=r_i$ it sends the two parts $e$ of each $g_p=E_p/Z_p$, and the parts $v_j$ of

```math
\sum_p\Bigl(g_pB_p+\frac{C_p}{Z_p}\Bigr)+Q+\sum_{j>0}\Pi_{v_j}+T\sum_jr^jcl_j.
```

In this sum $g_p$ counts as a public constant. Part $j$ reads it as $`\sigma^j(g_{p,i,j})`$, from the *tail* of the message,

```math
g_{p,i,j}=\sigma^{-j}(e_{p,0}+\sigma^8e_{p,8}),\qquad j<16.
```

The tail is hashed, but need not be sent. The challenges are uniform in $\mathbb{K}$. They are the $\vartheta_i$ and 24 values $`\beta_{\varkappa}`$, which combine the parts as in S3, and weights $`\zeta_{p,i}`$, $`\zeta'_j`$ and $`\zeta''_i`$ for the first test below.

**Round 3.** The prover sends $V$. Its weights are now $`w^0+\sum g_{p,i,j}w^{p,i,j}`$, where $w^0$ and the $w^{p,i,j}$ depend only on the challenges. So does $c_0$, because $B$ is additive in the witness, with no constant.

Derive reads the oracle's answer in 64-byte blocks. The first blocks give $\lambda_1,\ldots,\lambda_l\in\mathbb{K}$. Each later block gives 51 ten-bit numbers, whose first $l$ distinct ones are a candidate. The block is refused if it has fewer, or if the candidate's co-path has more than $\mathsf{cap}$ nodes. The set $J$ of opened columns is the first candidate accepted, or $`\{0,\ldots,l-1\}`$ after 255 refusals. Let $z_1,\ldots,z_l$ be the points of its columns, in order.

**The tests.** S3's product test T2 goes, and four tests remain.

- T1 asks that a weighted sum of *brackets* be 0. For each $p$ and $i$, the brackets $`g_{p,i,0}+e_{p,0}+\sigma^8e_{p,8}`$ (for $j=0$) and $`\sigma^jg_{p,i,j}+g_{p,i,0}`$ (for $j>0$) check the tail, with weights $`\zeta_{p,i}\zeta'_j`$. At each $r=r_i$, the bracket $\sum\sigma^jv_j+T\sum r^jrk_j$ checks the relation, with weight $`\zeta''_i`$.
- T3, as in S3, compares the sum of $V$ over the $k_0$ points with the parts that were sent.
- Each opened column must fit $R$.
- T4′ asks that $`\sum_i\lambda_i(V+M_0+Z_0M_1+\sum w_{\mathrm{row}}\cdot\mathrm{row})(z_i)=0`$. It tests all the columns against $V$ together, so that each of the $64s$ entries of the tail is multiplied only once.

### The wire form and the body

The subroots lie at height $h$, which is 5 when there are 32. A node or leaf is *open* if it covers a column of $J$. The co-path lists, in order of least column, those that are not open and are either subroots or children of an open node.

The proof travels in a *wire form*, which pads the co-path with zeros to $\mathsf{cap}$ nodes and omits the values that the tests determine. Unpacking refuses a wrong length or nonzero padding. It restores the omitted values, setting each bracket and each term of T4′ to 0 as in an honest proof, and hashes the open nodes upward.

The result is the body. It holds $rk$ and all the subroots, both messages in full, and the inputs of the three chained digests. For each $z_i$ it holds the salted column and $h$ strings of two sibling hashes. Every subroot and sibling is open or in the co-path, so none is missing. Shared strings are repeated, which gives the body the same shape for every $J$.

Check runs the four tests, and verifies the fixed bytes, the digests and the paths. On a path, the hash of the column, and then of each string, must be the half of the next string that the next bit of the column's number selects, lowest bit first. The last hash must be the subroot that the upper bits select.

## Soundness and hiding

Besides completeness, we keep three properties from Theorem S3.2. Property (S) is round-by-round soundness, with error $\varepsilon_i$ in round $i$. Property (CK), from [the ledger theorem without oracles in circuits](../systems/ledger-theorem-no-oracle.md), is about knowledge: unless one of the first two challenges was bad, a witness can be decoded from any set of columns that answers more than a fraction $\varepsilon_3$ of the last challenges. Property (Z1) is perfect honest-verifier zero knowledge.

These are properties of the interactive proof, with truly random pads, masks and challenges. The reply takes its challenges from a random oracle, commits with the fixed hash $H$ of [the logged ledger](../systems/logged-ledger-theorems.md), and expands the device's randomness from a key. So its soundness also needs collisions of $H$ to be hard to find, which Theorem M there charges for classical attackers. Its hiding needs $H$ to be a PRF, and pays for first digests that repeat or were queried before, as in the first two hops of the proof of that page's Theorem A.

A cheater's columns need not come from polynomials at all. A *tuple* is a choice of one polynomial of degree below $k_0+l$ for each row, and a column *lies on* it if it holds their values. Lemma S3.1, whose proof holds with any $`a^{*}\ge A`$ in place of $A$, gives two bounds. Except with probability $`\varepsilon_{\Gamma}`$ over $\Gamma$, any $`a^{*}`$ or more columns that fit the same $R$ lie on one tuple. And at most $L$ tuples have $`a^{*}`$ columns lying on them.

**Lemma 1 (soundness and hiding).** Let $`a^{*}\ge A=2k_0+l`$ and $2^b>s$, and take $`\varepsilon_{\Gamma}`$ and $L$ at $`a^{*}`$. Let $\mathsf{ch}\ge 1$ be the number of $l$-sets within the cap, and $`p_{\mathrm{acc}}`$ the probability that a block is accepted. Then completeness and (Z1) hold for all challenges that the rounds can draw, and simulated views pass for every $rk$. Properties (CK) and (S) hold with

```math
\varepsilon_1=\varepsilon_{\Gamma}+L\Bigl(\frac{2^b(n+q'+6)}{q}\Bigr)^s,\qquad\varepsilon_2=\frac{2}{q},\qquad\varepsilon_3=\frac{1}{\mathsf{ch}}\binom{a^{*}-1}{l}+(1-p_{\mathrm{acc}})^{255}+\frac{1}{q}.
```

*Proof.* For a tuple, clear the denominators and put

```math
\Delta=\sum_p\frac{Z}{Z_p}(E_pB_p+C_p)+Z\Bigl(Q+\sum_{j>0}\Pi_{v_j}\Bigr)+ZT\sum_jY^j(cl_j+rk_j).
```

An honest table has $\Delta=0$. Conversely, let $\Delta=0$. All terms but the last have degree below that of $ZT$, so $cl_j=rk_j$. At a point of $D_p$ we have $E_p=X_p$ and $Z/Z_p\ne 0$, and all other terms vanish, so the gate there holds.

*Round 1.* As in Theorem S3.2, the challenge is bad if $\Gamma$ is, or if all the $r_i$ are roots of a nonzero $\Delta$ for one of the $L$ tuples. Here $\deg\Delta\le n+q'+6$.

*Round 2.* If $`a^{*}`$ or more columns fit $R$, then $R$ fixes the tuple on which they lie. Suppose that it is not a witness. The *true* parts are that tuple's parts at the hashed tail, so they are fixed before the challenges. If a bracket is nonzero, then T1 tests a nonzero polynomial of degree at most 2 in its weights, and passes with probability at most $2/q$. Otherwise take $i$ with $\Delta(r_i)\ne 0$. If all the parts $e$ are true there, then the true $v_j$ make the last bracket $\Delta(r_i)/Z(r_i)\ne 0$, so some $v_j$ is false. With any part false, the true $V$ passes T3 with probability at most $2/q$, as in Theorem S3.2.

*Round 3.* If $`a^{*}`$ columns fit $R$ and $V$, then $V$ is true. So passing T1 and T3 is the bad event of round 2, unless these columns interpolate to a witness. If fewer fit and the verifier accepts, then either $J$ lies among at most $`a^{*}-1`$ columns, or $\lambda$, which is independent of $J$, is orthogonal to a nonzero vector. An accepted candidate is uniform on the $\mathsf{ch}$ sets, and the default set is drawn with probability $`(1-p_{\mathrm{acc}})^{255}`$. An honest prover can answer the default set within the cap too. A co-path has as many nodes as there are subroots, less $l$, plus one for each open node above the leaves. At each height $t$, a set of $l$ columns has at least $\lceil l/2^t\rceil$ open nodes, and the default set has exactly that many. So no co-path is shorter, and $\mathsf{ch}\ge 1$ puts it within the cap.

*Hiding.* The traces of the $r_i$ are nonzero and distinct, so the $r_i$ have $8s$ distinct conjugates over $\mathbb{B}$, as in Theorem S3.2. No nonzero pad polynomial vanishes at all of them, so the pads of one index map one to one onto $\mathbb{K}^s$. Hence the parts $e$, and then the $v_j$ for $j>0$, are uniform in turn, and the brackets determine $v_0$ and the tail. Among the parts, $Q$ enters only $v_0$. Given the parts, the weights are fixed, and the argument of Theorem S3.2 covers $R$, $V$ and the columns. ∎

For the capped draw alone, the argument for round 3 shows that Theorem S3.2 holds with this $\varepsilon_3$, less its term $1/q$.

## What each change saves

[A script](../../code/signing/shorter-device-replies) computes the table below. A reply is the wire form, less the 112 bytes of $rk$, plus the three digests, whose 180 bytes stay on chain in every case. An error of 127 bits means $2^{-127}$. The proofs with no cap use S3's draw, which takes the columns from distinct subtrees of 16.

| Proof | Subroots, $l$, $k_0$, $\eta$, $s$, $`a^{*}`$, $\mathsf{cap}$ | Reply, bytes | Check: hash calls; products | Round errors, bits |
|-|-|-|-|-|
| The 30 kB proof | 64, 37, 32, 26, 4, 101, none | 30,478 | 351; 1 | 133.2, 125.4, 125.8 |
| Capped draw alone | 32, 35, 32, 26, 4, 99, 142 | 27,594 | 355; 1 | 139.7, 125.4, 125.9 |
| Quarters alone | 64, 37, 32, 26, 4, 101, none | 25,398 | 375; 256 | 133.2, 127, 125.5 |
| Both, with 64 subroots | 64, 29, 16, 23, 3, 64, 142 | 22,772 | 292; 192 | 134.5, 127, 126.0 |
| **Both: the 22 kB proof** | 32, 29, 16, 23, 3, 64, 129 | **21,940** | 306; 192 | 134.5, 127, 125.9 |

No round of the 22 kB proof has a larger error than the same round of the 30 kB proof. We take $b=3$ at $s=4$, and $b=2$ at $s=3$, where S3's three bits would give 131.5 in place of 134.5.

## Checking the proof inside a circuit

In the logged design, bodies do not go on chain. In its first stage, a *block proof* runs Check for the payments of a block. In its second stage, a *merge proof* can run Check first, in one of its *slots*. Either also tests $\varphi$, which says that the device's proof and the wallet's proof open the same $rk$.

A merge proof handles tests that are *hash-linear* (S2). With weights taken from the record, each condition must be (a) affine in the 16-bit symbols of hashed strings and hashes, (b) affine in their bits, or (c) as in (a), plus some of the merge proof's own *gates*, a fixed list of polynomials, applied to a vector of such forms. The 192 products look like an obstacle. But two gates already on the list compute inner products, with room for 256 terms between them.

**Lemma 2 (Check is hash-linear on the listed gates).** Let $s\le 4$, and take the list of gates in S2. Then Check and $\varphi$ are hash-linear, with one form on bits, one vector of their own, and a shape that does not depend on $J$. The only nonlinear gates used on that vector are 228 and 229.

*Proof.* All challenges are in the record, $J$ and $\lambda$ among them. The columns, $R$, the parts, the tail, $V$, $rk$ and the subroots lie at fixed positions of hashed strings, and an element of $\mathbb{K}$ is a fixed form in eight symbols.

*Paths.* The number, lengths and order of the strings are fixed. A step equates a hash with $1+\mathsf{c}$ times the left half of the next string plus $\mathsf{c}$ times its right half, where $\mathsf{c}$ is a bit of the column's number. The last step uses a sum over all the subroots, with weights 0 and 1. These conditions are of kind (a), even where columns share nodes. So are those on the fixed bytes, the digests and $\varphi$, as in Lemma S2.4.

*Tests.* The fit of $R$ and T3 are of kind (a), since $\Gamma$, the $z_i$, $c_0$ and the weights of the parts depend only on challenges. By $\zeta\sigma^j(y)=\sigma^j(\sigma^{-j}(\zeta)y)$, T1 reads $`\sum_{j<16}\sigma^j(\mathsf{Y}_j)=0`$ with forms $`\mathsf{Y}_j`$ of kind (a), which is one form on bits. Interpolation is linear, so T4′ is a form of kind (a) plus $`\sum g_{p,i,j}A_{p,i,j}`$, where

```math
A_{p,i,j}=\sum_{i'}\lambda_{i'}\sum w_{\mathrm{row}}^{p,i,j}\cdot\mathrm{row}(z_{i'}).
```

Each $`g_{p,i,j}`$ and $`A_{p,i,j}`$ is a form of kind (a).

*Products.* S2 arranges the vector in lanes of 64 entries, and uses a basis of $\mathbb{K}$ that we write $`\mathsf{b}_0,\ldots,\mathsf{b}_{127}`$. Gate $228+\mathsf{e}$ sums, over $`j<16`$ and $`\mathsf{u}<8`$, the products of entry $16\mathsf{e}+j$ of lane $\mathsf{u}$ with the same entry of lane $8+\mathsf{u}$, under weights $`\mathsf{b}_{8j}\mathsf{b}_{\mathsf{u}}`$. Put $`\mathsf{u}=s((p-1)\bmod 2)+i-1<8`$ and $\mathsf{e}=\lfloor(p-1)/2\rfloor$, which gives each $(p,i,j)$ its own pair of entries. Let that pair hold $`g_{p,i,j}`$ and $`A_{p,i,j}/(\mathsf{b}_{8j}\mathsf{b}_{\mathsf{u}})`$, and let all other entries be 0. Then gates 228 and 229 add up to $`\sum g_{p,i,j}A_{p,i,j}`$, so T4′ is of kind (c). ∎

### Merge proofs

A slot holds a vector for the wallet's proof already, and Lemma 2 calls for a second one. Lemma S2.4 also insists that all kinds of slot share one *layout*, and with it one table $U$ of linear weights. A slot is a grid of cells, 64 rows high. Each cell contains either a *bit row* of 1,640 bits or a *wide row*, in which 128 bit rows are packed into a vector over $\mathbb{K}$. At size $j$ the grid has $4j$ columns for $64j$ hash calls and two more for the bit rows of the first vector. It also has a final column in which the cell of that vector is the only one with weights. In an equation, the weights $\Gamma_{\mathrm{g}}$ on gates may depend on the slot's kind and records, but the weights $U$ on entries of rows may not. A *tie* equates an entry of a vector with a form.

A second vector with 128 bit rows of its own would add a hash call to every opened column of the four-slot proof, which at $j=31$ could then no longer check its own kind. So we build the vector from rows that the slot already has, those of its last 64 calls. The difficulty is that $U$ reads the ties in every kind of slot, even where these rows hold real calls. We give each tie a slack variable, and force the slack to zero only where the vector is in use.

**Lemma 3 (one layout).** Take a layout and a table $U$ that meet Lemma S2.4, in which 44 cells carry no weight and $U$ reads the second and third rows of a call only at entries 1,600 and above. Add 43 bit rows to each slot. Then one layout and one $U$ serve the old kinds, with unchanged room, and also a group with a 22 kB proof, if Check and $\varphi$ take at most $64(j-1)$ calls for the group's two proofs together. So under the other hypotheses of Lemma S2.4, the merge proof has (N) and is complete for the new kind as well.

*Proof.* Let $W$ be the wide row packed from the second and third rows of the last 64 calls. Put $W$ and the 43 new rows in the unused cells, so that the grid keeps its size. Gates 228 and 229 read 512 entries, the first 32 of each of 16 lanes, and all have numbers below 1,024. A new row holds twelve packs of 128 bits in its first 1,536 entries, so the new rows hold 512 *slack* elements $`\mathsf{s}_I\in\mathbb{K}`$. For each of the 512 entries $I$ we add the equation $`W_I+\mathsf{s}_I+f_I=0`$, in which $U$ reads the first two terms and $\Gamma_{\mathrm{g}}$ gives the form $f_I$. For each new row we add 13 equations on gates 72 to 143, which say that the 68 symbols and four packs of Bk are zero.

In the old kinds, let $\Gamma_{\mathrm{g}}$ be zero in all the new equations. A solution of the old equations extends by $`\mathsf{s}_I=W_I`$, and a solution of all the equations solves the old ones. So these kinds keep both halves of Theorem 3(i) of [the merging page](../recursion/merging-cutting-proofs.md).

In the new kind, give weight zero to the gates on the rows of the last 64 calls, and switch the new equations on. Those rows are then free below entry 1,600. The slot's *word*, the matrix that the merging page's extractor reads, packs the first row of each of these calls. That row holds no part of a body and is free data, like the input of any unused call. On bits, Bk is a bijection of the first 1,600 entries that fixes 0, and its symbols and packs cover all of them. So the slack is zero, and each $W_I$ equals the form $f_I$ that the proof of Lemma 2 assigns to it. Gates 228 and 229 on the cell of $W$ now give T4′. The form on bits for T1 takes the hints that T1 of the 30 kB proof uses, and the entries of the product gate are tied to 0. All other conditions are of kind (a). Conversely, passing bodies give $W$, and so the free rows. The rest is the proof of Lemma S2.4, since Theorem S2.3 holds for any layout on the grid. ∎

The hypotheses hold for the layout and equations in Parts 1 and 2 of [the Keccak instance](../recursion/merging-cutting-proofs-instance.md). There the last column has 63 unused cells, and $U$ reads only the round bits of a call's rows. [We compute](../../code/signing/shorter-device-replies/ledger.out) that the new rows add 12 bytes to a column of the four-slot proof and 6 to one of the one-slot proof, and no hash call at any size in use. So at a given size $j$ the merge proofs grow by 384 and 138 bytes, and still check their own kind.

With the 64 calls that $W$ occupies, the 22 kB proof takes the room of $306+64=370$ calls in its slot, against 351 for the 30 kB proof. This matters only for the largest wallet proofs, which serve a chain more than 20 years old. There a group makes $2{,}227-351+306=2{,}182$ calls. Lemma 3 allows 2,176 at $j=35$, the size that serves the 30 kB proof, and 2,240 at $j=36$, which we take. Against $j=35$ without the new rows, a column of the four-slot proof then grows by 76 bytes and one hash call, and its fourth message by 85 elements of $\mathbb{K}$. In all that proof grows by 3,792 bytes, and the one-slot proof by 1,194.

The capped draw alone needs new weights for the paths, but no second vector.

### Block proofs

Theorem S4.3 holds for any item type that meets its hypotheses (EQ) and (Bind), which say that the constraints express the tests and that their public inputs are hashed first. Check makes a fixed list of calls, which hash every part of the body, as (F1) and (F2) of S4 ask. So by Lemma 2, the last claim of Lemma S4.2 gives constraints for Check that meet (EQ). Their weights are functions of the challenges in the record, which gives (Bind). Where many payments share one sumcheck, the weights count as wires, and S4 allows products of depth at most 4. Any value computed from the challenges alone can be one public word. So T4′ has depth 3 even in its most compact form. A first product takes the opened columns to values on the cells, under words that join $`\lambda_{i'}`$ with the coefficients of interpolation. A second applies the weights $w^{p,i,j}$, and a third the tail $`g_{p,i,j}`$. The other tests have depth 1. These constraints do not force the body to be an unpacked wire form, and Lemma 1 does not need them to. A payment brings 45 fewer hash calls to the block proof, and 191 more products of values from the prover.

### The ledger

Theorems A (safety) and B (privacy, a sketch) of [the logged ledger](../systems/logged-ledger-theorems.md) cover a fixed family of proof types, which [its list of assumptions](../systems/logged-design-premises.md) names under "Proof types". They use the approval proof through completeness, (S), (Z1) and simulated views that pass for every $rk$, and through the two kinds of proof that check it. To add this type to the family, a running chain needs an upgrade, and the new circuit files need the same mechanical checks as the old. The rules in force between two upgrades, a *branch*, have one type of approval proof, so the upgrade changes it for every device. With two types on one branch, the chain would show which one a device uses, since validators need the type to run Derive.

With the errors of the table above in the formulas, and the block proof's error of $2^{-133}$, which S4 computes from the table of shapes and not from the item types, [none of the classical figures](../../code/signing/shorter-device-replies/ledger.out) for theft and privacy falls, whether the oracles are ideal or built from one-block hash calls as in S5. In the first stage, for example, theft from victims fixed in advance keeps 114.2 bits with ideal oracles, and 113.2 with oracles built from calls.

The fast simulator in Lemma 2 of [the bounds for many approvals](../systems/approval-count-bounds.md) carries over, with five PRF terms in place of four. Each node of a co-path is the root of a subtree of height at most 5 with no opened column. So five layers of replacements make it uniform, and leave only the calls that unpacking makes.

## Measurements

[Our implementation](../../code/signing/logged-device-reply) gives the 21,940 bytes and 306 hash calls computed above. On the emulated Cortex-M4, its prover alone [takes](../../code/signing/logged-device-reply/device/run.out) 168 million cycles in 45.6 kB of RAM, or 171 million in 35.3 kB.

We also [ran both proofs](../../code/signing/shorter-device-replies/run_chain.out) in the first stage of [the logged design's test chain](../../code/systems/logged-design). In these runs the group and approval proofs are real and the block proofs are ideal tokens, and the first stage has no merging. So they do not run or time a block or merge proof over the 22 kB proof. The payment has two inputs, two outputs and a 1.7 kB memo, and the wallet's proof is sized for a chain up to 20 years old. Here the device's figures include its tests of the payment and its stack and leave out the screen, interrupts and the surrounding software. The relay's times are for one core of a Xeon 8488C, with warm caches.

| On the test chain | 30 kB proof | 22 kB proof |
|-|-|-|
| Device, faster build: million cycles; RAM | 182; 45.2 kB | 177; 45.8 kB |
| Device, smaller build: million cycles; RAM | 187; 42.5 kB | 180; 35.5 kB |
| Sent by the device | 34.6 kB | 24.4 kB |
| Uploaded by the wallet | 189.4 kB | 180.9 kB |
| A relay's check of one reply | 0.23 ms | 0.27 ms |

The device gains most. It sends somewhat more than the reply, because it works in padded chunks and gives each column its own path. The test chain's wallet pads every reply further, to 48,000 bytes with either proof, which the table leaves out. The upload falls by only 4.5%, since most of it is the wallet's proof, and the on-chain bytes other than the block proof do not change.

Our device's running time leaks a little. To open the columns, it recomputes each subtree of 16 that $J$ touches, and to find $J$ it reads blocks until one is accepted. [The two counts](../../code/signing/shorter-device-replies/sizes.out) are independent, with 2.4 and 1.9 bits of entropy, and anyone can derive them from the digests on chain. So these counts give someone who times an approval at most 4.3 bits on average toward linking it to its payment. The number of nodes that the device hashes inside the touched subtrees depends on $J$ too, and the bound does not cover this finer dependence. The 30 kB proof always touches 37 subtrees, with one column in each. With either proof, the pauses between the chunks of a streamed reply can depend on $J$ as well, and the bound does not cover them.

With either proof, our firmware is not safe against faults. One that makes it reuse its randomness under new challenges can reveal the key, as [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) showed for deterministic lattice signatures. On the firmware for the 30 kB proof, the same flipped bit in both computations and a replay [gave the key](../../code/systems/logged-design/chain/device_faults.out) in 17 of 200 runs. The firmware also [signs three kinds of malicious request](../../code/systems/logged-design/chain/run_device.out) that the design's reference device refuses. Appendix B of [the logged design](../systems/logged-design.md) describes the faults and the requests.
