# The masked seal in detail: byte layouts, a fast decoder and rare stops

This page continues [our account of the *seal*](masked-wallet-aggregation.md), one hash-based proof that replaces the wallet proofs of a block and hides them. We call that the main page. Here we fix the seal's bytes and parameters, and supply three arguments that the main page relies on.

- *Decoding is fast.* The extractor has to correct many long Reed–Solomon rows. Among the columns that it uses, one small set holds the errors of every row. So it can locate that set once, in a random mix of the rows (Lemma S1).
- *A witness gives actual bytes.* The seal shows that its prover knows an accepting input to every hash call of a wallet proof's verifier. If that verifier's program passes a mechanical check, the wallet proof itself can be read off these inputs (Lemma S2).
- *The prover rarely starts again.* On a few challenges the masks might fail to hide the witness, so the prover stops and makes a new attempt. Uniform challenges cause this with probability below $2^{-87.3}$. Our bound for all stops together, $2^{-32.4}$, comes almost entirely from a cap on the prover's search for nonces (Section S6).

The notation is the main page's, and so are all steps, sections and results whose numbers have no S. In particular, a *word* is an element of the field $F$ with $q=2^{128}$ elements, and $B$ is the subfield with $2^{32}$. As on the main page, what we say about the prover and about the *circuit files*, the verifier's fixed data, enters the theorems as a hypothesis. [The prototype](../../code/shared/masked-seal/) follows the layouts of this page.

## S1. Fields, layout and orders

Prover and verifier must agree on the following choices. We write $i_3$ for bit 3 of an integer $i$, counting from 0 at the low end.

### Fields

We take $`F=\mathbb{F}_2[\mathsf{x}]/(\mathsf{x}^{128}+\mathsf{x}^7+\mathsf{x}^2+\mathsf{x}+1)`$, and store words little-endian. For $i>0$, the element $\beta_i$ of the Cantor basis is the root of $`\beta_i^2+\beta_i=\beta_{i-1}`$ whose bit 0 is zero. The basis of $B$ is $`\mathsf{e}_c=\beta_{c\bmod 8}\beta_8^{c_3}\beta_{16}^{c_4}`$.

### Positions

The witness consists of In lanes, the 64-bit parts of Keccak-f inputs and of hints, and many of them are redundant. Suppose that one equation copies an Out lane into an In lane, and a second copies the same Out lane into another. Their sum says that the two In lanes are equal, so only the earlier needs a position in the committed table.

To find such lanes, go through the halves of the lane constraints in order, and do two things with each.

1. If the half has one In lane and one Out lane, and is the first such use of that Out lane, remember it. If it is a later such use, add the remembered half to it, which cancels the Out lane.
2. If the half now has no Out lane, and one or two distinct In lanes, it *defines* the later lane as its constant plus the earlier lane, if there is one. This applies only when the later lane belongs to a call or a hint and is not yet defined.

### Layout

A bit of the witness has a slot $i=(a,i')$, a position $p=(u,p')$ and a number $`z<64`$ within its lane. The high parts $(a,u)$ choose a unit of the table. For $n=16$, $32$, $64$ and $n\ge 128$ slots, $p'$ has 10, 9, 8 and 8 bits, so $u$ takes $n_u=29$, $57$, $113$ and $113$ values. Counting the ring unit as number 0, unit $(a,u)$ is number $1+an_u+u$.

The low parts choose a bit within the unit. Let $h$ consist of the bits $p_5,p_6,\ldots$ of $p'$, followed by the bits $i_3,i_4,\ldots$ of $i'$, which makes $6+\delta$ bits in all. Then our bit is bit $c$ of an entry in row $\rho$, where

```math
c=(z_0,z_1,z_2,p_0,p_1),\qquad\rho=(z_3,z_4,z_5,p_2,p_3,p_4,h_0),
```

and the entry's place in the unit is $(i_0,i_1,i_2,h_1,h_2,\ldots)$.

The commitment is opened in three or four levels (Section S3), and $R$ is the number of times a level folds its table. The row length $k$ is the number of places used, rounded up to a multiple of $2^{\sum R}$, with the sum over the later levels. We put $\nu=\max(17,\lceil\log_2 k\rceil)$, and the number of columns $N$ is a multiple of $2^{\nu-4}$. An honest prover puts 0 in unused positions and places, and the verifier does not test them.

### Orders

Constraints are numbered with those on wires first, and lane constraints after them. Keccak's lane $(x,y)$ is number $x+5y$. In the inner product of a layer, term $`j<3`$ of Keccak's row $(y,z)$ is entry $192y+64j+z$. Its lone factor, $\Theta_1$, $\Theta_3$ or $\Theta_4$, goes into $\mathsf{A}$, and the weighted factor into $\mathsf{B}$. Every inner product takes its idle pad before the pads of its cross rounds.

The sumchecks bind their variables in these orders, where $m$ is the site.

| Step | Order |
| --- | --- |
| 2, stages | $`i_3,\ldots,i_{\bar{n}-1},i_2,i_1,i_0`$ |
| 3, split | $`m_0,\ldots,m_{10}`$ |
| 4, layers | $i_0,i_1,i_2$; $m_0,\ldots,m_3$; $`i_7,\ldots,i_{\bar{n}-1}`$; $`m_{6+d},\ldots,m_{10}`$; $m_4,m_5$; $i_6,i_3,i_4,i_5$ |
| 5, end batching | $`z_5,\ldots,z_0,p_{14},\ldots,p_0`$ |

Here $d=\max(0,7-\bar{n})$. A small format lacks some of the last four variables of step 4, and puts $`m_{6+j-\bar{n}}`$ for each $i_j$ with $j\ge\bar{n}$.

The draw of step 1 gives $r$, top bit first, and then $\vartheta$. A sample of level 0 is drawn as seven row coordinates, then $\nu$ place coordinates, of which two are overwritten, and then the eighth row coordinate. A later sample is drawn as $R$ row coordinates and then $\nu$ place coordinates. After a draw of samples the prover sends all the values, and then all the slopes. A fold sends its two words before its slopes. The seeds are drawn as all the $\xi$ and then all the $\xi'$.

A draw of $t$ points gives their $t$ challenges, then $\lceil t/2\rceil$ words that each hold two of the 64-bit numbers, the low half first, and then the challenges for the samples. At the last level it gives only the numbers.

Step 1 has 9 grinding bits, the challenge $\gamma$ of step 2 has 5, and the folds of the last level have 6. All other rounds have the numbers given on the main page.

## S2. Hash calls and bytes

Every hash call of the seal has the form $`G(\text{tag}\,\vert\,\mathrm{cv}\,\vert\,\text{data})`$. This is BLAKE2b-512 of an 8-byte tag, a 32-byte chaining value and 88 bytes of data, for which we take the personalization string `pq-proof-tower-G`. Numbers are little-endian, short data are filled with zeros, and a *digest* is the first 32 bytes of the output.

The tag says where in the seal a call belongs. Its first byte holds a *kind* in the low half and a *tree* number in the high half. Then come a *height*, a counter $j$ and the number of grinding bits, of one byte each, and an *index* of 4 bytes. Unused fields are zero. These fields are wide enough, since a seal [needs at most](../../code/recursion/masked-wallet-aggregation/prototype/formats.out) 4 trees, height 25, $j=105$ and 24 grinding bits. The tree over a level's columns has the number of that level, and the trees over the files and the list have number 0. The kinds are numbered as in Section 3 of [the page on short towers](short-proof-tower.md).

| Kind | Call | Chaining value | Data |
| --- | --- | --- | --- |
| 7, 6 | leaf of the tree over the circuit files (7), or over the list and its tail (6) | first 32 of the leaf's 96 bytes | the rest |
| 7, 6 | higher node of these trees | 0 | two digests |
| 8 | circuit digest | root of kind 7 | length (8 bytes) |
| 0 | session id | circuit digest | root of kind 6, $n_c$ (4 bytes), format (1 byte), number of tail entries (3 bytes), salt |
| 4 | piece $l$ of the $\ell$ in a column, at height $\ell-1-l$, with $j=1$ for the first piece and 0 for the others | session id, then the previous piece's digest | 88 bytes of the column |
| 5 | node of a tree over columns | 0 | two digests, zero past the tree's width |
| 1 | absorb words | state | four words |
| 9 | absorb a root | state | the root, and the tag of its node |
| 2 | draw challenges | state | up to three words, and a nonce in bytes 48 to 55 |

A tail that carries bounds has $\lceil n_c/16\rceil$ entries of them, just before its closing entry of ones. Their unused fields are hashed and not tested.

### The transcript

Calls of kinds 1, 9 and 2 are *transcript steps*, numbered from 0 in the index field. They form a chain that starts from the session id and passes on a digest, the *state*. The prover's words wait in a queue and are absorbed four at a time. Before a root is absorbed, any waiting words are filled up to four with zero words and absorbed. A draw takes the waiting words, at most three, into its own call.

A draw may need several calls, which differ only in $j$. Call $j=0$ gives the new state, one challenge in bytes 32 to 47, and the grinding bits, which are the low bits of the number that starts at byte 48. Each call with $j>0$ gives four more challenges.

After step 0 of the protocol, the transcript absorbs the constant words $0,\ldots,129$. This puts some 32 chained calls before the challenges of step 1. It is a heuristic precaution against attacks on Fiat–Shamir like that of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), in which the circuit being proved computes its own challenge (see Section 8 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md)). The extra calls make that computation deeper, a countermeasure that those authors suggest in their Section 5. None of our proofs uses these calls.

### The prover's own calls

The prover also calls $G$ to derive its keys $`\mathsf{k}_1`$ and $`\mathsf{k}_2`$ and its masks (Section 6). These calls use two further kinds. In kind 10, the pair (tree, height) is (0, 1) for $`\mathsf{k}_1`$, (0, 0) for $`\mathsf{k}_2`$, (1, 0) to (4, 0) for the masks, and (0, 2) for the basis draws of Section S6, which $j$ numbers. In kind 11, the witness digest $\mathrm{dg}$ runs one chain per slot in tree 0, under equal tags, and joins their digests by a chain in tree 1. Tree 2 serves for the digest of the prover's code.

The index field holds the number of the attempt for $`\mathsf{k}_1`$, and numbers the calls that make the masks. A column's pieces carry their level's tree number, and have the column's number as their index. So within an attempt, the tag of a key, of a mask or of a piece meets only one input. The proof of Theorem 7 uses this.

### The bytes of a seal

A seal consists of the salt, and then the words, roots and nonces in the order of the protocol. A nonce for $\mathsf{g}$ grinding bits has $\lfloor\mathsf{g}/8\rfloor+1$ bytes. If these are fewer than four and are all ones, then four more bytes hold the nonce, which must be at least that all-ones value. After a draw of points come the distinct opened columns, in rising order. Then come, height by height, the sibling digests that the verifier cannot compute.

An element of $B$ in a column is called a *symbol*, and has four bytes, numbered $`e<4`$. Bit $b$ of byte $e$ is its coefficient of $`\mathsf{e}_{8e+b}`$. At level 0, the symbol of row $\rho$ lies at bytes $32\lfloor\rho/8\rfloor+(\rho\bmod 8)+8e$, and the word of $\pi$ in the last 16. At a level with $R=4$, word $j$ is the sum over $`d<4`$ of $\mathsf{x}^d$ times the symbol at bytes $4j+d+64e$. At a level with $R=5$, words are stored plainly. Each of these readings is a bijection.

## S3. The levels

The seal comes in 19 sizes, or *formats*. They have 16, 32, 64, 128, 256, 384, 512, 640, 768, 1,024, 1,280, 1,536, 2,048, 2,560, 3,072, 4,096, 5,120, 6,144 and 8,192 slots, each slot holding a pair of wallet proofs. A format opens its commitment in three or four levels. A level folds its table $R$ times, down to one row, and checks that row against $t$ random columns. Every level but the last is *sampled*, meaning that out-of-domain samples single out at most one table near the oracle.

Here are a small format, and the one that a block of 910 payments would use. The *advice* is the set of numbers at which we evaluate the bounds of Section 4: $a,j,D$ at a sampled level, and $A,r_0$ at a last one.

| Slots | Level | $R$ | $N/1024$ | $k$ | $t$ | Grinding bits $\mathsf{g}+4$; $\mathsf{g}'$ | Advice |
| --: | --- | --: | --: | --: | --: | --- | --- |
| 32 | 0 | 8 | 1,280 | 17,920 | 36 | 17; 21 | 153,293; 172; 128 |
| | 1 | 4 | 512 | 1,120 | 26 | 16; 18 | 24,295; 171; 448 |
| | last | 4 | 256 | 70 | 10 | 8; 18 | 98; 9 |
| 1,024 | 0 | 8 | 6,144 | 466,944 | 59 | 18; 22 | 1,714,037; 405; 256 |
| | 1 | 4 | 2,048 | 29,184 | 37 | 16; 19 | 247,738; 688; 448 |
| | 2 | 4 | 896 | 1,824 | 25 | 17; 21 | 40,936; 137; 640 |
| | last | 4 | 224 | 114 | 11 | 8; 17 | 164; 14 |

[The full table](../../code/recursion/masked-wallet-aggregation-layouts/formats.md) has all 70 levels of the 19 formats. The remaining advice, $L$ and $u$, only bounds $\mathcal{J}$ and $\eta$. [A script](../../code/recursion/masked-wallet-aggregation/advice.py) finds the least values, and with them all 70 levels pass the test of Lemma 3.

To see where 132 bits come from, take the first line. Each of its eight folds has at most

```math
D+\Big(1+\Big\lfloor\frac{N-a}{j+1}\Big\rfloor\Big)+q\eta+2\le 128+6691+470+2<2^{12.84}
```

bad challenges among $2^{128}$. With 17 grinding bits, the error is just below $2^{-132}$. The extractor needs the folded row to fit $A=a+(R-1)j$ columns, and here $A/N=0.1179$. A row that fits fewer survives 36 random points with probability at most $2^{-111.04}$. With 21 grinding bits, that too is just below $2^{-132}$. [A script](../../code/recursion/masked-wallet-aggregation-layouts/figures.py) repeats the example.

The sampled levels work just above the Johnson bound $\sqrt{kN}$, with $A/\sqrt{kN}$ at most 1.027. At the last levels, which use [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), this ratio is only 0.02 to 0.07.

Grinding takes [about $2^{21}$ to $2^{25}$ hash calls](../../code/recursion/masked-wallet-aggregation/levels.py) per seal on average, depending on the format. Over 910 pairs of wallet proofs, the prototype [takes 11 µs](../../code/recursion/masked-wallet-aggregation/prototype/summary.out) of core time for each Keccak-f call proved. This is a median over runs after the first, and includes grinding and computing the witness.

### Under published coding bounds

Published bounds on Reed–Solomon codes give weaker guarantees than our 132 bits, for the same points and grinding. Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) gives the sampled levels [108 to 114 bits](../../code/recursion/masked-wallet-aggregation-layouts/figures.py) per round, if we do not pay for the *list* of tables that may be near an oracle.

The last level fares worse under that theorem, since its number of points was chosen for an agreement far below Johnson's. Paying for folds and lists, but ignoring the seeds, [we compute](../../code/recursion/masked-wallet-aggregation/cited_bounds.py) 76 to 79 bits for the weakest level of a format, or 84 at 8,192 slots. The same count gives 65 to 74 under Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), which builds on the proximity gaps that [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) proved. None of these counts has a factor for the number of rows, which Lemma 2 of [our page on coding bounds](../short-proofs/self-verifying-proof-coding.md) lets us drop. They all treat each level alone, and we have not proved that the levels compose under these bounds.

## S4. The fast decoder

At each level, the extractor of Theorem 2 holds a set of columns of which at most $e$ are wrong, and has to recover every row. The Berlekamp–Massey algorithm locates the errors of one row in about $2e^2$ products, and $e$ can reach 46,784. We would like to pay this once per level, instead of once per row.

A random linear combination of the rows is again a codeword with errors. It is right in every correct column, and almost surely wrong in every other. So its errors show which columns to discard, and the rest is interpolation.

**Lemma S1 (fast decoding).** Let $w$ rows of degree below $k$ fit the oracle $\mathsf{U}$ on all but $e$ points of a given set of more than $k+2e$ points. The algorithm below returns these rows or refuses, and it refuses with probability at most $e/q$ over its own randomness.

*Proof.* Take a set $Y$ of $k+2e$ of the points, leaving out 0, and a coset $\mathcal{W}$ of $`\omega(\{x<2^d\})`$ that contains it. Let $Z_Y$ and $Z$ be the vanishing polynomials of $Y$ and of $\mathcal{W}\setminus Y$. Their product is the vanishing polynomial of $\mathcal{W}$, whose derivative is 1. So on $Y$, the value $Z(x)$ is the inverse of the derivative of $Z_Y$, and Lagrange's formula gives the parity checks

```math
\sum_{x\in Y}f(x)Z(x)=0\qquad\text{whenever }\deg f<|Y|-1.
```

Mix the rows of $\mathsf{U}$ with uniform weights into one row $\mathsf{u}$, and compute the sums $`\sum_{x\in Y}\mathsf{u}(x)Z(x)x^i`$ for $`i<2e`$. By the parity checks, they depend only on the errors of $\mathsf{u}$. A single error at $x$, for instance, makes them a geometric sequence with ratio $x$. In general Berlekamp–Massey finds the set $Y'$ of these errors in $2e^2+O(e)$ products. This set holds only wrong columns, and misses each of them with probability $1/q$.

Now let $Z'$ be the vanishing polynomial of $\mathcal{W}\setminus(Y\setminus Y')$. For each row $`\mathsf{U}_i`$, the product $`Z'\mathsf{U}_i`$ is known on all of $\mathcal{W}$, since it is zero outside the columns that we kept. Interpolate it, and refuse unless its degree is below $k+\deg Z'$. Then divide by $Z'$, point by point, on a coset outside $\mathcal{W}$. If $Y'$ missed no wrong column, every row passes.

A row that passes is a codeword on $Y\setminus Y'$. There it differs from the true row in at most $e-|Y'|$ points, while the code has distance $2e-|Y'|+1$. So it is the true row. ∎

[We compute](../../code/recursion/masked-wallet-aggregation/summary.py) that the extractor has more than $k+2e$ points at all 70 levels. Apart from Berlekamp–Massey, the work consists of additive FFTs of length $|\mathcal{W}|$. Some coset of each size holds at least its share of the points, so [the extractor can take](../../code/recursion/masked-wallet-aggregation/extractor_cost.py) $|\mathcal{W}|\le 2^{24}$. At level 0 the 128 rows $`f_{\rho}`$ lie over $B$, as do the points, so we can decode four of them at once as the single row $`\sum_{d<4}\mathsf{x}^df_{4j+d}`$ over $F$.

The bound on refusals needs fresh weights. If they are fixed, a malicious prover can choose a wrong column whose errors cancel in the mix.

After a refusal, the extractor locates the errors row by row, on the same parity checks, and decodes once more without the columns found. Under the lemma's hypothesis this returns the rows whatever the weights, so refusals add no term to Theorem 3. On other inputs, which only a bad challenge can give, the extractor gives up at the second refusal.

## S5. From long forms to bytes

The extractor returns each wallet proof in *long form*: a value $\mathrm{In}$ for the inputs of all the verifier's Keccak-f calls and for its hints, which satisfies the constraints $`\mathsf{C}_P`$. A validator reads bytes. Bytes that pass always give a long form that passes, but the converse could fail.

Suppose that the validator writes a padding byte into the input of some call, and no constraint says so. Then a long form might pass with another value there, although no string of bytes leads to it. So we check, mechanically, that every bit of $\mathrm{In}$ either determines a bit of the proof, or is forced by the constraints to be what the validator would have computed.

### What a validator does

A validator reads a *record*, which consists of the public words and then the proof. We leave aside the *relay rule*, its extra test that nonces are the least possible. The validator first runs a list of *ops* from the circuit files. An op does one of four things.

- It writes into an In lane some bytes of the record, a constant, an XOR of lanes, or a bit field of a lane.
- It swaps two sets of four In lanes if a certain bit of an Out lane is 1, as when ordering siblings on a Merkle path.
- It makes a call.
- It compares a lane with eight bytes of the record, and refuses if they differ.

Next the validator evaluates the wires in order, and sets each hint along the way. A hint is a copy of an earlier wire, or its inverse, or its coordinates in the 128 products $`\mathsf{b}_kx_j`$ of 16 constants and 8 earlier wires, which must be a basis of $F$. Last, the validator runs $`\mathsf{C}_P`$.

### The mechanical check

Part (a) of the check concerns the order of the ops, part (b) the bits of the calls, and part (c) the hints.

**(a)** Each byte of the record is written into a lane once. Each call is made once, and all its In lanes are written, where a swap counts as a write and a lane starts at 0. Ops touch only lanes of calls, and wires and constraints read only lanes of calls and hints. Sort the In lanes into *classes*, putting together those joined by swaps, and sorting the others by call. The swaps of a class depend on at most two bits, and a comparison belongs to the one class that holds its bytes. Lanes that are compared or read from outside their class, and the lanes of a call that is being made, have already had their last write. An op that reads an Out lane, whether for a swap bit, an XOR, a bit field or a comparison, comes after the call that gives it.

**(b)** For each class and each value of its swap bits, run its ops symbolically, on affine forms in proof bits, public bits and bits of final lanes. This gives an equation "final bit = form" for each bit of the class, and 64 more for each comparison. Go through these equations in turn, and put the earlier definitions into each. One that still holds a proof bit *defines* that bit, and at each value of the swap bits every proof bit must be defined. Every other equation now holds only public bits and bits of final lanes, and must lie in the span of the constraints that are affine at these values.

**(c)** Each hint is set once, through identity maps, and is read only later. A hint $h$ made from the wire $w$ has the constraint $h+w=0$ if it is a copy, $1+hw=0$ if it is an inverse, and $`w+\sum_jx_j\sum_k\mathsf{b}_kh_{16j+k}=0`$ if it holds coordinates. In the last case the $`\mathsf{b}_k`$ are a basis of $\mathrm{GF}(2^{16})$, the constraints give $x_j=x_1^j$, and some wire that has an inverse among the hints would vanish if $x_1$ lay in $\mathrm{GF}(2^{64})$.

**Lemma S2 (long forms and bytes).** Let the program $P$ pass the mechanical check, and let $`\mathsf{C}_P(\mathsf{y},\mathrm{In})=1`$. Take the record that consists of $\mathsf{y}$ and the proof that (b) defines at the swap bits of $\mathrm{Out}$. Then the validator, without the relay rule, accepts this record and computes $\mathrm{In}$ from it. So passing records and passing long forms correspond one to one.

*Proof.* The defining equations of (b) form a triangular system, and hold by our choice of record. The others, with the definitions put in, follow from the constraints. So $\mathrm{In}$ equals the forms. Now induct on the ops. By (a), a read of an In lane from outside its class comes after the lane's last write, and a read of an Out lane comes after its call. So each finds a value of $\mathrm{In}$ or $\mathrm{Out}$, and inside a class the validator follows the symbolic run at the true swap bits. Hence a lane holds its value in $\mathrm{In}$ after its last write, the calls give $\mathrm{Out}$, and the comparisons pass.

Next induct on the wires. Since $x_1$ lies outside $\mathrm{GF}(2^{64})$, it has degree 8 over $\mathrm{GF}(2^{16})$, and the products $`\mathsf{b}_kx_j`$ are a basis. So each hint is the only solution of its constraint, and the validator computes that value. Finally, the record is read off $\mathrm{In}$ and $\mathrm{In}$ is computed from the record, which gives the correspondence. ∎

[Our checker](../../code/recursion/masked-wallet-aggregation-layouts/lemma-check/) accepts both wallet programs, $P_V$ and $P_S$, and refuses 24 faults planted in $P_V$. We trust it without a proof, and other circuit files need their own run. Of the $716\cdot 1600$ input bits of the calls of $P_V$, 628,848 define the bits of the 79 kB proof, and the rest are forced. For $P_S$, 634,352 of $717\cdot 1600$ bits do.

The check treats $\mathrm{Out}$ as free, so any function may stand for Keccak-f. It says nothing about completeness: a program that reads the record's words in the wrong order can pass it too, and yet refuse honest proofs.

## S6. Stops and hiding

The masks are uniform, but the challenges decide how they enter the messages. For example, the prover hides a folded row $\psi$ by passing on $g=(1+y_8)\psi+y_8\pi$, and if $y_8=0$ the mask $\pi$ drops out. Conditions (H1) to (H4) of Section 6 exclude all such accidents. Each says that some challenges avoid special values, or that some coefficients span a space. The prover tests each condition before it sends the message at risk.

### Where the prover tests

A failed test sets a flag, and the next write to the proof ends the attempt. The table includes three other causes of a stop, described below: a search for a basis, a test on unopened columns, and a cap on grinding.

| Test | Made before |
| --- | --- |
| (H4) with $t=0$; the $`\zeta_{\iota}^{*}`$, and the samples' place coordinates from the eleventh on, differ from 1 | the values of the samples |
| $\varpi\ne 0$ | each word $a$ |
| a basis was found | a layer's first word |
| the $\Omega(\rho,I)$ span $F$ | the words $\Xi$ |
| the rest of (H2), and (H3) | $e_0$ |
| $`y_8\notin\{0,1\}`$ | the second root |
| (H4), and the test on unopened columns | the columns of level 0 |
| the cap | each nonce |

Condition (H4) asks that each sample's eighth row coordinate $`\zeta_{\iota}^{*}`$ differ from 1. It also asks that masks $h$ over $B$ on the 1,024 low places can reach any values at the $t$ opened points and any values $h[\iota]$ at the 14 samples. On these places, $h[\iota]$ is an eq form in ten coordinates, times $`\prod(1+\zeta_{\iota,j})`$ over the higher place coordinates, which is why those must differ from 1 too. After tensoring with $F$, a $B$-linear map to $F$ becomes four conjugate linear forms. So the prover tests (H4) by computing the rank of these forms, together with those of the opened points.

The test on unopened columns confirms that each of their values is independent of all these forms. The prover projects the vector $(y_1,y_1^2,\ldots,y_1^{1024})$ onto the forms' kernel, reads the result as a polynomial, and checks that it has no root at an unopened point.

### Proof of Proposition 6

Proposition 6 bounds the probability of each cause of a stop, in all formats. At first we take the challenges to be uniform and independent, so that we may fix them in any order.

The main tool is that spans grow quickly. The eq values of some challenges span the same space as their monomials, so a further challenge $y$ turns the span $\mathcal{U}$ into $\mathcal{U}+y\mathcal{U}$. Lemma 3 of [our page on hiding](../zero-knowledge/masked-proof-hiding.md) gives three facts about this.

1. If $\mathcal{U}\subset F$ is an $`\mathbb{F}_2`$-space of dimension $e$ and $y$ is uniform, then $\mathcal{U}+y\mathcal{U}$ has dimension $2e$, except with probability $2^{2e-128}$.
2. The eq values of 5 challenges are linearly independent over $`\mathbb{F}_2`$, and those of 13 span $F$. Each claim fails with probability at most $2^{-95.9}$.
3. Take a $B$-space of multilinear polynomials over $B$ in 8 variables, of codimension at most 125. At a uniform point its values fill $F$, except with probability $29.01\cdot 2^{-96}$.

**(H1).** The 301 challenges of cross rounds must avoid 0, and $y_8$ must avoid 0 and 1. This fails with probability at most $303/q$.

**(H2).** On the first 256 ring places, the weights $\Omega(\rho,I)$ must span $F$ over $`\mathbb{F}_2`$, and the pairs $`(\Omega(\rho,I),\alpha'(I)\sigma_{\rho})`$ must span $F^2$, where $`\sigma_{\rho}=\mathrm{eq}(y_1\ldots y_7,\rho)`$. On these places

```math
\Omega(\rho,I)=\varkappa'\,\mathrm{eq}(b^{(1)},\rho)\,\mathrm{eq}(b^{(2)},I),
```

where $b^{(1)}$ and $b^{(2)}$ are $7+8$ distinct challenges from $(r^{(1)},b)$, and $\varkappa'$ is $\mu'$, times one factor $1+r_j$ if $\delta=1$. By fact 2, applied to 13 of these challenges, the weights span $F$ except with probability $2^{-95.9}$, provided that $\varkappa'\ne 0$.

The second coordinate of a pair gets its randomness from the ring switch. Folding gives $\alpha'(I)=\Gamma(\mathrm{eq}(b^{(2)},I))$, where

```math
\Gamma(x)=\sum_{j<32}\varsigma'_jx^{2^j},\qquad\varsigma'_j=\varsigma_j\,\varkappa^{\prime\,2^j}\prod_i\big(1+y_i+(b_i^{(1)})^{2^j}\big).
```

The factors that multiply the $\varsigma_j$, including $\varkappa'$, are all nonzero except with probability $226/q$. Then the coefficients of $\Gamma$ are uniform, given the other challenges.

Since $\Gamma$ is additive, one change of basis over $`\mathbb{F}_2`$ turns eq values into monomials in both coordinates of the pairs. The sixteen monomials in four challenges of $b^{(2)}$ are linearly independent except with probability $2^{-111.9}$, by fact 1. By Moore's determinant, $\Gamma$ then sends them to independent uniform words. The 32 monomials in $y_1,\ldots,y_5$ are linearly independent except with probability $2^{-95.9}$.

If the pairs fail to span, some nonzero form $\mathrm{Tr}(c_0x+c_1x')$ kills them all. A form with $c_1=0$ cannot, once the weights span $F$. For a form with $c_1\ne 0$, each of the 16 uniform words would have to meet 32 independent conditions, which has probability $2^{-16\cdot 32}$. There are only $2^{256}$ forms.

**(H3).** The $`\sigma_{\rho}`$ must span $F$ over $B$. Their span is that of the monomials in $y_1,\ldots,y_7$. A challenge enlarges a nonzero proper $B$-space unless it lies in the subfield with $2^{64}$ elements. Three enlargements are enough, so five of the seven challenges would have to fail. That has probability at most $21\cdot 2^{-320}$.

**(H4).** Fix a set $\mathcal{Y}$ of at most 70 points, which allows for the $t\le 69$ opened points and one more. By interpolation, masks on the low places reach all of $B^{\mathcal{Y}}$. We add the samples one at a time, and show that each can take any value while the earlier values stay zero.

The two coded coordinates of a sample divide the low places into four quarters. Their eq weights lie in $B$ and sum to 1, so some quarter has a nonzero weight. The vectors on that quarter that all earlier maps kill have codimension at most $70+4\cdot 13\le 125$. The sample's eight low coordinates are fresh, so fact 3 applies, and we pay $29.01\cdot 2^{-96}$ for each of the 14 samples. The coordinates that must differ from 1 cost another $182/q$.

The sum over (H1) to (H4) is below $`409\cdot 2^{-96}<2^{-87.3}`$.

**Unopened columns.** For each of the $N\le 2^{25}$ points $x$, repeat the argument for (H4) with $x$ added to the opened points. If it succeeds, the value at $x$ is a nonzero form on the kernel. So the value that the prover tests is a nonzero polynomial in $y_1$, of degree at most 1,024. The sum over all $x$ is at most $`N(406.2\cdot 2^{-96}+2^{-118})<2^{-62.3}`$.

**Basis.** For speed, the prover works in a special basis of $F$ in each layer. It takes the eight values $\mathrm{eq}(r,j)$ of three of the layer's challenges $r$, and seeks a space $\mathcal{U}$ of 16 bits such that the products $\mathrm{eq}(r,j)\mathcal{U}$ span $F$.

It first tries $\mathcal{U}=\mathrm{GF}(2^{16})$, for which each challenge must double the dimension. The first two do so except with probability $2^{-79}$. The third fails only if it is a ratio of two elements of a $\mathcal{U}$-space of dimension 4, and these ratios are at most a fraction $2^{-16}(1+2^{-15})$ of $F$.

If that fails, the prover tries $\mathcal{U}=B'+\theta B'$ with $B'=\mathrm{GF}(2^8)$. It draws $\theta$ up to nine times, from $G$ on the transcript's state under a tag of its own. The eq values span a $B'$-space of dimension 8 except with probability $2^{-71.9}$. Then $\theta$ fails only if it is a ratio of two elements of that space, a fraction of at most $1/255$. Over 24 layers this gives

```math
24\,(2^{-71.9}+2^{-15.9}\,255^{-9})<2^{-67.3}.
```

**Cap.** An attempt has a budget for grinding of

```math
3\sum_l\big(c_lN+2^{\mathsf{g}'}+(R+1)2^{\mathsf{g}+4}\big),
```

where the sum is over the levels, and $c_l$ is one more than the number of calls in a column. Each draw uses up its nonce plus 8. The budget is below $2^{30.1}$, so nonces fit in four bytes.

There are $d$ draws, between 768 and 1,037, and a stop needs their least nonces to add up to the budget less $8d$. Write that amount as $`x\,2^{\mathsf{g}_1}`$, where $`\mathsf{g}_1`$ is the largest number of grinding bits, and let $a$ draws have that many. The least nonce for $\mathsf{g}$ bits is dominated by an exponential variable of mean $2^{\mathsf{g}}$. We condition on the draws with fewer bits, and take the tail of a sum of $a$ exponentials. Averaging bounds the probability of a stop by

```math
e^{-x}\sum_{j<a}\frac{x^j}{j!}\ \prod\big(1-2^{\mathsf{g}-\mathsf{g}_1}\big)^{-1},
```

with the product over the draws with fewer bits. [We compute](../../code/recursion/masked-wallet-aggregation/hiding/stops.py) $2^{-32.47}$ at 32 slots, $2^{-36.3}$ at 128 and $2^{-44.6}$ at 3,072. In every other format it is below $2^{-60}$, and at 1,024 slots it is $2^{-67.0}$. With the other causes added, every format stays below $2^{-32.4}$.

**Four attempts.** The number of the attempt is in the tag of $`\mathsf{k}_1`$. So each of the four attempts at a seal has its own masks, digests and challenges, even if they share the system's random bytes $o$. With independent challenges, and since $4\cdot 32.4>129$, four attempts all stop with probability below $2^{-129}$.

**Challenges from a random $G$.** The real challenges are values of $G$, which a quantum adversary may have queried beforehand. We redraw those values, one set of calls at a time. Lemma S3 below allows this, because their inputs are unpredictable.

Let $o$ be uniform and fresh, and start after hop (1) in the proof of Theorem 7, which redraws the masks and the digests of the columns at a cost of at most $\varepsilon_h$. The first sets are the at most 25 calls on one path to the first root. Then we follow the transcript, which has [at most 1,282 steps](../../code/recursion/masked-wallet-aggregation-layouts/figures.py). The set of a step is its call, or for a draw its whole *line*, meaning its calls over all nonces and all $j$. A layer's basis draws join the set of the step whose state they hold. In game $i$, the first $i$ sets of every attempt have fresh answers, which the algorithm of Lemma S3 draws itself and keeps in a list that overrides $G$.

Games $i-1$ and $i$ differ in one set for each attempt. Every input in that set holds a digest or state $\mathsf{s}$, which is 32 bytes of an earlier fresh answer. The rest of the input depends only on other bytes of the fresh answers, and on calls to $G$ that do not hold $\mathsf{s}$. So the algorithm can make those draws and calls first, and then take $\mathsf{s}$ as the lemma's sample. Given the history at that moment, any point lies in the set with probability at most $\mathsf{p}=2^{-256}$. In the last game all challenges are uniform, and the games cost at most $1340\sqrt{2mQ_0\mathsf{p}}$ together. For $m=2^{31}$ attempts and $Q_0=2^{64}$ queries and calls in all, this is [below $2^{-69}$](../../code/recursion/masked-wallet-aggregation/hiding/bounds.py), and with $2^{128}$ of each it is below $2^{-37}$. At either budget this term, and not $2^{-129}$, sets our bound on giving up. ∎

If the adversary chooses $o$, as in Theorem 7(d), add the terms given there. The bounds then cover new attempts only, since an attempt with the same number, secret, $o$ and arguments repeats its stop. So this adversary can make our prover give up, by finding four stops one at a time and replaying the earlier ones. At 32 slots, we estimate that this takes $(1+2+3+4)\cdot 2^{32.4}$ attempts, or about $2^{36}$.

### Redrawing a set of points

Theorem 7 and the last part of Proposition 6 replace values of $G$ by fresh draws, kept in a list that overrides $G$. A classical adversary notices only if it has already queried one of the points. Lemma 13 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md) gives a quantum bound for one point at a time, but we redraw whole sets, such as a line. A random set has *mass* $\mathsf{m}$ if it holds each point with probability at most $\mathsf{m}$. The bound depends on the mass alone, however large the set.

**Lemma S3 (redrawing sets).** An algorithm has quantum access to a uniform function $G$. Up to $m$ times it names a distribution, fixed by its classical history, and receives a sample that includes a set of mass $\mathsf{m}$. In the first world nothing else happens, and in the second $G$ is drawn afresh on that set. With $Q_0$ queries before the last sample and any number after it, the two worlds are within trace distance $\sqrt{2mQ_0\mathsf{m}}$.

*Proof.* Purify $G$, so that each point has a register that starts in the uniform state, and all steps are isometries. The $r$-th redraw swaps the registers of its set with new uniform ones. Projecting the new registers onto the uniform state turns this swap into $\Pi_r$, the projector onto the uniform state at all points of the set. So the two worlds have overlap $\langle\psi\vert\psi'\rangle$, where $\psi$ is the final state of the first world, and $\psi'$ is the same with the $\Pi_r$ put in. If $\psi_r$ and $`\psi'_r`$ are the states just before $\Pi_r$, then

```math
1-\langle\psi\vert\psi'\rangle=\sum_r\langle\psi_r\vert 1-\Pi_r\vert\psi'_r\rangle.
```

Split both states according to which registers are orthogonal to the uniform state. A query touches one register, so there are at most $Q_0$ of these. The sample depends only on the history, so its set meets them with probability at most $Q_0\mathsf{m}$. This bounds the squared norm that $1-\Pi_r$ leaves of either state. So the sum is at most $mQ_0\mathsf{m}$ in absolute value, and the trace distance is at most $\sqrt{2mQ_0\mathsf{m}}$. ∎

### Details for Theorem 7

**The order of calls.** The adversary waits while an attempt runs, so we may reorder the attempt's calls. We put the session id and $\mathrm{dg}$ first, and the nodes of a tree after its columns. The prover hashes the neighbors of opened columns a second time, and we answer such repeated calls from memory, which changes nothing. The provers' remaining calls have different tags from the redrawn ones, so they never meet an answer that hop (2) drops.

**The simulator.** After $y_7$ the queue is empty, and the $2+14$ words that follow fill exactly four calls. So the draw of $y_8$ absorbs no word. The simulator writes its answer on the line of that draw, and drops any older writes there. It writes nothing if the least passing nonce lies past the cap, which the earlier draws fix. If its chosen challenge $y^\circ$ is 0 or 1, the attempt will stop, and it computes its correction to $e_2$ for any other value.

**Repeated randomness.** In part (d) the adversary may repeat an attempt with the same number, secret, system bytes $o$ and arguments, and the simulator is told which attempts repeat. For the other attempts it draws $o$ itself: it runs on one fixed $W$, so under the adversary's $o$ two different witnesses would get the same masks. We answer repeats by replaying, and make this change before hop (1), while $G$ and the provers' two tables are still fixed. It requires an attempt to be a function of its arguments and $`\mathsf{k}_2`$, which [the prototype's tests](../../code/recursion/masked-wallet-aggregation/prototype/tests.out) try by repeating a run on one, two and three threads. Two of the $u$ secrets are equal with probability at most $u^2\mathsf{p}$. Two keys $`\mathsf{k}_1`$ derived from different inputs share the 56 bytes that are used with probability at most $m^2\mathsf{p}'$. Both lie inside the theorem's terms in $c$, since $c$ counts the provers' calls.

The term $\mathsf{col}$ is the probability that one pair of secret and $o$ meets two different arguments with the same session id and $\mathrm{dg}$. One way for this to happen is a collision of $G$. That has probability about $c^2\mathsf{p}$ classically, and about $40e^2Q_0^3\mathsf{p}$ for a quantum adversary, by Theorem 5.29 of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305). The quantum bound [reaches 1](../../code/recursion/masked-wallet-aggregation/hiding/bounds.py) at about $Q_0=2^{82.6}$.

The other way is for two inputs of Keccak-f to share the four Out lanes that $\mathrm{dg}$ reads. The constraints [force](../../code/recursion/masked-wallet-aggregation-layouts/lemma-check/) byte 167 of each input to be 0x9f and its capacity to be 0, so this is a collision of SHAKE128 at 256 bits. Our model treats SHAKE128 as ordinary code, so we have to assume that it resists collisions. The collision finder runs the game up to the last attempt, so we take the assumption for finders with quantum access to a random $G$. A finder that supplied $G$ itself, by the random polynomial in K6 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md#k6-reductions), would pay about $4Q_0^2$ multiplications. At $Q_0=2^{64}$ that is $2^{130}$, more than the $2^{128}$ calls of a birthday search.

The secret guards against a failure of the source of $o$, so the caller, who hands it in, must take it from somewhere else. Nothing in the prover tests this. The digest of the prover's code covers its own code, but not the libraries that it links.

### Small models

We tested the arguments on two small models, which draw their challenges at random instead of hashing, and end with the folds of level 0.

[The model for soundness](../../code/recursion/masked-wallet-aggregation/toy_protocol.py) works over $\mathrm{GF}(256)$. A greedy cheater passes 837 of 3,000 runs, a rate of 0.279 with sampling error 0.008, against our bound of 0.278. Of seven altered protocols, five let it through and one fails honest provers. The seventh omits the check on $\varpi$, and cannot be told from the true protocol at this size.

[The model for hiding](../../code/recursion/masked-wallet-aggregation/hiding/toy.py) works over $\mathrm{GF}(2^{16})$. Given the words $a$, the verifier's view is affine in the remaining masks, so we can compare distributions exactly. At the challenges tried, two witnesses give the same distribution. All twelve altered versions leak, seven by omitting masks and five by going on where the prover would stop.
