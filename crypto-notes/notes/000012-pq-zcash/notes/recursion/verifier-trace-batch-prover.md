# Proving hash calls 1,024 at a time, for cheaper merging

In [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, each wallet proves its own payment, and these *wallet proofs* are then merged into one. Curve commitments let Tachyon fold proofs together. With hash-based proofs, the plain way to [merge](../../07-recursion.md) is to run the verifier of every wallet proof and prove that it accepted. Take the wallet proofs of our [BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md), which we call the *base system*. Verifying one takes 1,143 to 1,646 BLAKE3 compressions, or *hash calls*. So a *merge proof* for a hundred wallets has to cover more than a hundred thousand calls.

All those calls are copies of one circuit. How cheap can a call become when so many are proved together? Here we build a *wide* prover, which treats the same gate in 1,024 copies as one polynomial, and we prove its argument knowledge sound. Counting the work of computing the trace, [our prototype](../../code/recursion/verifier-trace-batch-prover) takes under 5 µs per call, and merges a large batch of wallet proofs six to seven times faster than the base system's prover does, partly through processor instructions that the latter does not use. The price is a proof of about 2 MB, which grows with the batch, and which the base system cannot afford to verify in one of its own proofs.

## The idea

Apart from exclusive-ors and rotations, which are linear, a compression is 336 additions of 32-bit words, or about 11,000 gates of the form $ab=c$ on bits. A sumcheck proves that all of them hold. In each round it replaces one bit of the gate's index by a random challenge, which halves the prover's tables. But the first challenge also turns the entries of those tables from bits into 192-bit field elements. So the prover wants that challenge to shrink the tables as far as possible. This is the purpose of [Gruen](https://eprint.iacr.org/2024/108)'s *univariate skip*, which replaces several rounds by one round on a polynomial of higher degree. The base system skips six rounds in this way, and so does [Flock](https://eprint.iacr.org/2026/1329). We make one round do the work of ten.

**Four gates fit in a byte.** Start with two gates. Pack two bits into the line through them, $\phi(a)=a_0(1+X)+a_1X$, which has the value $a_0$ at 0 and $a_1$ at 1. The product $\phi(a)\phi(b)$ is a quadratic, three bits long, and its values at 0 and 1 are $a_0b_0$ and $a_1b_1$. One multiplication has done the work of two gates, and each result can be read off linearly. [Cascudo, Cramer, Xing and Yuan](https://eprint.iacr.org/2018/429) call such a packing a *reverse multiplication-friendly embedding*. Ours packs four bits into a byte, taken as an element of GF(256).

**256 bytes fit in a polynomial.** The same authors show how to stack one packing on another. Take one gate in 1,024 copies of the circuit. Its inputs $a$ fill 256 bytes, which we interpolate as the values of a polynomial on the 256 points of GF(256). With $b$ and $c$ treated alike, $ab+c$ is a single polynomial of degree at most 510 that holds the errors of all 1,024 gates. It is 511 bytes long, or four bits per gate. One of the four is the error itself, which an honest prover knows to be zero. So the prover computes three bits per gate, in byte arithmetic, and takes a weighted sum of the results over the circuit (Lemma 13). The verifier answers with a random point $z$. Evaluating at $z$ makes the tables 1,024 times shorter, and an ordinary sumcheck takes over. We call this the *embedded round*.

**Only bits are committed.** Committing to the bytes would double the data, and would call for a test that each byte really packs four bits. We use the embedding for the check alone, as [Delpech de Saint Guilhem, Orsini and Tanguy](https://eprint.iacr.org/2021/215) propose for Limbo. The prover lays out the *trace*, the bits of all the calls, as a matrix in which the 1,024 copies lie in different rows. It encodes each row and commits to the columns. Packing and then evaluating at $z$ is a linear combination of rows, so the verifier can apply it to any column that it opens. One challenge thus shrinks both the sumcheck and the committed matrix by a factor of 1,024.

This is also why the proof is large. An opened column has 16 bits from every row. For $2^{17}$ calls there are 4,096 rows, so a column takes 8 kB, and the verifier opens more than 200 columns.

## What we prove

The protocol is an interactive oracle proof (IOP), in which the verifier reads the prover's long messages at only a few random positions. It proves $2^{\nu}$ compressions, wired to each other and to arithmetic constraints. Theorem 1 bounds the probability that any one challenge rescues a prover who has no witness. For our parameters at $\nu=14$, 16 and 17, this *round error* is at most $2^{-128}$, and an honest proof is rejected with probability below $2^{-183}$ (Lemma 11).

Theorem 2 covers the noninteractive proof, made with Merkle trees and Fiat–Shamir. The proof marks its own hash calls by their counters, which keeps them apart from the calls that it is about. On the marked calls only, the theorem models BLAKE3's compression function as a random oracle, with keys of the attacker's choice. A witness can then be extracted from the attacker's queries without rewinding, even if the attacker chooses the circuit. At a round error of $2^{-128}$, our bound on the probability that extraction fails reaches 1 at $2^{127.5}$ classical queries, or $2^{62.3}$ quantum ones.

Merges form a tree, and we call a height in that tree a *tier*. The theorem covers one tier at a time, because the tier above computes the same hash calls in a circuit, and a circuit cannot compute a random oracle. As usual in recursion, the step from one tier to the next rests on the random-oracle heuristic, and we prove no bound for a whole tree. A heuristic union bound over $N$ wallet proofs costs $\log_2N$ bits (Section H), so we also give parameters with a round error of $2^{-148}$.

## What it costs

Our *baseline* is the base system's prover on the same merge circuit, with its parameters and batch size chosen for this work. Before either prover can start, a *witness phase* runs the wallet proofs' verifiers to get the trace. The wallet proofs are for a demonstration circuit in two sizes. Each entry below gives the wide prover first and the baseline second, and times are in milliseconds per wallet proof.

| Calls that a wallet proves; round error | 831; $2^{-128}$ | 1,983; $2^{-128}$ | 1,983; $2^{-148}$ |
| --- | --- | --- | --- |
| Wallet proofs per merge | 112 / 56 | 88 / 44 | 72 / 36 |
| Size of the merge proof, MB | 2.10 / 0.32 | 2.10 / 0.32 | 2.28 / 0.33 |
| First tier, proving alone | 4.0 / 34 | 5.2 / 44 | 6.4 / 50 |
| First tier, with the witness phase added | 5.0 / 35 | 6.7 / 45 | 8.0 / 51 |
| Whole tree, estimated for the wide prover | 7.8–8.2 / 39–43 | 10.6–11.1 / 52–56 | 14.2–15.0 / 59–64 |

The times are medians on one core of an Intel Xeon Platinum 8488C, over passes that differ by up to 12% (Section J). The wide prover uses the processor's GFNI and vector carry-less multiplication instructions. The baseline uses only the second, and only in its encoder, so some of the gain comes from the instructions. At the first tier both sides are charged for the same tuned implementation of the witness phase, timed separately. For a whole tree, the low end of the baseline's range uses that implementation, and the high end uses the base system's own, which is slower. Both sides must also check each wallet proof as it arrives. In the three columns this takes 2.1, 2.8 and 3.0 ms with the base system's verifier, or 0.6, 1.0 and 1.0 ms with the tuned code.

So the gain is about eight times for proving alone, and six to seven times once the witness phase is added. For a whole tree at $2^{-128}$, with the tuned witness phase on both sides, we estimate 4.6 to 5.0 times from the unrounded times (Section K). It comes at about three times the bytes and verifier calls per wallet proof, and it needs a large batch: with 14 wallet proofs, proving alone gains 3.8 times. The wide prover uses about 1 GB of memory. Its proof verifies in 11 to 19 ms, and the check of one accumulated claim (Section H) adds under 2 ms.

The published batch provers of Section J fall between our two provers. On other machines, and mostly for independent calls at 100 bits, they take 12 to 16 µs per call and core on large batches, against about 30 for the baseline and under 5 for the wide prover.

## Where it stops

A wide proof comes to 19 to 32 kB per wallet proof, so it needs further proofs above it to bring it down to size. The theorems and measurements here are for the first tier, and Section K sketches a circuit that verifies wide proofs. Verifying the 2.10 MB proof takes about 33,100 calls. With more *grinding*, a small proof of work by the prover, the verifier can open fewer columns and takes 32,600. The estimates for a tree at $2^{-128}$ pay for that grinding, and assume that four such verifiers fit in one proof of $2^{17}$ calls. After overhead, that leaves fewer than 120 calls to spare for each, before the sketch's own additions.

At the top of the tree, the wide proof has to be brought down to one that the base system can verify. How best to do that is open, and the estimates leave it out. In a small batch the wide prover saves about 24 ms per wallet proof, so each core-second spent on that step takes about 41 wallet proofs to win back.

Our merge circuit takes wallet proofs of one size, and does none of the ledger's work on sets or balances. It has no way to move a proof to a newer state of the ledger, undo a merge or rerandomize. Wide proofs are not zero knowledge, so privacy rests on the wallet proofs.

[A variant](../short-proofs/wide-aggregation-level.md) holds on to the embedded round but goes back to the base system's commitment. It has smaller proofs and an ordinary circuit for its verifier, which lets it run from the first merge to a final proof. The variant comes with a soundness theorem of its own. Up to the root of a tree it comes in at about 10 ms per wallet proof, though that figure is for wallet proofs other than those in the table.

## A. Definitions

**Fields.** The circuit computes on 64-bit words, which are the elements of $`K=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$. Challenges come from $F=K[\Upsilon]/(\Upsilon^3+\Upsilon+1)$, which is a field because $\gcd(3,64)=1$. It has $q=2^{192}$ elements.

**Tables.** Put $\mathrm{eq}(r,z)=\prod_b(1+r_b+z_b)$, where an integer argument stands for its binary digits, lowest first. On bits this is 1 if $r=z$ and 0 otherwise. A tilde marks the multilinear extension of a table, $\tilde{f}(r)=\sum_z\mathrm{eq}(r,z)f[z]$, which may also be taken in only some of the variables. To *fold* a table at $r$ in one variable is to replace its two halves $f',f''$ by $(1+r)f'+rf''$. We write $\langle\cdot,\cdot\rangle$ for the inner product and $\circ$ for the entrywise product.

**Points.** We evaluate polynomials on nested subspaces of $K$, two of which are subfields. Let $s_0(Z)=Z$ and $`s_{i+1}=s_i^2+s_i`$. Then $s_i$ is additive of degree $2^i$, has derivative 1, and satisfies $`s_i(s_j(Z))=s_{i+j}(Z)`$. When $i$ is a power of two, $s_i=Z^{2^i}+Z$, because $\binom{i}{k}$ is even for $`0<k<i`$. In particular $`s_{64}`$ vanishes on $K$, so $s_1$ is a nilpotent linear map on $K$, with kernel $`\mathbb{F}_2`$. Hence $K$ has an $`\mathbb{F}_2`$-basis $\omega_1=1,\omega_2,\omega_4,\ldots$ with $`s_1(\omega_{2^i})=\omega_{2^{i-1}}`$.

Number the points of $K$ as $`\omega_x=\sum_ix_i\omega_{2^i}`$, where the $x_i$ are the binary digits of $x$. The roots of $s_i$ are then the first $2^i$ points. So $`\mathbb{G}=\{\omega_x:x<2^8\}`$ is the field with 256 elements, our bytes, and $`\mathbb{H}=\{\omega_x:x<2^{16}\}`$ is the field with $2^{16}$. Used as an index, $d=\omega_x\in\mathbb{G}$ stands for $x$. The field trace $`\mathrm{Tr}(u)=\sum_{j<8}u^{2^j}`$ maps $\mathbb{G}$ to $`\mathbb{F}_2`$, and its eight terms are the *conjugates* of $u$.

**Two bases of polynomials.** The Lagrange polynomial of $d\in\mathbb{G}$ is $`\mathcal{L}_d(Z)=s_8(Z)/(Z+d)`$, since $`s'_8=1`$. The $`\mathcal{L}_d`$ are a basis of the polynomials of degree at most 255, and they sum to 1.

For Reed–Solomon encoding we use $\chi_p=\prod_bs_b^{p_b}$, over the binary digits $p_b$ of $p$. This polynomial is monic of degree $p$, with coefficients in $`\mathbb{F}_2`$. A vector $f$ stands for the polynomial $\hat{f}=\sum_pf[p]\chi_p$, and its encoding is $`\mathrm{Enc}_n(f)=(\hat{f}(\omega_x))_{x<n}`$. Over any field of characteristic 2, the map $f\mapsto\hat{f}$ is a bijection from the vectors that vanish at $p>D$ onto the polynomials of degree at most $D$. Put $\mathrm{ten}(Z)[p]=\chi_p(Z)$. Then an evaluation is an inner product, $\hat{f}(Z)=\langle f,\mathrm{ten}(Z)\rangle$, which a sumcheck can prove.

**Round-by-round knowledge soundness.** This property says that a prover without a witness is accepted only if some challenge falls into a small set, fixed before that challenge is drawn. Formally, a public-coin IOP for a relation has errors $(\varepsilon_i)$ if there are sets $`\mathrm{Bad}_i(\mathrm{tr})`$ and an efficient deterministic extractor $\mathcal{E}$ with two properties.

- For each prefix $\mathrm{tr}$ that ends with the $i$-th prover message, $`\mathrm{Bad}_i(\mathrm{tr})`$ has density at most $\varepsilon_i$ in the $i$-th challenge space. A prefix includes the circuit, the statement and the full oracles.
- For every accepted transcript in which no challenge lies in its set, $\mathcal{E}(\text{transcript})$ is a valid witness.

[Canetti et al.](https://eprint.iacr.org/2018/1004) introduced round-by-round soundness. Our extractor sees the whole transcript, so that it can correct erasures instead of decoding lists, a strategy due to [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753).

**The knowledge soundness game.** For the noninteractive proof, we fix a finite list of numbered parameter sets, or *shapes*, and a tier $\mathsf{T}$. Then the random oracle $\mathcal{H}$ is drawn. An adversary makes $q_A$ queries to $\mathcal{H}$ and outputs triples (description, statement, proof). A description lists circuits (Section B), so the adversary may choose circuits adaptively. It wins if the verifier $V$ accepts a triple of tier $\mathsf{T}$ for which the extractor returns no valid witness of the circuit that the description and statement name.

The game has no honest proofs. To cover an adversary that sees honest proofs of tier $\mathsf{T}$, count their provers as part of it. Their queries then join $q_A$, about $2^{23}$ for each proof of our main shape (Section I), and the extractor reads them too.

The extractor must be efficient. Classically, it reads the log of the adversary's and $V$'s queries. Quantum queries cannot be logged, but [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* simulates a random oracle while keeping a database of them in superposition. In the quantum game the extractor simulates $\mathcal{H}$ in this way. After $V$ has run, it makes $V$'s calls a second time and then measures the database.

## B. The construction

### The trace and the relation

The relation has two layers. Many copies of one Boolean circuit compute the hash calls, and an arithmetic circuit over $F$ wires their inputs and outputs together and does the rest of a verifier's work. A *shape* sets the size of both. It fixes integers $\upsilon\ge 0$ and $\kappa\ge 0$ with $\tau=\upsilon+\kappa\ge 1$, an integer $n_w\ge 3$, and the parameters of the commitment, which we give below. Put $\nu=\tau+12$.

**Blocks.** The trace has $2^{\nu}$ *blocks*, each of which holds one call. A block has the index $(i,d,e)$, where $`i<4`$ is its place in a byte and $d\in\mathbb{G}$ is its interpolation point. So the 1,024 blocks that share a value of $e$ are packed together. The index $`e=(e_{\mathrm{lo}},e_{\mathrm{hi}},e_{\mathrm{in}})`$ has parts of $\kappa$, $\upsilon$ and 2 bits, and its first $\tau$ bits are the *tile variables*.

A block consists of 104 *slots* of 128 bits. Its bit positions are $y=(\sigma,\varpi)$, with slot $`\sigma<104`$ and $`\varpi<128`$. A witness is a table of bits $u(i,d,e,y)$.

**Gates.** The gates of a block are $g=(\mathsf{g},\iota,\varpi)$, with group $`\mathsf{g}<16`$, $`\iota<8`$ and $`\varpi<128`$. A gate is *active* if $`\iota<6`$ and $`\mathsf{g}<15`$, or if $`\iota<2`$. The two inputs and the output of each gate are affine functions of the block's bits. They are given by fixed matrices $\mathsf{A},\mathsf{B},\mathsf{C}$ (gates by positions) and vectors $`\mathsf{a}_0,\mathsf{b}_0,\mathsf{c}_0`$ over $`\mathbb{F}_2`$, all of which vanish on inactive gates.

**Wiring.** The arithmetic circuit sees only the last 20 slots of each block, as 64-bit *wired words*

```math
W[i,d,e,\sigma',\varsigma]=\sum_{b<64}X^bu(i,d,e,(84+\sigma',64\varsigma+b)),\qquad\sigma'<20,\quad\varsigma<2.
```

We put $W=0$ for $`20\le\sigma'<32`$, so that $W$ is a table in $\nu+6$ variables.

A *circuit* fixes $F$-linear maps from $W$ to four tables $a,b,c,\mathsf{L}\in F^{2^{n_w}}$, which have one entry per *constraint*. An ordinary constraint states a product. The circuit also fixes a set of *dot groups*, each of which states an inner product of length eight. A dot group is an aligned run of eight constraints $(i',\xi')$, $`i'<8`$, in which $c(i',\xi')$ is the zero map for $i'>0$. Last, the circuit names eight wired words $W_j^{\mathrm{pub}}$ as public.

The witness is *valid* for the statement $`\mathsf{x}=(\mathsf{x}_0=1,\mathsf{x}_1,\ldots,\mathsf{x}_7)\in K^8`$ if four conditions hold.

- **(bits)** $`(\mathsf{A}u+\mathsf{a}_0)\circ(\mathsf{B}u+\mathsf{b}_0)=\mathsf{C}u+\mathsf{c}_0`$ in every block.
- **(rows)** $\mathrm{err}=0$. Here $\mathrm{err}=ab+c$ on constraints outside dot groups, and $`\mathrm{err}(i'',\xi')=c(0,\xi')+\sum_{i'}(ab)(i',\xi')`$ on all eight constraints of a dot group.
- **(linear)** $\mathsf{L}=0$.
- **(public)** $`W_j^{\mathrm{pub}}=\mathsf{x}_j`$ for $`j<8`$.

The wiring is homogeneous, and takes its constants from $W_0^{\mathrm{pub}}=1$.

### The BLAKE3 block

The only part of BLAKE3 that is not linear over $`\mathbb{F}_2`$ is the carries of its 32-bit additions. So a block stores the carries, and no intermediate state. A slot is read as four 32-bit columns.

| Slots | Content |
| --- | --- |
| 0 to 83 | Carries |
| 84 to 87 | The message |
| 88, 89 | The chaining value |
| 90 | The 64-bit counter; the length and the flags (low bytes of columns 2 and 3); six selector bits (bits 25 to 30 of column 3) |
| 92, 93 | A 256-bit value $\mathrm{cur}$ |
| 94, 95 | The output |
| 91, 96 to 103 | Free for the circuit's use |

The compression reads the length and the flags as those two bytes, extended by zeros, and reads no other bit of columns 2 and 3 of slot 90. Each of the 14 half-rounds $\mathsf{g}$ makes six two-operand additions $\iota$ in each column, and slot $6\mathsf{g}+\iota$ holds their carry-out words. Take an addition with 32-bit operands $x,x'$ and carry-out word $o$, and let $o^{\uparrow}$ be $o$ shifted up by one bit. With all sums over $`\mathbb{F}_2`$, its 32 gates are

```math
(x+o^{\uparrow})\circ(x'+o^{\uparrow})=o+o^{\uparrow},
```

and its result is defined as $x+x'+o^{\uparrow}$. So every word of the state is an affine function of the block's bits, whose constant comes from BLAKE3's initial value.

The selectors let a circuit place $\mathrm{cur}$, such as the current digest on a Merkle path, in any third of the compression's input. Selectors $\iota=0,\ldots,5$ belong to slots $88,89,84,85,86,87$ in that order. The gates of group 14 say that selector $\iota$, times the sum of its slot and half $\iota\bmod 2$ of $\mathrm{cur}$, is zero. The gates of group 15 are linear: they say that $0\cdot 0$ equals an output word plus the two matching words of the final state.

In all, a block commits 13,312 bits and has 11,776 active gates. Since the relation is affine, unused blocks hold dummy compressions. A circuit must wire the counter, length, flags and selectors of every block whose output it reads.

### The commitment

The commitment has levels $l=0,\ldots,J$, with $J\ge 1$, as in [Novakovic and Angeris](https://eprint.iacr.org/2025/1187)'s Ligerito. Each level commits to a matrix with encoded rows, and the sumcheck's own challenges fold those rows into one. The folded row is cut up into the next level's matrix, until it is short enough to send.

The shape gives level $l$ the parameters $(d_l,t_l,g_l)$ and, for $l\ge 1$, a number $k_l$ of folds. The level's code has length $n_l=t_l2^{d_l}\le 2^{16}$. Its positions are split into $t_l$ *strata*, where stratum $j$ is the interval $[j2^{d_l},(j+1)2^{d_l})$, and the verifier will open one position in each. Drawing those positions will cost the prover $g_l$ bits of *grinding*, a small proof of work.

Put $m_0=16+\upsilon$, $`m_l=m_{l-1}-k_l\ge 7`$ and $N_l=104\cdot 2^{m_l-7}$. A row of level $l$ is a *level-$`l`$ message*: a vector in $F^{2^{m_l}}$ that vanishes at indices $N_l$ and above. The degree bounds are $D_0=N_0/16-1$ and $D_l=N_l-1$ for $l\ge 1$, and we require $`D_l<n_l`$. Levels $l\ge 1$ use the Reed–Solomon code $`\mathrm{Enc}_{n_l}`$.

**Level 0** holds the witness. Its *row* $`(i,d,e_{\mathrm{lo}})`$ is $u$ restricted to those three indices, so there are $2^{10+\kappa}$ rows. A row is a table over $`(e_{\mathrm{hi}},e_{\mathrm{in}},\sigma,\varpi)`$, and we read any such table as a level-0 message with the index $`\varpi+128e_{\mathrm{in}}+512e_{\mathrm{hi}}+2^{9+\upsilon}\sigma`$.

These rows are bits, and we want their encodings to be bits too. Following [Diamond and Posen](https://eprint.iacr.org/2023/1784), we group 16 bits into an element of $\mathbb{H}$, apply a Reed–Solomon code over $\mathbb{H}$, and write each symbol as 16 bits again. This map is a matrix over $`\mathbb{F}_2`$, so it applies just as well to a folded row with entries in $F$.

To write the matrix out, fix an $`\mathbb{F}_2`$-basis $`\beta_0,\ldots,\beta_{15}`$ of $\mathbb{H}$, and let $`[c]_b`$ be coordinate $b$ of $c\in\mathbb{H}$. Split an index below $2^{m_0}$ as $b'+16p$ with $`b'<16`$. For $`x<n_0`$, $`b<16`$ and a level-0 message $f$, put

```math
\mathrm{wt}_{x,b}[b'+16p]=[\beta_{b'}\chi_p(\omega_x)]_b\in\mathbb{F}_2,\qquad\mathrm{E}(f)[x]=(\langle f,\mathrm{wt}_{x,b}\rangle)_{b<16}\in F^{16}.
```

On a bit vector, $\mathrm{E}$ is the Reed–Solomon encoding of the symbols $`\sum_{b'}\beta_{b'}f[b'+16p]`$, $p\le D_0$, written in bits.

### The IOP

The protocol keeps turning its claims into simpler ones. It reduces the wiring to one evaluation of $\tilde{W}$. The embedded round takes in that evaluation and all the gates, and removes the indices $(i,d)$. A sumcheck reduces what is left to one inner product with the folded row, and the levels of the commitment check that inner product.

An arrow marks a uniform challenge, in $F$ unless stated. The values that we give for messages are the honest ones. A sumcheck round binds one variable $Y$ of a sum with running claim $\Gamma$, and $`\mathsf{p}=\sum_k\mathsf{p}_kY^k`$ is the sum over the remaining variables. The prover leaves out one coefficient, and the verifier fills it in from $\Gamma$ instead of making a check. There are three kinds of round.

| Round | The claim | Message | Challenge | New claim |
| --- | --- | --- | --- | --- |
| *Plain*, degree 2 | $\Gamma=\mathsf{p}(0)+\mathsf{p}(1)$ | $`(\mathsf{p}_0,\mathsf{p}_2)`$ | $r$ | $`\mathsf{p}_0+r(\Gamma+\mathsf{p}_2)+r^2\mathsf{p}_2`$ |
| *Cubic*, degree 3 | $\Gamma=\mathsf{p}(0)+\mathsf{p}(1)$ | $`(\mathsf{p}_0,\mathsf{p}_2,\mathsf{p}_3)`$ | $r$ | $`\mathsf{p}_0+r(\Gamma+\mathsf{p}_2+\mathsf{p}_3)+r^2\mathsf{p}_2+r^3\mathsf{p}_3`$ |
| *Weighted* at $r$, degree 2 | $\Gamma=(1+r)\mathsf{p}(0)+r\mathsf{p}(1)$ | $`(\mathsf{p}_1,\mathsf{p}_2)`$ | $\xi$ | $`\Gamma+(r+\xi)\mathsf{p}_1+(r+\xi^2)\mathsf{p}_2`$ |

The embedding of Lemma 1 packs four bits as $\phi(a)=\sum_ia_iv_i$, and reads result $i$ from a byte $u$ as $\psi_i(u)=\mathrm{Tr}(\lambda_iu)$, for constants $v_i,\lambda_i\in\mathbb{G}$. For a witness $u$, the packed bits and the packed gate errors are

```math
U_{e,y}(Z)=\sum_d\mathcal{L}_d(Z)\sum_iv_iu(i,d,e,y),\qquad P_{e,g}=(\mathsf{A}U_e+\mathsf{a}_0)_g(\mathsf{B}U_e+\mathsf{b}_0)_g+(\mathsf{C}U_e+\mathsf{c}_0)_g.
```

These polynomials lie in $\mathbb{G}[Z]$ and have degrees at most 255 and 510. They are never committed.

#### Committing, and reducing the wiring

**Step 0.** Reject unless $`\mathsf{x}_0=1`$. Send the oracle $u_0$, whose symbol $u_0[x]$, for $`x<n_0`$, lists the 16 bits $\mathrm{E}(\text{row})[x]$ of every row. $\to\varrho$. Reject if $`\varrho\in\{0,1\}`$, and put $r_b=\varrho^{2^b}$ for $`b<n_w`$.

The constraints will be summed with the weights $\mathrm{eq}(r,\cdot)$, but the eight terms of a dot group need equal weights. So let $a',c'$ be $a,c$ with constraint $(i',\xi')$ of each dot group divided by $`\mathrm{eq}(r_{<3},i')\ne 0`$.

**Step 1.** Starting from $\Gamma=0$, run $n_w$ weighted rounds at the $r_b$, in a fixed order, on $\tilde{a}'\tilde{b}+\tilde{c}'$, where the remaining variables carry the weights $\mathrm{eq}(r_b,\cdot)$. The challenges form a point $\xi$.

**Step 2.** Send $a_1=\tilde{a}'(\xi)$, $b_1=\tilde{b}(\xi)$ and $c_1=\tilde{c}'(\xi)$. Check that $\Gamma=a_1b_1+c_1$. $\to\alpha_1$. These three claims, (linear) and (public) are all linear in $W$, and we combine them into the single claim $\langle W,\Xi\rangle=\Gamma$. Here

```math
\Gamma=c_1+\alpha_1a_1+\alpha_1^2b_1+\alpha_1^4\sum_j\mathrm{eq}(\xi_{<3},j)\mathsf{x}_j,
```

and $\Xi$ is the table, zero at $\sigma'\ge 20$, such that for all $W$

```math
\langle W,\Xi\rangle=(\tilde{c}'+\alpha_1\tilde{a}'+\alpha_1^2\tilde{b}+\alpha_1^3\tilde{\mathsf{L}})(\xi)+\alpha_1^4\sum_j\mathrm{eq}(\xi_{<3},j)W_j^{\mathrm{pub}}.
```

**Step 3.** Run $\nu+6$ plain rounds on $\tilde{W}\tilde{\Xi}$, in a fixed order. The challenges form $\mathsf{s}=(\mathsf{s}^{(1)},\mathsf{s}^{(2)})$, for the variables $(i,d)$ and $(e,\sigma',\varsigma)$. Send $w=\tilde{W}(\mathsf{s})$. Check that $`\Gamma=w\,\tilde{\Xi}(\mathsf{s})`$. $\to(\eta,\theta,\rho_0,\ldots,\rho_7)\in F^2\times K^8$.

This challenge sets the weights of the embedded round, and we call the $`\rho_{\iota}`$ the *weight keys*. Put $\theta_b=\theta^{2^b}$, $`\mu_{\iota}=\mathrm{eq}(\theta_{0..2},\iota)`$ for $`\iota<8`$, and $M=\tau+7$. Write $\varpi=64\varsigma+b$, and let $`\mathrm{pos}=(\varsigma,e_{\mathrm{in}},\mathsf{g},e_{\mathrm{lo}},e_{\mathrm{hi}})\in\{0,1\}^M`$ and $`\mathsf{k}_{\iota}(\mathrm{pos})=\mathrm{eq}((\rho_{\iota}^{2^b})_{b<M},\mathrm{pos})\in K`$. Gate $g$ of block $(i,d,e)$ gets the weight $\pi(i,d)\mathsf{w}(e,g)$, where

```math
\pi(i,d)=\mathrm{eq}(\theta_{3..12},(i,d)),\qquad\mathsf{w}(e,g)=(\mu_{\iota}\mathsf{k}_{\iota}+\mu_6\mathsf{k}_6+\mu_7X^{5-\iota}\mathsf{k}_7)(\mathrm{pos})\,X^b
```

on active gates, and $\mathsf{w}=0$ elsewhere. Lemma 3 explains the form of $\mathsf{w}$. Bit $y$ of the same block gets the weight $\pi'(i,d)\mathsf{w}'(e,y)$, chosen so that the weighted sum of all bits is $\eta\tilde{W}(\mathsf{s})$:

```math
\pi'(i,d)=\eta\,\mathrm{eq}(\mathsf{s}^{(1)},(i,d)),\qquad\mathsf{w}'(e,(84+\sigma',64\varsigma+b))=\mathrm{eq}(\mathsf{s}^{(2)},(e,\sigma',\varsigma))X^b,
```

and $\mathsf{w}'=0$ on slots below 84. The claim is now that the weighted gate errors and the weighted bits add up to $\eta w$.

#### The embedded round

**Step 4.** Reading a bit from a byte takes eight conjugates, so the claim becomes a relation among eight sums (Lemma 4). For $`j<8`$ put $`\pi_j(Z)=\sum_d\mathcal{L}_d(Z)\sum_i\pi(i,d)^{2^j}\lambda_i`$, define $`\pi'_j`$ likewise from $\pi'$, and put

```math
H_j=\pi_j\sum_{e,g}\mathsf{w}(e,g)^{2^j}P_{e,g}+\pi'_j\sum_{e,y}\mathsf{w}'(e,y)^{2^j}U_{e,y}.
```

Send $`\mathsf{y}_j=\sum_{d\in\mathbb{G}}H_j(d)`$ for $`j<7`$. The verifier imposes the relation by setting $`\mathsf{y}_7=(\eta w)^{128}+\sum_{j<7}\mathsf{y}_j^{2^{7-j}}`$. $\to\gamma_0$.

**Step 5.** Send the coefficients of $H=\sum_j\gamma_0^jH_j$ at $\chi_p$, for $p\le 765$ and $p\ne 255$. The coefficient at $`\chi_{255}`$ is the sum of $H$ over $\mathbb{G}$, and the verifier sets it to $`\sum_j\gamma_0^j\mathsf{y}_j`$. $\to z$. Reject if $z\in\mathbb{G}$. With powers taken entrywise, put

```math
\Gamma=H(z),\qquad f_0(e,y)=U_{e,y}(z),\qquad\Omega=\sum_j\gamma_0^j\pi_j(z)\mathsf{w}^{2^j},\qquad\Omega'=\sum_j\gamma_0^j\pi'_j(z)\mathsf{w}^{\prime 2^j}.
```

For any table $f$ over $(e,y)$ let $`a_f(e,g)=(\mathsf{A}f(e,\cdot)+\mathsf{a}_0)_g`$, and define $b_f,c_f$ likewise. The claim is now $`\Gamma=\langle\Omega,a_{f_0}\circ b_{f_0}+c_{f_0}\rangle+\langle\Omega',f_0\rangle`$, about a table $f_0$ that is 1,024 times shorter than the trace.

#### Reducing to one inner product

**Step 6.** Send $\Gamma'=\langle\Omega',f_0\rangle$ and add it to $\Gamma$, which splits the claim in two. Take the tile variables in turn, those of $`e_{\mathrm{lo}}`$ first. For each, send the message of a plain round on $`\tilde{\Omega}'\tilde{f}_0`$ with claim $\Gamma'$, and that of a cubic round on $`\tilde{\Omega}(\tilde{a}_{f_0}\tilde{b}_{f_0}+\tilde{c}_{f_0})`$ with claim $\Gamma$, and use one challenge for both. Then run 16 more cubic rounds, on $`e_{\mathrm{in}}`$ and $g$. The challenges form $`e^{*}=(e_{\mathrm{lo}}^{*},e_{\mathrm{hi}}^{*},e_{\mathrm{in}}^{*})`$ and $`g^{*}`$.

**Step 7.** Send $a_2,b_2,c_2$, the extensions of $`a_{f_0},b_{f_0},c_{f_0}`$ at $`(e^{*},g^{*})`$. Check that $`\Gamma=\tilde{\Omega}(e^{*},g^{*})(a_2b_2+c_2)`$. $\to\alpha_2$. These three claims and $\Gamma'$ are affine in the level-0 message $`f_1=\tilde{f}_0(e_{\mathrm{lo}}^{*},\cdot)`$, and we combine them into $\langle f_1,\Omega_1\rangle=\Gamma$. Put $\mathsf{M}=\mathsf{C}+\alpha_2\mathsf{A}+\alpha_2^2\mathsf{B}$, $`\mathsf{m}_0=\mathsf{c}_0+\alpha_2\mathsf{a}_0+\alpha_2^2\mathsf{b}_0`$ and

```math
\Gamma=c_2+\alpha_2a_2+\alpha_2^2b_2+\tilde{\mathsf{m}}_0(g^{*})+\alpha_2^3\Gamma',
```

```math
\Omega_1(e_{\mathrm{hi}},e_{\mathrm{in}},y)=\mathrm{eq}(e_{\mathrm{hi}}^{*},e_{\mathrm{hi}})\big(\mathrm{eq}(e_{\mathrm{in}}^{*},e_{\mathrm{in}})\tilde{\mathsf{M}}(g^{*},y)+\alpha_2^3\tilde{\Omega}'(e_{\mathrm{lo}}^{*},e_{\mathrm{hi}}^{*},e_{\mathrm{in}},y)\big),
```

with $\Omega_1=0$ at slots 104 to 127. The message $f_1$ is a linear combination of the committed rows. So its encoding should be the same combination of their encodings, which the verifier can compute at any position that it opens:

```math
\bar{u}_0[x]=\sum_{i,d,e_{\mathrm{lo}}}v_i\mathcal{L}_d(z)\mathrm{eq}(e_{\mathrm{lo}}^{*},e_{\mathrm{lo}})\,u_0[x](i,d,e_{\mathrm{lo}})\in F^{16}.
```

#### Opening the commitment

At the start of level $l$, the prover claims that $`\bar{u}_{l-1}`$ encodes a message $f_l$ with $\langle f_l,\Omega_l\rangle=\Gamma$. It commits to $f_l$ afresh. Several messages may be close to the new oracle, and an evaluation at a random point $\zeta$ singles out one of them. The verifier then reads a few symbols of $`\bar{u}_{l-1}`$. Each gives further linear claims about $f_l$, which join the running one.

**Step 8.** For $l=1,\ldots,J$, do the following.

1. Cut $f_l$ into $2^{k_l}$ rows, where row $i'$ is $p\mapsto f_l[2^{k_l}p+i']$. Send the oracle $u_l$, whose symbol $u_l[x]$ lists $`\mathrm{Enc}_{n_l}(\text{row }i')[x]`$ for every row. $\to\zeta$.
2. Send $`\mathsf{y}_o=\hat{f}_l(\zeta)`$ and a nonce. The *query round on level $l-1$* draws, independently and uniformly, $`g_{l-1}`$ grinding bits, one index $x_j$ in each stratum $j$, and $\gamma\in F$. Reject unless the grinding bits are zero.
3. Multiply each of the round's *equations*, listed below, by its coefficient. Add its weights to $\Omega_l$ and its value to $\Gamma$.
4. Run $k_l$ plain rounds on $`\tilde{f}_l\tilde{\Omega}_l`$ over the low variables. Folding at their challenges gives $`f_{l+1}`$, $`\Omega_{l+1}`$ and, from the rows of $u_l$, the word $`\bar{u}_l`$.

| Used | Equation | Coefficient |
| --- | --- | --- |
| For every $l$ | $`\langle f_l,\mathrm{ten}(\zeta)\rangle=\mathsf{y}_o`$ | $\gamma$ |
| For $l=1$, each $j$ and $`b<16`$ | $`\langle f_1,\mathrm{wt}_{x_j,b}\rangle=\bar{u}_0[x_j]_b`$ | $\gamma^{2+16j+b}$ |
| For $l>1$ and each $j$ | $`\langle f_l,\mathrm{ten}(\omega_{x_j})\rangle=\bar{u}_{l-1}[x_j]`$ | $\gamma^{2+j}$ |

**Step 9.** Send the $N_J$ entries of $`f_{J+1}`$ and a nonce. Run the query round on level $J$ and add in its equations, without the one for $\zeta$. Then run $m_J$ plain rounds, with challenges $r'$. Accept if and only if $`\tilde{f}_{J+1}(r')\tilde{\Omega}_{J+1}(r')=\Gamma`$ and no challenge of a plain round in steps 8 and 9 is zero.

For the honest prover, each nonce draws the query round afresh, as it will once challenges are hashed. The honest nonce is the least one below $2^{g_l+8}$ that zeroes the $g_l$ grinding bits.

### Hash, trees and transcript

The verifier's own hashing is what the next tier must prove, so we give each compression as much input as it can take. Let $`h_{\mathsf{t}}(k,m)`$ be the first 32 bytes of BLAKE3's compression of the 64-byte input $m$, with the 32-byte key $k$ as its chaining value, the 64-bit *tweak* $\mathsf{t}$ as its counter, and the flags of a one-block keyed hash. The three 32-byte thirds of $(k,m)$ are the call's *cells*. A *chain* takes in 64 bytes per call, and uses each output as the next key.

For $`\mathsf{t}<2^{58}`$, the value $`h_{\mathsf{t}}(k,m)`$ is the keyed BLAKE3 hash of $m$, read at byte offset $64\mathsf{t}$. A wide proof's own tweaks are larger, and BLAKE3's output stops at $2^{64}$ bytes, so we call the compression function directly.

**Tweaks.** Tweaks keep the calls that a proof makes apart from the calls that it is about. The top six bits of a tweak are its *tier*. A proof for $\mathsf{x}$ has tier $`\mathsf{T}=\mathsf{x}_6`$, read as an integer with $1\le\mathsf{T}\le 62$, and all its leaf, tree, root and transcript calls carry that tier. Tier 63 is kept for circuit digests. Tier 0 holds all the tweaks of the base system, which lie below $2^{58}$. A circuit is *admissible* if, in every valid witness, each block whose output words are read by some map or public position has a counter of tier below $`\mathsf{x}_6`$.

The other 58 bits say where in the proof the call stands. They injectively encode the kind of call (2 bits), the level (4), the shape number (8), the chain step or tree height (12), and the index or the transcript step with a squeeze counter (32). Listed shapes must fit these fields. In tier 63, the 58 bits hold just the step of the chain below.

**Circuit digest.** A *description* is a byte string that lists circuits. For each it gives a number, a shape, the dot groups, the public positions, and every stored entry (table, constraint, wired word, coefficient) with the rule that copies it. Each coefficient of the circuit occurs in it literally. Cut the description into $`n<2^{58}`$ pieces of 64 bytes, padded with zeros, and append a piece that holds $n$. The *description chain* runs over these pieces from the zero key, with tier 63 and steps $n,n-1,\ldots,0$ as tweaks. Its output is the *circuit digest*, which is computed once per description. The block's matrices and constants are fixed by the protocol. A system with several types of block would add them to the description.

**Oracles.** Symbol $x$ of an oracle is written as bytes by a fixed bijection, and hashed into a *leaf* by a chain from the zero key. Each stratum has a ternary tree over its $2^{d_l}$ leaves, in which node $j$ of a height holds nodes $3j,3j+1,3j+2$ of the height below in its cells. Cells without a child are free proof data. The $t_l$ stratum roots are chained from the zero key, two per call, into the level's *root*. The verifier opens one leaf per stratum, so it recomputes this whole chain.

**Transcript.** The state starts at the circuit digest and is updated as $`\mathrm{st}\gets h_{\mathsf{t}}(\mathrm{st},\text{next 64 bytes})`$, with each round's message padded with zeros. The first message is the level-0 root followed by $\mathsf{x}$, and every root fills one cell. To draw a challenge, take the input $(k,m)$ of the round's last call and run through the squeeze counters, which gives the 32-byte *output blocks* $`h_{\mathsf{t},0}(k,m),h_{\mathsf{t},1}(k,m),\ldots`$. The challenge is cut from disjoint bits of these. The first of them, $`h_{\mathsf{t},0}(k,m)`$, which we call *block 0* after its squeeze counter, is also the next state.

**Initial tests.** $V$ rejects unless the description has fewer than $2^{58}$ pieces, its padded form parses and lists exactly one circuit with number $`\mathsf{x}_5`$, this is a circuit as defined above, its shape is listed, $`1\le\mathsf{x}_6\le 62`$, and the proof has the length that the shape fixes.

The circuit digest must bind every coefficient, or our protocol would prove false statements. The messages of step 3 do not depend on $\Gamma$, and $\tilde{\Xi}(\mathsf{s})$ is affine in each coefficient. So a prover could run that step for a false $\mathsf{x}$, see $\mathsf{s}$, and then solve for a coefficient that makes the check pass. For a concrete hash there is a further reason to hash the entries themselves. [Fenzi](https://eprint.iacr.org/2026/1838) gives attacks on Fiat–Shamir when the digest covers only a program that generates the circuit, and shows that hashing the expanded matrices prevents them (Theorem 5.5 there). We stop short of that theorem's hypothesis, since we hash one copy of the entries and the rule that copies them.

## C. Lemmas on the embedded round

### Four bits in a byte

In the two-gate example, the bits were packed with $v_0=1+X$ and $v_1=X$, and the results were read by evaluating at 0 and 1. This worked because reading $i$ gives 1 on $v_i^2$ and 0 on every other product $v_jv_k$. We need four bytes with the same property.

**Lemma 1 (embedding).** There are $v_0,\ldots,v_3,\lambda_0,\ldots,\lambda_3\in\mathbb{G}$ with $\sum_iv_i=1$, such that $\mathrm{Tr}(\lambda_iv_jv_k)$ is 1 if $i=j=k$ and 0 otherwise. Put $\phi(a)=\sum_ia_iv_i$ for $`a\in\mathbb{F}_2^4`$, and $\psi_i(u)=\mathrm{Tr}(\lambda_iu)$. Then, for all $`a,b,c\in\mathbb{F}_2^4`$:

- (a) $\psi_i(\phi(a)\phi(b)+\phi(c))=a_ib_i+c_i$.
- (b) The $v_i$ are independent over $`\mathbb{F}_2`$.
- (c) $`\phi(a)\phi(b)+\phi(a\circ b)=\sum_{j<k}v_jv_k(a_j+a_k)(b_j+b_k)`$, which lies in the 4-dimensional space $\bigcap_i\ker\psi_i$.

*Proof.* Identify $\mathbb{G}$ with the field of AES, $`\mathbb{F}_2[\mathsf{X}]/(\mathsf{X}^8+\mathsf{X}^4+\mathsf{X}^3+\mathsf{X}+1)`$, and write its elements as hexadecimal bytes. Take $v=(02,10,4\mathrm{d},5\mathrm{e})$, whose sum is 01. The squares are 04, 1b, fa, e4. The products $v_jv_k$ for $jk=01,02,03,12,13,23$ are 20, 9a, bc, bc, 97, 91. For $i=0,\ldots,3$, let $\psi_i(u)$ be the parity of $u$ masked by 87, 19, c9, 89. The 40 parities are as claimed. For example, the mask 87 leaves 04, 03, 82, 84 of the squares and 00, 82, 84, 84, 87, 81 of the products, and only the first of these has odd parity. Every linear form on $\mathbb{G}$ is $`\mathrm{Tr}(\lambda\,\cdot)`$ for some $\lambda$, and here $\lambda=(93,8\mathrm{a},\mathrm{da},7\mathrm{e})$. [A script](../../code/recursion/verifier-trace-batch-prover/certificates.py) checks these constants.

(a) Write $\phi(c)=\phi(c)\phi(1,1,1,1)$ and expand bilinearly.

(b) By (a), $\psi_i(\phi(c))=c_i$. This makes the $v_i$ independent, and the $\psi_i$ too.

(c) In $\phi(a)\phi(b)+\phi(a\circ b)\phi(1,1,1,1)$ the terms in $v_j^2$ cancel, and $v_jv_k$ has the coefficient $a_jb_k+a_kb_j+a_jb_j+a_kb_k$. $\square$

Part (a), an identity that also appears in Limbo's Appendix A, reads the errors of four gates from one byte. Part (c) says that when all four gates hold, only four bits of that byte are left to compute. The condition $\sum_iv_i=1$ makes a constant pack to itself, so that the block's affine maps apply to packed values unchanged. [Escudero et al.](https://eprint.iacr.org/2023/173) show that any embedding can be normalized in this way.

### The block computes BLAKE3

**Lemma 2 (block).** The condition (bits) holds in a block if and only if the carry slots hold the true carries, the output slots hold the first 32 bytes of the BLAKE3 compression of the block's inputs, and each selector that is set has its slot equal to its half of $\mathrm{cur}$.

*Proof.* For bits, $(x+c)(x'+c)+c=xx'+xc+x'c$ is the majority of $x,x',c$. So gate $k$ of an addition says that $o_k$ is the majority of $`x_k,x'_k,o_{k-1}`$, with $`o_{-1}=0`$. By induction on $k$, $o$ is the word of carries and $x+x'+o^{\uparrow}$ is the sum modulo $2^{32}$. Now induct along the additions, using that exclusive-or, rotation and the message permutation are linear. Groups 14 and 15 say the rest directly. $\square$

### Weights that are cheap to apply

The prover sums thousands of bit tables against the weight $\mathsf{w}$, so it cannot afford an operation in $F$ for each bit. If it reads 64 bits as an element of $K$, one product in $K$ weights them all. But $K$ is small: for one weight key, our bound on missing an error is only $2^{-(64-M)}$. Three independent repetitions would cube this, at three products per word.

[Nandi](https://eprint.iacr.org/2013/574)'s encode–hash–combine construction does better. Add two parity words to every six, so that any error shows in at least three of the eight, and give each of the eight its own key. An error now has to slip past three keys, at eight products per six words instead of 18.

**Lemma 3 (keyed weights).** Let $\epsilon(e,g)$ be bits that vanish on inactive gates. For $`\iota<6`$ put $`\epsilon_{\iota}(\mathrm{pos})=\sum_bX^b\epsilon(e,(\mathsf{g},\iota,64\varsigma+b))\in K`$. Define the parities $`\epsilon_6=\sum_{\iota<6}\epsilon_{\iota}`$ and $`\epsilon_7=\sum_{\iota<6}X^{5-\iota}\epsilon_{\iota}`$, and put $`S_{\iota}=\langle\mathsf{k}_{\iota},\epsilon_{\iota}\rangle`$ for $`\iota<8`$. Then $`\langle\mathsf{w},\epsilon\rangle=\sum_{\iota<8}\mu_{\iota}S_{\iota}`$. If $\epsilon\ne 0$, the probability over the $`\rho_{\iota}`$ that all $`S_{\iota}`$ vanish is below $2^{-3(64-M)}$.

*Proof.* The identity is a regrouping. For the bound, take a position at which some word is nonzero. We claim that at least three of the eight words there are nonzero. If just one of the first six is nonzero, so are both parities. If just two are, the parities cannot both vanish, since $`\epsilon_{\iota}=\epsilon_{\iota'}`$ and $`X^{5-\iota}\epsilon_{\iota}=X^{5-\iota'}\epsilon_{\iota'}`$ would give $X^{\iota'-\iota}=1$.

So three of the tables $`\epsilon_{\iota}`$ are nonzero. A nonzero table has a nonzero multilinear extension, and substituting $\rho^{2^b}$ for variable $b$ sends distinct monomials to distinct powers of $\rho$ below $2^M$. Each of the three $`S_{\iota}`$ is therefore a nonzero polynomial of degree below $2^M$ in its own $`\rho_{\iota}`$. $\square$

### Reading bits inside a sumcheck

There is an obstacle to using the embedding in a sumcheck. The verifier wants a weighted sum of error bits, $\sum_xw_x\mathrm{Tr}(p_x)$, with weights $w_x\in F$ and bytes $p_x$. But $\mathrm{Tr}$ is linear only over $`\mathbb{F}_2`$, so it cannot be moved outside the sum, and as a polynomial it has degree 128. The way out is that squaring is additive and fixes bits, which lets us move the conjugation from the bytes onto the weights:

```math
\Big(\sum_xw_x\mathrm{Tr}(p_x)\Big)^{128}=\sum_xw_x^{128}\sum_{j<8}p_x^{2^{7-j}}=\sum_{j<8}\Big(\sum_xw_x^{2^j}p_x\Big)^{2^{7-j}}.
```

Each of the eight inner sums on the right is linear in the bytes, with public weights. These are the $`\mathsf{y}_j`$ of step 4. Part (a) of the next lemma is this identity for our weights, and the other parts carry the claim through steps 5 and 6.

**Lemma 4 (conjugates).** Let $u$ be any bit table, and $`\epsilon_{i,d}(e,g)`$ the error bit of gate $g$ in block $(i,d,e)$. Put $`\Theta=\sum_{i,d}\pi(i,d)\langle\mathsf{w},\epsilon_{i,d}\rangle`$, and $`\mathsf{y}_j^{*}=\sum_dH_j(d)`$ for $`j<8`$. Then:

- (a) $`\sum_{j<8}(\mathsf{y}_j^{*})^{2^{7-j}}=(\Theta+\eta\tilde{W}(\mathsf{s}))^{128}`$.
- (b) For every polynomial of degree below 1,024, the sum of its values over $\mathbb{G}$ is its coefficient at $`\chi_{255}`$.
- (c) $`\sum_j\gamma_0^jH_j(z)=\langle\Omega,a_{f_0}\circ b_{f_0}+c_{f_0}\rangle+\langle\Omega',f_0\rangle`$.
- (d) Folding $f$ in a variable of $e$ folds $a_f,b_f,c_f$.

*Proof.* (a) We have $`U_{e,y}(d)=\phi(u(\cdot,d,e,y))`$. The matrices have entries in $`\mathbb{F}_2`$ and $\phi(1,1,1,1)=1$, so $`(\mathsf{A}U_e+\mathsf{a}_0)_g(d)`$ is $\phi$ of the four bits $`(\mathsf{A}u+\mathsf{a}_0)_g`$, and likewise for $\mathsf{B}$ and $\mathsf{C}$. By Lemma 1, $`\psi_i(P_{e,g}(d))=\epsilon_{i,d}(e,g)`$ and $`\psi_i(U_{e,y}(d))=u(i,d,e,y)`$.

Squaring is additive, so the gates contribute $`\sum(\pi(i,d)\mathsf{w}(e,g))^{128}(\lambda_iP_{e,g}(d))^{2^{7-j}}`$ to $`(\mathsf{y}_j^{*})^{2^{7-j}}`$. Summing over $j$ turns the last factor into the bit $`\psi_i(P_{e,g}(d))`$, which the power 128 fixes. This gives $\Theta^{128}$. In the same way, the second part of $H_j$ gives the 128th power of $\sum\pi'(i,d)\mathsf{w}'(e,y)u(i,d,e,y)=\eta\tilde{W}(\mathsf{s})$.

(b) For $`256\le p<1024`$, $\chi_p$ has the factor $s_8$ or $s_9=s_8^2+s_8$, and both vanish on $\mathbb{G}$. For smaller $p$, recall that $\chi_p$ is monic of degree $p$. The power sum $\sum_dd^k$ is 0 for $`0\le k<255`$, and for $k=255$ it is a sum of 255 ones, which is 1.

(c) Evaluate at $z$ and exchange sums.

(d) The map from $f$ to $a_f$ is affine and acts on $y$ only, and the two weights of a fold sum to 1. The same holds for $b_f$ and $c_f$. $\square$

Part (a) uses no structure of $\pi,\pi',\mathsf{w},\mathsf{w}'$. So the same round can take in any further linear claim on the committed bits, provided that its weight is a table over $(i,d)$ times a table over $(e,y)$.

### The level-0 code over the large field

The level-0 code is defined on bits, but the verifier combines its rows with coefficients in $F$. The next lemma shows that over $F$ the code is 16 Reed–Solomon codes side by side, so that their theory applies. Part (c) is the reason that we need no test of the embedding: if packed bits are close to a codeword, then its message consists of packed bits too. Part (d) gives the verifier a quick way to evaluate the weights of a query.

**Lemma 5 (level-0 code).** Let $(\delta_b)$ be the basis of $\mathbb{H}$ that is dual to $(\beta_b)$ under the field trace of $\mathbb{H}$.

- (a) For $`j<16`$, a symbol $c\in F^{16}$ and a message $f$, put $c^{(j)}=\sum_b\beta_b^{2^j}c_b$ and $`f^{(j)}[p]=\sum_{b'}\beta_{b'}^{2^j}f[b'+16p]`$. Both $`c\mapsto(c^{(j)})_j`$ and $`f\mapsto(f^{(j)})_j`$ are $F$-linear bijections, and $\mathrm{E}(f)[x]^{(j)}=\widehat{f^{(j)}}(\omega_x^{2^j})$. So a word agrees with a codeword on a set $\mathcal{S}$ if and only if each of its 16 components agrees on $\mathcal{S}$ with a polynomial of degree at most $D_0$, at the distinct points $\omega_x^{2^j}$.
- (b) Distinct codewords agree on at most $D_0$ symbols.
- (c) Let $u^0,\ldots,u^3$ be words with symbols in $`\mathbb{F}_2^{16}`$, and suppose that $\sum_iv_iu^i=\mathrm{E}(f)$ on a set $\mathcal{S}$ with $|\mathcal{S}|>D_0$. Then $f=\sum_iv_if^i$ for bit messages $f^i$ with $u^i=\mathrm{E}(f^i)$ on $\mathcal{S}$.
- (d) $`\mathrm{wt}_{x,b}[b'+16p]=\sum_{j<16}(\delta_b\beta_{b'})^{2^j}\chi_p(\omega_x^{2^j})`$.

*Proof.* (a) The matrix $`(\beta_b^{2^j})_{j,b}`$ is invertible, since a nonzero vector in its left kernel would give a nonzero additive polynomial of degree at most $2^{15}$ that vanishes on all of $\mathbb{H}$. Both sides of the identity are $F$-linear in $f$, so it is enough to check the unit vector at $b'+16p$. Squaring fixes bits and the coefficients of $\chi_p$, so there the left side is

```math
\sum_b\beta_b^{2^j}[\beta_{b'}\chi_p(\omega_x)]_b=(\beta_{b'}\chi_p(\omega_x))^{2^j}=\beta_{b'}^{2^j}\chi_p(\omega_x^{2^j}).
```

(b) Distinct messages differ in some component $f^{(j)}$, and distinct polynomials of degree at most $D_0$ agree on at most $D_0$ points.

(c) Interpolation over $\mathbb{H}$ on $D_0+1$ points of $\mathcal{S}$ gives bit messages $f^i$ with $\mathrm{E}(f^i)=u^i$ at those points. By (b), $f=\sum v_if^i$. So on all of $\mathcal{S}$ we have $\sum_iv_i(u^i+\mathrm{E}(f^i))=0$. The entries in parentheses are bits, and by Lemma 1(b) they are all zero.

(d) The coordinate $`[c]_b`$ is the field trace of $\delta_bc$. $\square$

## D. Lemmas on agreement, queries and rounds

A malicious prover's oracle need not consist of codewords. So the soundness proof follows every message whose encoding is close to the oracle. It needs to know that there are few such messages, that folding rarely creates new ones, and that the queries catch a message that is not close.

Fix a level and drop its index, so that its code has length $n$ and degree bound $D$. The code is $\mathrm{E}$ at level 0 and $`\mathrm{Enc}_n`$ above. Choose an integer threshold $A\le n$ with $A^2>nD$, so that $A>D$. This is the [Johnson regime](../../06-short-proofs.md). An *interleaved word* $u$ has several rows, each a string of $n$ symbols of the code's alphabet. Its *list* $\Lambda(u)$ is the set of tuples of messages whose encodings all agree with the rows of $u$ on a common set of at least $A$ positions. A tuple's *full agreement set* consists of all the positions at which every row agrees. We say that a row is a *codeword on* $\mathcal{S}$ if it agrees with some codeword there.

**Lemma 6 (list size).** $|\Lambda(u)|\le L:=\lfloor n(A-D)/(A^2-nD)\rfloor$.

*Proof.* Two distinct tuples differ in some row, so their agreement sets share at most $D$ points (by Lemma 5(b) at level 0). Suppose that there are $N$ tuples. Shrink each agreement set to size $A$, and let $c_x$ count the sets that contain $x$. Then $(NA)^2/n\le\sum c_x^2\le NA+N(N-1)D$, which rearranges to the bound. $\square$

Folding takes a random combination of rows. *Mutual correlated agreement* says that, for all but a few challenges, wherever the combination matches a codeword on a large set, every row matches a codeword on that same set. An ordinary fold combines two words with coefficients that are linear in the challenge. The embedded round combines 256 words with coefficients of degree 255, so we need a bound for any degree $\ell$.

[Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) prove such a bound in their Lemma 5.3. We use the slightly looser form from [our short proof of it](../short-proofs/johnson-correlated-agreement.md), in which three integers certify the bound for one code. The inequality that they must satisfy says that an interpolation problem has more unknowns than equations.

**Lemma 7 (correlated agreement).** Let $\mathbb{L}$ be a field of characteristic 2, let $\alpha_1,\ldots,\alpha_n\in\mathbb{L}$ be distinct, and let $`1\le D<A\le n`$ and $\ell\ge 1$. For $f^0,\ldots,f^{\ell}\in\mathbb{L}^n$ put $f_i(Z)=\sum_kf_i^kZ^k$. Call $z\in\mathbb{L}$ *bad* if some polynomial $P_z$ of degree at most $D$ has an agreement set $`\mathcal{S}_z=\{i:P_z(\alpha_i)=f_i(z)\}`$ of size at least $A$, while some $f^k$ agrees on $`\mathcal{S}_z`$ with no polynomial of degree at most $D$. A *certificate* is a triple of positive integers $(\mathsf{m},\mathsf{b},\mathsf{h})$ with $D\mathsf{b}\le\mathsf{m}A$, $\mathsf{h}\ge\ell\max(\mathsf{b},\mathsf{m})$ and

```math
\sum_{j=0}^{\mathsf{b}}(\mathsf{m}A-Dj)(\mathsf{h}+1-\ell j)>n\sum_{k=0}^{\mathsf{m}-1}(\mathsf{m}-k)(\mathsf{h}+1-\ell k).
```

Given a certificate, and with $\vartheta=(n-D)/(A-D)$, the number of bad $z$ is at most

```math
B^{(\ell)}=\lfloor(2\mathsf{b}-1)\mathsf{h}+\vartheta(\ell\mathsf{b}+\mathsf{h}(1+4D\mathsf{b}))+\ell(n-D-1)\mathsf{b}\rfloor.
```

*Proof.* The two side conditions make every factor in both sums nonnegative, so the triple is a certificate in the sense of Section A of [that page](../short-proofs/johnson-correlated-agreement.md). The two notions of bad agree by Lemma 1(a) there. The bound is part 1 of its theorem, which holds over any field. $\square$

The high degree costs little. At level 0 of our main shape for $2^{17}$ blocks, the bound is about $2^{42}$ for $\ell=1$ and $2^{50}$ for $\ell=255$, out of $2^{192}$ challenges (Section I).

The next lemma puts this in the form that the soundness proof uses: every message that is close after a fold is the fold of messages that were close before it. We apply it with $`\Psi=(\mathcal{L}_d)_d`$ and $\ell=255$ in the embedded round, and with $\Psi=(1+Z,Z)$ and $\ell=1$ for ordinary folds.

**Lemma 8 (parents).** Let $u^0,\ldots,u^{\ell}$ be interleaved words over $F$, let $`\Psi_0,\ldots,\Psi_{\ell}`$ be a basis of the polynomials of degree at most $\ell$, and put $u(z)=\sum_k\Psi_k(z)u^k$. Call $z\in F$ *exceptional* if, for some $\mathcal{S}$ of size at least $A$, all rows of $u(z)$ are codewords on $\mathcal{S}$ and some row of some $u^k$ is not. Given a certificate for $(n,D,A,\ell)$, at most $B^{(\ell)}$ values are exceptional at levels $l\ge 1$, and at most $16B^{(\ell)}$ at level 0. For any other $z$, each $f\in\Lambda(u(z))$ with full agreement set $\mathcal{S}$ equals $\sum_k\Psi_k(z)f^k$ for a tuple $(f^k)\in\Lambda(u^0,\ldots,u^{\ell})$, its *parent*, whose full agreement set is also $\mathcal{S}$.

*Proof.* An invertible linear change of the $u^k$ makes $\Psi_k=Z^k$, and does not affect whether all of them are codewords on $\mathcal{S}$. At level 0, Lemma 5(a) shows that an exceptional $z$ is exceptional for one of 16 interleaved Reed–Solomon words with the same $n,D,A$, which gives the factor 16. So we may take the rows $u^{k,r}$ of $u^k$ to be words for a Reed–Solomon code.

To apply Lemma 7, we merge the rows into one word over a larger field. Let $\mathbb{L}=F(Y)$ be the field of rational functions, and put $w^k=\sum_rY^ru^{k,r}$. Suppose that $z$ is exceptional through $\mathcal{S}$. Then $\sum z^kw^k$ agrees on $\mathcal{S}$ with a polynomial $P_z$ over $\mathbb{L}$, and $`\mathcal{S}\subseteq\mathcal{S}_z`$. Now suppose that every $w^k$ agreed on $\mathcal{S}$ with a polynomial of degree at most $D$. Extend the powers of $Y$ to an $F$-basis of $\mathbb{L}$, and take the coordinate at $Y^r$ of each of that polynomial's coefficients. Since the evaluation points lie in $F$, this would make every $u^{k,r}$ a codeword on $\mathcal{S}$, which is false. So $z$ is bad for the $w^k$ in the sense of Lemma 7.

If $z$ is not exceptional, then all rows of all $u^k$ are codewords on the agreement set $\mathcal{S}$ of $f$. Call their messages $f^k$. Since $|\mathcal{S}|>D$, we have $\sum\Psi_k(z)f^k=f$. Wherever all the $f^k$ agree with their words, $f$ agrees with $u(z)$, so the two full agreement sets are equal. $\square$

The last two lemmas cover the queries and the sumcheck rounds. Taking one query in each stratum is at least as good as taking $t$ independent ones, and filling in a coefficient is as good as checking it.

**Lemma 9 (stratified queries).** Let $|\mathcal{S}|\le A-1$, and let each $x_j$ be uniform in stratum $j$, independently. Then all the $x_j$ lie in $\mathcal{S}$ with probability at most $((A-1)/n)^t$.

*Proof.* The probability is the product of the $t$ densities of $\mathcal{S}$ in the strata, and their mean is $|\mathcal{S}|/n$. Apply the inequality of arithmetic and geometric means. $\square$

A round's *functional* is the expression in $\mathsf{p}$ that the claim $\Gamma$ is about: $(1+r)\mathsf{p}(0)+r\mathsf{p}(1)$ in a weighted round, and $\mathsf{p}(0)+\mathsf{p}(1)$ otherwise.

**Lemma 10 (rounds).** For any message, the new claim is the value at the challenge of a polynomial $\bar{\mathsf{p}}$, of at most the round's degree, on which the round's functional equals $\Gamma$. So if $\Gamma$ differs from the functional of the true $\mathsf{p}$, the new claim is true for at most 2 challenges, or 3 in a cubic round. If $\Gamma$ and the message are true, then $\bar{\mathsf{p}}=\mathsf{p}$.

*Proof.* The sum $\mathsf{p}(0)+\mathsf{p}(1)$ is the sum of the nonconstant coefficients, and $`(1+r)\mathsf{p}(0)+r\mathsf{p}(1)=\mathsf{p}_0+r(\mathsf{p}_1+\mathsf{p}_2)`$. In each case the update rule fills in the one unsent coefficient from $\Gamma$. $\square$

## E. Round-by-round knowledge soundness and completeness

The first oracle need not encode any trace, but only a short list of traces can be close to it. Suppose that none of them is valid. Then the prover's first claim is false for each, and we show that it stays false: whenever the protocol trades one claim for another, only a few challenges, usually the roots of a polynomial, make the new claim true for a given trace. A fold could also bring in a message that comes from none of the listed traces, and Lemma 8 says that this is rare. So most of the errors below count a degree times a list size, plus the exceptional values if the challenge folds an oracle.

**Theorem 1 (round errors).** Choose thresholds $A_0,\ldots,A_J$ that have certificates for $\ell=255$ at level 0, for $\ell=1$ at each level $l\ge 1$, and for $\ell=1$ at level 0 if $\kappa>0$. Let $L_l$, $B_l^{(1)}$ and $B_0^{(255)}$ be the resulting bounds of Lemmas 6 and 7, and put $`L_{J+1}=1`$. Let $`t'_0=16t_0`$, and $`t'_l=t_l`$ for $l\ge 1$. For every circuit of the shape, the IOP is round-by-round knowledge sound with the errors in the table. The extractor $\mathcal{E}$ runs in time quasi-linear in the total length of the oracles.

| Challenge | Error |
| --- | --- |
| $\varrho$ | $2^{n_w}L_0/q$ |
| A round of step 1 or 3 | $2L_0/q$ |
| $\alpha_1$ | $4L_0/q$ |
| $(\eta,\theta,\rho)$ | $L_0(2^{-3(64-M)}+2^{13}/q)$ |
| $\gamma_0$ | $7L_0/q$ |
| $z$ | $(16B_0^{(255)}+765L_0)/q$ |
| One of the first $\kappa$ rounds of step 6 | $(16B_0^{(1)}+3L_0)/q$ |
| Any other round of step 6, and $\alpha_2$ | $3L_0/q$ |
| $\zeta$ after $u_l$ | $`\binom{L_l}{2}(N_{l-1}-1)/q`$ |
| The query round on level $l$ | $`2^{-g_l}\big[((A_l-1)/n_l)^{t_l}+(t'_l+1)L_{l+1}/q\big]`$ |
| A fold of level $l\ge 1$ | $(B_l^{(1)}+2L_l)/q$ |
| A plain round of step 9 | $2/q$ |

*Proof.* After each challenge we define, from the transcript so far, a set of *candidates*, which are the tables that the prover might be holding. We call some of them *live*, meaning roughly that the current claim is true of them. The *true* values for a candidate are those that an honest prover would compute from it.

We choose the sets $`\mathrm{Bad}_i`$ so that, as long as no check has failed and no challenge has been bad, every live candidate has a live parent among the candidates before the challenge. Once a check has failed, $`\mathrm{Bad}_i`$ is empty. At the start, live will mean valid, and at the end, acceptance will mean that the last candidate is live. So the chain of parents leads from an accepted proof back to a valid witness.

*From $\varrho$ to $\gamma_0$.* Whatever the prover commits, the symbols of $u_0$ are bits, fixed before $\varrho$. The candidates are the bit tables $u$ whose rows form an element of $\Lambda(u_0)$. There are at most $L_0$ of them, and each is its own parent. A challenge is bad if it makes a candidate live that was not. So we count these challenges for one candidate, and multiply by $L_0$.

Before $\varrho$, live means valid. Until $(\eta,\theta,\rho)$ is drawn, a live candidate must satisfy (bits) as well as the conditions below, so a candidate that fails (bits) cannot become live before then.

- After $\varrho$, live means that $\sum\mathrm{eq}(r,\cdot)(a'b+c')=0$ and that (linear) and (public) hold. In a dot group the factors $`\mathrm{eq}(r_{<3},i')`$ cancel, so the group contributes $`\mathrm{eq}(r_{\ge 3},\xi')`$ times its error, which is also the weighted sum of its eight equal entries in $\mathrm{err}$. The whole sum is therefore $\widetilde{\mathrm{err}}(r)$. If $\mathrm{err}\ne 0$, this is a nonzero polynomial in $\varrho$ of degree below $2^{n_w}$, as in Lemma 3.
- After each $\xi_b$, live means that $\Gamma$ is the remaining weighted sum, and that the tables $\mathsf{L}$ and $W^{\mathrm{pub}}+\mathsf{x}$ vanish when folded at the challenges so far. Fix one condition that failed before the round. If it is the first, Lemma 10 leaves two challenges. A nonzero table leaves at most one, since either it does not involve this variable, or its fold has an entry that is a nonzero polynomial of degree at most 1 in $\xi_b$.
- After $\alpha_1$, live means that $\langle W,\Xi\rangle=\Gamma$. The difference of the two sides is a polynomial in $\alpha_1$ with five coefficients: the errors in $c_1,a_1,b_1$, then $\tilde{\mathsf{L}}(\xi)$, then the folded error in the public words. If the first three vanish, the check of step 2 makes the old $\Gamma$ true, so one of the last two is nonzero.
- In step 3, live means that $\Gamma$ is the remaining sum, which in the end is $\tilde{W}(\mathsf{s})\tilde{\Xi}(\mathsf{s})$. Lemma 10 applies.
- After $(\eta,\theta,\rho)$, live means that $\Theta+\eta\tilde{W}(\mathsf{s})=\eta w$, and nothing else. If $w\ne\tilde{W}(\mathsf{s})$, one $\eta$ fits each $(\theta,\rho)$. Otherwise the check of step 3 makes the old $\Gamma$ true, so it was (bits) that failed, and some $`\epsilon_{i,d}\ne 0`$. By Lemma 3, $\Theta$ is the extension at $`(\theta^{2^b})_{b<13}`$ of the table $`S_{\iota}(\epsilon_{i,d})`$ over $(\iota,i,d)$, and this table is nonzero except with probability $2^{-3(64-M)}$. Then $\Theta$ vanishes for fewer than $2^{13}$ values of $\theta$.
- After $\gamma_0$, live means that $`\sum_j\gamma_0^j(\mathsf{y}_j+\mathsf{y}_j^{*})=0`$. The verifier chose $`\mathsf{y}_7`$ so that $`\sum_{j<8}\mathsf{y}_j^{2^{7-j}}=(\eta w)^{128}`$, and raising to the power 128 is injective. So for a candidate that was not live, Lemma 4(a) gives $`\mathsf{y}\ne\mathsf{y}^{*}`$, and there are at most 7 roots.

*The challenge $z$.* Let $u^d$ be the interleaved word whose rows, indexed by $`e_{\mathrm{lo}}`$, are the packed rows $`\sum_iv_iu_0(i,d,e_{\mathrm{lo}})`$. The new candidates are the elements of $`\Lambda(\sum_d\mathcal{L}_d(z)u^d)`$, read as tables $f$ over $(e,y)$. Live means that $\Gamma=\langle\Omega,a_f\circ b_f+c_f\rangle+\langle\Omega',f\rangle$.

The bad set contains the exceptional values of Lemma 8. For each old candidate that is not live, it also contains the roots of $`H+H^{*}`$, where $`H^{*}`$ is that candidate's true polynomial. By Lemma 4(b), the coefficient of $`H^{*}`$ at $`\chi_{255}`$ is $`\sum\gamma_0^j\mathsf{y}_j^{*}`$, which differs from that of $H$. So $`H+H^{*}`$ is nonzero, and its degree is at most $255+510$.

For any other $z$, a candidate $f$ with full agreement set $\mathcal{S}$ comes from a tuple $(f^d)$ by Lemma 8. This tuple has entries in $F$, and we need bits. Lemma 5(c) supplies them: each row of $f^d$ packs four bit messages whose encodings agree with $u_0$ on $\mathcal{S}$. Together these form an old candidate $u$ with $f=U(z)$, which we take as the parent. By Lemma 4(c), $f$ is live if and only if $`H(z)=H^{*}(z)`$, and that forces $u$ to be live.

*Step 6.* After each round, live means that $\Gamma$ and $\Gamma'$ both equal their remaining sums. If a candidate is not live after $z$, then one of the two claims is false once $\Gamma'$ is split off. In each round, fix one false claim for each candidate that is not live. By Lemma 10 it turns true for at most 3 challenges, or for none if the round does not touch it.

The first $\kappa$ rounds also fold the oracle. There the new candidates are the list of the folded word, the bad set also contains the exceptional values, and each candidate is the fold of its parent. By Lemma 4(d), the remaining sums of the fold are the values of the parent's round polynomials at the challenge. After these rounds the candidates are the elements of $`\Lambda(\bar{u}_0)`$, and each is its own parent.

*The challenge $\alpha_2$.* Live now means that $\langle f_1,\Omega_1\rangle=\Gamma$. By Lemma 4(d),

```math
\tilde{a}_f(e^{*},g^{*})=\sum_y\tilde{\mathsf{A}}(g^{*},y)\tilde{f}(e^{*},y)+\tilde{\mathsf{a}}_0(g^{*}),
```

and likewise for $b$ and $c$. The true $\Gamma'$ is the sum over $`(e_{\mathrm{in}},y)`$ of $\tilde{\Omega}'\tilde{f}$, with the tile variables set to their challenges. So the difference of the two sides is a cubic in $\alpha_2$, whose coefficients are the errors in $c_2,a_2,b_2,\Gamma'$. If the first three vanish, the check of step 7 makes the old $\Gamma$ true, so for a candidate that was not live the fourth is nonzero.

*From one level to the next.* Before $u_l$ is sent, the candidates are the elements of $`\Lambda(\bar{u}_{l-1})`$. After $\zeta$ they are the tuples in $\Lambda(u_l)$. Interleaving the rows of such a tuple gives a level-$`(l-1)`$ message $f$, because $`N_{l-1}=2^{k_l}N_l`$. We call $f$ live if $`f\in\Lambda(\bar{u}_{l-1})`$ and $\langle f,\Omega_l\rangle=\Gamma$, and it is then its own parent. The challenge $\zeta$ is bad if two candidates have the same value $\hat{f}(\zeta)$, which happens at no more than $`N_{l-1}-1`$ points per pair. Otherwise at most one candidate $`f^{*}`$ has $`\hat{f}^{*}(\zeta)=\mathsf{y}_o`$. The queries have only this one to catch, which is why the main term of their error has no factor for the list size.

After the query round, live means that the updated claim holds. Suppose that $`f^{*}`$ exists and lies outside $`\Lambda(\bar{u}_{l-1})`$. Then its encoding agrees with $`\bar{u}_{l-1}`$ on at most $`A_{l-1}-1`$ symbols, and we call the indices *blind* if they all fall among these. Lemma 9 bounds the probability of that.

If the indices are not blind, a candidate that was not live violates the old claim, or the equation for $\zeta$, or else it is $`f^{*}`$ and violates the equation for some query. (At level 0, a symbol differs exactly when one of its 16 equations fails.) The coefficients are distinct powers of $\gamma$, so the candidate's error is a nonzero polynomial in $\gamma$ of degree at most $`t'_{l-1}+1`$. A challenge is bad if its grinding bits are zero, and either its indices are blind or its $\gamma$ is a root of such a polynomial.

The folds of level $l$ go as in step 6, where live now means that the inner product with the folded weights equals $\Gamma$. In step 9 the only candidate is the message $`f^{*}=f_{J+1}`$ that the prover sends. The same argument covers its query round, and Lemma 10 covers the last rounds.

*Extraction.* Acceptance says that $`f_{J+1}`$ is live at the end. If no challenge was bad, the chain of parents ends in a valid $u$, and $\mathcal{E}$ can follow it without list decoding. For $l=J,\ldots,0$, it encodes $`f_{l+1}\in\Lambda(\bar{u}_l)`$ and finds the set $\mathcal{S}$ on which this agrees with $`\bar{u}_l`$. It then interpolates every row of $u_l$ on $D_l+1$ points of $\mathcal{S}$, working over $\mathbb{H}$ at level 0. By Lemmas 8 and 5(c), all the parents on level $l$ agree with their words on $\mathcal{S}$. So this yields $f_l$, and at $l=0$ it yields $u$. Evaluation, interpolation and the change to the basis $\chi_p$ take quasi-linear time per row. $\square$

An honest prover can fail too, because the verifier rejects a few degenerate challenges, and because grinding may find no nonce.

**Lemma 11 (completeness).** Let $u$ be valid, $m_0\le 19$ and $J\le 4$. With uniform challenges, the honest proof is rejected with probability below $2^{-183}$.

*Proof.* The honest $u$ and its folds are candidates that agree with their oracles everywhere. By Lemma 4(a) and (b), the values that the verifier fills in for $`\mathsf{y}_7`$ and for the coefficient at $`\chi_{255}`$ are the true ones, so every claim in the proof of Theorem 1 holds. That leaves the tests on $\varrho$, on $z$ and on the $m_0$ challenges of plain rounds in steps 8 and 9. Together they fail with probability at most $(2+256+19)/q$. A nonce is missing with probability at most $e^{-256}$ per level. $\square$

## F. The work of verifier and prover

The weight tables in Section B are far too long for the verifier to write down. It needs only their extensions at single points, and we built the tables from products so that these would be cheap.

**Lemma 12 (verifier).** $V$ splits into two parts. One evaluates $\tilde{\Xi}(\mathsf{s})$, $`\tilde{\mathsf{m}}_0(g^{*})`$ and one value of $\tilde{\mathsf{M}}$, in time linear in the size of the public matrices. The other, $V'$, takes these three values as inputs. To get the values $`\bar{u}_0[x_j]`$, it computes one coefficient for each of the $2^{10+\kappa}$ rows, and makes $t_02^{14+\kappa}$ additions weighted by bits. Apart from that and from hashing, the number of products in $F$ that $V'$ makes is

```math
O\Big(t_0m_0+\sum_{l\ge 1}t_l(2^{k_l}+m_l)+N_J+\nu+n_w\Big).
```

*Proof.* Suppose that a table is a product over its variables, where a variable contributes the factor $`\mathsf{f}_0`$ at 0 and $`\mathsf{f}_1`$ at 1. Then its extension is $`\prod((1+r)\mathsf{f}_0+r\mathsf{f}_1)`$. The pairs of factors are $(1+a^{2^j},a^{2^j})$ for $\mathrm{eq}(a,\cdot)^{2^j}$, $(1,X^{2^{b+j}})$ for the table of powers of $X^{2^j}$, and $(1,s_b(Z))$ for $\mathrm{ten}(Z)$.

For each $j$, $\mathsf{w}^{2^j}$ is a sum of a bounded number of such products, since restricting to active gates takes a sum over six values of $\iota$ and one correction at $\mathsf{g}=15$. The table $\mathsf{w}^{\prime 2^j}$ is one such product times a table over 20 slots, and $\pi_j(z)$ is a fold of the 256 values $`\mathcal{L}_d(z)`$.

Folding is linear, so $`\tilde{\Omega}_{J+1}(r')`$ is the sum of the extensions of $\Omega_1$ and of the weights added to it, each taken at the challenges that follow it. Lemma 5(d) turns the 16 weights of a level-0 query into 16 tables that are products over their variables, combined with constants that do not depend on the query. $\square$

The argument is not succinct. The code at level 0 is over $\mathbb{H}$, so $n_0\le 2^{16}$ caps the length of a row, and a longer trace needs more rows. The opened columns, of $2^{14+\kappa}$ bits each, make up a fraction $t_0/(D_0+1)$ of the trace. For our shapes that is 0.8 to 0.9%.

On the prover's side, the embedded round seems to call for eight weighted sums of polynomials of degree 510, with weights in $F$. But we can write each polynomial as a string of bits, and sum each bit position separately. Squaring fixes bits, so once we have these sums for the first table of weights, squaring gives them for the other seven.

**Lemma 13 (three bits per gate).** For valid $u$, there are 3,072 bit tables $\epsilon(e,g)$ such that, for each $`j<8`$, the polynomial $`\sum\mathsf{w}^{2^j}P_{e,g}`$ is a fixed $F$-linear function of the values $\langle\mathsf{w},\epsilon\rangle^{2^j}$. That is three bits per gate. They are computed with arithmetic in $\mathbb{G}$ alone, after extending each $`U_{e,y}`$ once beyond its values on $\mathbb{G}$. Each sum $\langle\mathsf{w},\epsilon\rangle$ costs eight products in $K$ per six 64-bit words.

*Proof.* The field $\mathbb{G}$ has too few points to determine a polynomial of degree 510, so we add residues modulo quadratics. Let $`\mathcal{C}=\{\omega_x:128\le x<256\}`$. Then $`\prod_{c\in\mathcal{C}}(Y+c)=s_7(Y)+1`$, and so $`\prod_{c\in\mathcal{C}}(Z^2+Z+c)=s_8+1`$. The product $s_9=s_8(s_8+1)$ is squarefree of degree 512. So a polynomial of degree at most 510 is determined, linearly, by its 256 values on $\mathbb{G}$ and its 128 residues modulo $Z^2+Z+c$.

For $`P_{e,g}\in\mathbb{G}[Z]`$, a value has 4 coordinates over $`\mathbb{F}_2`$ by Lemma 1(c), and a residue has 16. This makes 1,024 + 2,048 bits for the 1,024 gates $(i,d)$, and each coordinate is one of the tables $\epsilon$. Their entries are bits, so $\langle\mathsf{w}^{2^j},\epsilon\rangle=\langle\mathsf{w},\epsilon\rangle^{2^j}$.

The residues of each $`U_{e,y}`$ are computed once. The matrices $\mathsf{A},\mathsf{B},\mathsf{C}$ act on $y$ over $`\mathbb{F}_2`$, so they act on each coordinate by the same word operations as on the trace itself. Lemma 3 gives the cost of a sum. $\square$

Once it has $z$, the prover gets $f_0$ in one pass over the trace, applying a binary matrix that maps 1,024 bits to the 192 bits of an element of $F$. The result has $2^{\nu-10}\cdot 13{,}312$ entries, and serves both as the sumcheck's table and as the folded message. For step 7, the vector $`\tilde{\mathsf{M}}(g^{*},\cdot)`$ comes from running the block's linear circuit backward.

## G. The noninteractive proof, against classical and quantum queries

Once challenges are hashed, an attacker can try many transcripts, and work on them in any order. The tweaks let us sort this out. Start from a call that yields a challenge, and follow the digests in its input back through the attacker's other queries. This recovers the circuit, messages and oracles that the challenge answers, and with them a bad set from Theorem 1. To cheat, the attacker must land in such a set, find a collision, or hit a digest that it has already used in an input.

We follow Section E of [the base system's page](../short-proofs/blake3-leaf-proof.md), where cells are called slots, and extend it to a circuit that the attacker chooses. The method is the *instability* argument of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166), which asks how likely one fresh answer is to change whether the attacker has won. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) supply the bound that turns this classical probability into a quantum one.

### The model

Let $\mathsf{T}$ be a fixed tier. For an input $I=(\mathsf{t},k,m)$, the bundle $`\mathcal{H}(I)=(h_{\mathsf{t},0}(k,m),h_{\mathsf{t},1}(k,m),\ldots)`$ collects a fixed number of output blocks. If $\mathsf{t}$ is a transcript tweak with squeeze counter 0, the bundle has a block for every value of that counter, enough for the longest challenge. Transcript tweaks with a nonzero counter have no bundle of their own, and a tweak outside transcripts uses only block 0 of its bundle. Our model makes $\mathcal{H}$ a random oracle on the tweaks of tiers $\mathsf{T}$ and 63, and these bundles partition the calls of those tiers. A query to one output block can be answered with one query to $\mathcal{H}$: if the query is quantum, prepare the other output registers in uniform superposition.

All other tweaks use the concrete function, so proofs of other tiers are ordinary data, apart from their circuit digests. Validity is the algebraic condition of Section B, and does not depend on $\mathcal{H}$.

A *database* $\Delta$ is a finite partial function from inputs to outputs, and the *digest* of an entry is its block 0. Let $\mathrm{Col}$ be the set of databases in which two entries have the same tweak and the same digest.

A call's tweak says where in a proof the call stands. So for each cell that holds a hash output, it fixes the tweak of the call that should have produced that output, the cell's *child tweak*. This has the same tier, except that the key cell of a transcript's first call has step 0 of tier 63 as its child. Within tier 63, the key cell of step $s$ has step $s+1$, if $s+1<2^{58}$. Different cells of a call have different child tweaks. The child relation has no cycles, since it runs down through transcript steps and then through either description steps or root steps, tree heights and leaf steps. So it defines a strict order $\prec$ on the finite set of tweaks.

For $\Delta\notin\mathrm{Col}$, a cell with content $c$ and child tweak $\mathsf{t}'$ is a *pointer* to the entry with tweak $\mathsf{t}'$ and digest $c$, if there is one. The *reading* $`\mathrm{read}_{\Delta}(I)`$ is $I$ together with all the entries that can be reached from it by pointers. Give each reading a set $\mathrm{Bad}(\mathrm{read})$ of outputs, of density at most $\varepsilon$. Let $\mathsf{P}$ consist of $\mathrm{Col}$ and of the databases with a *bad entry*, one with $`\Delta(I)\in\mathrm{Bad}(\mathrm{read}_{\Delta}(I))`$.

### Knowledge soundness

**Lemma 14 (instability).** Let $`I\notin\mathrm{dom}\,\Delta`$, let $O$ be uniform, and put $\Delta'=\Delta[I\mapsto O]$. If $\Delta\notin\mathsf{P}$, then $\Pr[\Delta'\in\mathsf{P}]\le\varepsilon+|\Delta|/2^{256}$. If $\Delta\in\mathsf{P}$, then $\Pr[\Delta'\notin\mathsf{P}]\le|\Delta|/2^{256}$.

*Proof.* A new entry cannot remove a collision, so let $\Delta\notin\mathrm{Col}$. Write $\mathsf{t}(I)$ for the tweak of $I$. Let $\mathcal{Z}$ hold the digests of the entries with that tweak, and the contents of the cells in $\Delta$ that have it as their child tweak. An entry contributes at most one element, since it has at most one such cell, and if it has one then its own tweak lies above $\mathsf{t}(I)$. So $|\mathcal{Z}|\le|\Delta|$.

If the digest of $O$ is outside $\mathcal{Z}$, then $\Delta'\notin\mathrm{Col}$ and no old reading changes, so an old entry is bad in $\Delta'$ exactly when it was bad in $\Delta$. The pointers from $I$ reach only tweaks below $\mathsf{t}(I)$. So its reading does not depend on $O$, and the new entry is bad with probability at most $\varepsilon$. $\square$

**Lemma 15 (database bound).** After $Q$ classical queries, $\Pr[\Delta\in\mathsf{P}]\le Q\varepsilon+Q^2/2^{257}$. After $Q$ quantum queries to the compressed oracle, the measured database is in $\mathsf{P}$ with probability at most $10Q^2(\varepsilon+Q/2^{256})$.

*Proof.* Classically, sample the oracle lazily and sum Lemma 14 over $|\Delta|=0,\ldots,Q-1$.

For quantum queries we use equations (3) and (4) of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). They bound the square root of the probability by a sum of *transition capacities*, one for each $k=1,\ldots,Q$. Each is the largest amplitude that one query can move into $\mathsf{P}$ from the databases outside it of size below $k$. Theorem 2.4 there bounds it by the maximum of $\sqrt{10\Pr[O\in\mathcal{O}]}$. Here $\mathcal{O}$ is contained in the set of answers that move $\Delta$ out of $\mathsf{P}$ if $\Delta\in\mathsf{P}$, and into $\mathsf{P}$ otherwise. Lemma 14 covers both cases. $\square$

[Lean](../../lean/recursion/verifier-trace-batch-prover) proves Lemma 14 and the classical half of Lemma 15, for any rule in which the cells of a call have different child tweaks and the child relation has no cycles.

**Theorem 2 (knowledge soundness).** Let $\varepsilon$ be the largest round error over the listed shapes. Let $k_V$ be the number of calls that $V$ makes on all the triples that the adversary outputs, description chains included. For each tier $\mathsf{T}$, an adversary with $q_A$ classical queries wins the game of Section A with probability at most

```math
Q\varepsilon+\frac{Q^2}{2^{257}},\qquad Q=q_A+k_V.
```

With $q_A$ quantum queries, it wins with probability at most

```math
10Q^2\Big(\varepsilon+\frac{Q}{2^{256}}\Big)+\frac{2k_V}{2^{256}},\qquad Q=q_A+2k_V.
```

*Proof.* Let $I$ be the last call of round $i$, and parse $`\mathrm{read}_{\Delta}(I)`$ as a prefix of an IOP transcript. The transcript chain gives $\mathsf{x}$, the messages and the earlier challenges. Step 0 of the description chain gives $n$, and steps $n$ to 1 give the padded description, and hence the circuit. The trees give the oracles, where a leaf whose path or chain is incomplete counts as the zero symbol. We ignore padding, and cells without a child.

Let $\mathrm{Bad}$ be the set of outputs whose challenge lies in $`\mathrm{Bad}_i`$ of that prefix. We leave it empty if the transcript or description chain is incomplete, if the description and $\mathsf{x}$ fail $V$'s initial tests, if they name a shape or tier other than that in the tweak of $I$, or if $I$ is not the last call of a round. A uniform output gives a uniform challenge, and the errors of Theorem 1 depend only on the shape. So the density is at most $\varepsilon$, which already accounts for grinding.

Run the adversary and then $V$. Suppose that the final database lies outside $\mathsf{P}$ and contains all of $V$'s calls with their answers, and take an accepted proof. As there are no collisions, each pointer along $V$'s chains and paths leads to $V$'s own call. So the prefixes extend one another to a single IOP transcript, with $V$'s circuit, messages and challenges, in which each opened symbol is the one read at that index. The IOP verifier accepts and no challenge is bad, so $\mathcal{E}$ returns a valid witness.

Classically the database is the log of queries, and Lemma 15 gives the bound. In the quantum game the extractor repeats $V$'s calls, which $Q$ counts. By Lemma 2.6 of [the same paper](https://eprint.iacr.org/2022/270), the measured database then contains them except with probability $2k_V/2^{256}$. $\square$

With $\varepsilon=2^{-128}$, the classical bound [reaches 1](../../code/recursion/verifier-trace-batch-prover/certificates.out) at $Q=2^{127.5}$ and the quantum bound at $Q=2^{62.3}$. With $\varepsilon=2^{-148}$ the two figures are $2^{128.5}$, where collisions of the 256-bit digests set the limit, and $2^{72.3}$.

In the quantum game the extractor runs the compressed oracle, which with plain gates takes time $O(Q^2)$ up to a polynomial in the lengths. So if an extracted witness is used to break an assumption on other tweaks that counts time, such as collision resistance in case (i) of Proposition 3, the assumption must hold at that time. Section E of [the base system's page](../short-proofs/blake3-leaf-proof.md) works out this cost.

The proof for a witness is not unique, since the prover may fill the cells without a child as it likes, and may use any nonce that works.

### What we assume of BLAKE3

The model asks BLAKE3 to act as a random oracle on these tweaks even under keys that the attacker chooses. This is [an assumption about the compression function](../systems/hash-modes.md), beyond what one assumes of the hash. For example, a tree node holds a digest in its key cell, so the attacker controls the chaining value. Our trees therefore need *free-start* collision resistance, in which the attacker picks the chaining values as well as the messages.

It may seem inconsistent to treat BLAKE3 as random in a proof about BLAKE3. The tiers are there to reconcile the two.

**Lemma 16 (tiers).** Let $h^{(\mathsf{T})}$ be given by the output blocks of $\mathcal{H}$ on tiers $\mathsf{T}$ and 63, and by the concrete compression function at all other counters. In a valid witness of an admissible circuit with $`\mathsf{x}_6=\mathsf{T}`$, every block output that the circuit reads is the value of $h^{(\mathsf{T})}$ on that block's inputs.

*Proof.* By Lemma 2 it is the value of the concrete function. Its counter has a tier below $\mathsf{T}$, where the two functions agree. $\square$

So the prover, the verifier and the relation of one tier all use one function, even if the circuit verifies proofs of its own shape. With one circuit per tier, admissibility is free: $`\mathsf{x}_6`$ and the tier of each wired counter are constants in linear constraints that exist anyway. A circuit that serves several tiers needs one more entry in each such constraint, and a comparison for each proof that it verifies.

Theorem 2 itself does not need admissibility. But we mean to replace $\mathcal{H}$ by BLAKE3 only for a fixed description of admissible circuits. An admissible circuit could still compute a compression in its arithmetic constraints, outside the blocks, and our merge circuits do not.

### Completeness

The same database argument bounds the probability that an honest prover fails, even on inputs that a classical attacker chooses.

**Lemma 17 (compiled completeness).** Let a classical adversary choose a description and a statement of tier $\mathsf{T}$ that pass $V$'s initial tests, and a valid witness. Let $Q$ bound its queries together with those of the honest prover, description chain included. With the shape as in Lemma 11, the honest proof is rejected with probability at most $Q2^{-183}+Q^2/2^{257}$.

*Proof.* In Lemmas 14 and 15, let $\mathrm{Bad}$ be the set of outputs whose challenge fails one of the tests in the proof of Lemma 11. Its density is at most $256/q=2^{-184}$. The prover's calls are in $\Delta$, so outside $\mathsf{P}$ no test fails.

The 8-byte nonce lies in the last call of its round. Group together the inputs that differ only in the nonce. When a group is first queried, all its outputs are fresh, so it lacks a working nonce with probability at most $`e^{-256}<2^{-184}`$. At most $Q$ groups are queried. $\square$

## H. Merging wallet proofs

Wallets make proofs in [the base system](../short-proofs/blake3-leaf-proof.md), unchanged. Its verifier has a *succinct part*, which leaves two claims about a public table that holds the matrices of all the system's circuits. Checking such a claim means reading a circuit's matrices in full, which is too much to do inside another circuit. So a merge does not check them, but *accumulates* them into one claim, which it passes upward (Section F there).

The witness of a *merge circuit* for $n_c$ wallet proofs holds a *registry key*, a digest that fixes all those circuits. For each wallet it also holds a statement, a proof and the two claimed values. The circuit does four things.

1. It checks that the succinct part accepts each wallet proof.
2. It reduces all the claims to a single claim $\mathrm{acc}$, by one sumcheck with hashed challenges.
3. It hashes the statements in a chain, to a value $\mathrm{stmt}$. The merge circuit fixes the wallet circuits that it allows, and the chain also takes words that say which one each proof is for.
4. It makes public a hash $\mathrm{Hd}$ of (registry key, $\mathrm{stmt}$, $\mathrm{acc}$), its own number $`\mathsf{x}_5`$, and the tier $`\mathsf{x}_6=1`$.

All its wired counters are tweaks of the base system, built from constants and the bits of query indices. So it is admissible, provided that those bits are constrained as Section B of the base system's page requires. The *outer verifier* recomputes $\mathsf{x}$ from the true registry key, $\mathrm{stmt}$ and $\mathrm{acc}$. It then runs $V$ on a fixed description, which lists the merge circuit under the number $`\mathsf{x}_5`$, and reads the table once to check $\mathrm{acc}$, after testing that it has the length that this circuit outputs.

**Proposition 3 (merging, given a witness).** Let $h$ be the concrete function on the tweaks of the wallet proofs. Assume that the merge circuit is correct, so that every valid witness satisfies items 1 to 4. Suppose that the outer verifier accepts and that the extractor returns a valid witness. Then this witness holds $n_c$ wallet proofs that the base system's full verifier accepts, and whose statements chain to $\mathrm{stmt}$, unless

- (i) it gives a collision in the chain $\mathrm{Hd}$, or
- (ii) its accumulation has a false input claim and a true output claim.

*Proof.* The description is fixed, so the witness is one for the merge circuit. By (public), its input to $\mathrm{Hd}$ hashes to the same value as the verifier's, and the two have the same length. If they differ, the last call at which they differ is a collision, which is (i). Otherwise the witness's output claim is $\mathrm{acc}$, which is true. Outside (ii) all the claimed values are then true, so the full verifier accepts each wallet proof. $\square$

A validator that computes $\mathrm{stmt}$ from its own list of $n_c$ statements and allowed circuits runs a chain with the same tweaks and length. So outside (i) its list is the one in the witness, unless the two chains give a collision.

### From one tier to the next

Theorem 2 bounds the probability that the extractor fails, treating only the wide proof's own tweaks as random. We would like to go on, bound (ii), and extract the wallets' witnesses. Both steps would treat as random the very calls that the merge circuit computes. Any two adjacent tiers conflict in this way, because the upper one reads outputs of the lower one. The difficulty is a general one: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for general computations that query the oracle.

So each tier adds one use of the random-oracle heuristic, and we prove no bound for the wallet proofs under a merge. The heuristic can fail. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack another protocol through a circuit that computes its own challenges, and [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to circuits that a program generates.

We still have to choose parameters, and there are two heuristic ways to count. Theorem 2 loses nothing in the number of proofs within a tier, so one could count each tier once, which loses about 2 bits. More cautiously, one could count a separate extraction for every proof, and add up their round errors. For $N$ proofs this leaves $128-\log_2N$ bits, which is 121 for 112 wallet proofs and 118 for 1,024. Against quantum queries the loss is half as large, and the 62.3 bits fall to 58.9 and 57.3.

The 128-bit shapes suit the first count, and the 148-bit shape is for the second. With wallet proofs that are also at 148 bits, it absorbs the added round errors for up to $2^{19}$ of them. This counts the collision term once, rather than once per proof; Section F of [the base system's page](../short-proofs/blake3-leaf-proof.md) works out both.

## I. Parameters

The table gives five shapes. Level 0 is written $(d,t,g)$, and later levels $(k,d,t,g)$. The first row is our *main shape*. The fourth grinds harder in order to open fewer columns, for the sake of Section K.

| Row | $\nu$ | $\upsilon,\kappa,n_w$ | Levels | $-\log_2\varepsilon$ | Verifier's calls | Proof, bytes |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 17 | 3, 2, 21 | (8,214,17), (4,8,216,15), (4,9,56,14), (4,7,41,12) | 128.10 | 33,125 | 2,099,248 |
| 2 | 16 | 3, 1, 20 | As in row 1 | 128.10 | 19,425 | 1,222,488 |
| 3 | 14 | 2, 0, 18 | (9,109,16), (4,9,110,14), (4,9,47,14) | 128.05 | 6,880 | 428,600 |
| 4 | 17 | 3, 2, 21 | (8,210,22), then as in row 1 | 128.17 | 32,587 | 2,064,944 |
| 5 | 17 | 3, 2, 21 | (8,233,17), (4,8,232,15), (4,9,63,14), (4,7,47,12) | 148.01 | 36,041 | 2,284,080 |

In the first four rows the thresholds are $A=\lceil\sqrt{nD}(1+2^{-10})\rceil$. In the last they are raised for as long as the query round keeps 148 bits. We find certificates by a search, check them in exact integers, and evaluate Theorem 1 in exact rationals, with one script for [the 128-bit shapes](../../code/recursion/verifier-trace-batch-prover/certificates.py) and one for [the 148-bit shape](../../code/recursion/verifier-trace-batch-prover/shape_148.py). The scripts count calls and bytes from Section B, and the prototype gives the same counts for the shapes that it runs.

Here are the codes and certificates of the main shape. The scripts print those of the others.

| Level | $n$ | $D$ | $A$ | $L$ | $\ell$ | Certificate $(\mathsf{m},\mathsf{b},\mathsf{h})$ | $\log_2B^{(\ell)}$ | Query round, bits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 54,784 | 26,623 | 38,228 | 221 | 255 | (231, 331, 13084207) | 50.0 | 128.10 |
| 0 | | | | | 1 | (231, 331, 51310) | 42.0 | |
| 1 | 55,296 | 26,623 | 38,407 | 220 | 1 | (228, 328, 50803) | 42.0 | 128.58 |
| 2 | 28,672 | 1,663 | 6,912 | 1,597 | 1 | (577, 2398, 921494) | 46.1 | 128.95 |
| 3 | 5,248 | 103 | 736 | 2,883 | 1 | (606, 4330, 1746763) | 44.5 | 128.27 |

In every shape the query rounds have the largest errors, and grinding supplies 12 to 22 bits of each. After them comes $z$, which has 138.0 bits in the main shape, 135.5 in row 3 and 148.9 in row 5. The other challenges of the main shape have at least 145.9 bits, with the weight keys at 148.2.

Those keys are one reason that the design does not stretch to round errors of $2^{-256}$, our [profile P2](../../conventions.md#security-bounds). Three 64-bit keys give at most $3(64-M)\le 156$ bits for $\nu\ge 17$, and the block, the field and the digests would all have to change too.

**Where the bytes go.** In the main shape, steps 0 to 7 take only 22,616 bytes and 387 calls, of which 287 hash the polynomial $H$. Most of the proof is level 0. A leaf there has 8,192 bytes, so it takes 128 calls, and its path takes 6 more. With the root chain and the drawing of the indices, level 0 takes $214(128+6)+107+7=28{,}790$ calls and $214\cdot 8{,}576$ bytes, which is 87% of both totals.

Besides hashing, $V'$ makes 55,727 products in $F$ in [the prototype](../../code/recursion/verifier-trace-batch-prover/wide.out), not counting the rows' coefficients or products by elements of $K$. The prover hashes all 54,784 leaves of level 0, which comes to 53.5 calls for each block of the trace. With the other levels, the trees and its mean grinding, it makes [about 7.8 million calls](../../code/recursion/verifier-trace-batch-prover/certificates.out). The circuit digest takes 426,000 to 789,000 calls for the circuits of Section J, or up to 0.08 s, once per circuit.

## J. Measurements

**Workload.** We take the merge circuit of Section H from the base system's code, and raise the number of wallet proofs. Each batch repeats three distinct hiding proofs for a demonstration circuit, a chain of steps along Merkle paths. There are three kinds of batch, with shapes and mean sizes from Section H of [the base system's page](../short-proofs/blake3-leaf-proof.md).

| Wallet proof | Calls that it proves | Size, kB | Calls to verify it |
| --- | --- | --- | --- |
| *Small* | 831 | 68 | 1,143 |
| *Large* | 1,983 | 89 | 1,466 |
| *Large, at 148 bits* | 1,983 | 100 | 1,646 |

A whole payment with stateless hash-based signatures takes 1,127 to 2,279 calls (Section J of [the page on ladder hypertrees](../signing/ladder-hypertree-signatures.md)), so the small proof falls short of that range, and the large one is within it.

For 112 small proofs, the merge circuit has 128,267 calls in 128,448 blocks, with 658,615 products and 63,448 dot groups. It stores about 861,000 matrix entries, which 16 copies of the wiring share. This leaves 23 blocks per wallet proof for the ledger's own work. The number of copies is a power of two that divides the batch. So a circuit that needed more room, and kept at least eight copies, would drop to 104 or 96 wallet proofs.

**Method.** We time both provers on one core of an Intel Xeon Platinum 8488C, with [one script](../../code/recursion/verifier-trace-batch-prover/run.sh). An entry is the median of five passes, each the median of five to nine warm runs, and passes differ by up to 12%. The wide prover uses GFNI and VPCLMULQDQ on 512-bit registers, which multiplies four pairs of words in an instruction, and the tuned witness phase below uses the latter. On these circuits the base system's prover uses no GFNI. It multiplies two pairs of words in an instruction in its encoder, and one pair elsewhere. [A second script](../../code/recursion/verifier-trace-batch-prover/tree.py) derives the comparisons and estimates from the unrounded times. It replaces the grinding of the timed runs by its mean, which is 1.5 ms for the main shape.

The witness phase runs the wallet proofs' verifiers and the accumulation outside the circuit. The base system has its own code for this, which takes 4.7 to 6.6 ms per wallet proof. Our *tuned* version handles only wallet proofs for one circuit, and writes the wired words and constraint values straight into the table from which the wide prover starts. Converting a witness of the base system's to that table takes 0.03 to 0.04 s at $\nu=17$.

### The wide prover

| Batch | $\nu$ | Calls proved | Proving, s | Tuned witness phase, s | Verifying, ms | Verifier's calls per wallet proof | Proof, MB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 14 small | 14 | 16,082 | 0.12 | 0.013 | 10 | 491 | 0.43 |
| 56 small | 16 | 64,161 | 0.25 | 0.057 | 11 | 347 | 1.22 |
| 112 small | 17 | 128,267 | 0.44 | 0.12 | 11 | 296 | 2.10 |
| 88 large | 17 | 129,218 | 0.46 | 0.13 | 19 | 376 | 2.10 |
| 72 large, at 148 bits | 17 | 118,694 | 0.46 | 0.11 | 18 | 501 | 2.28 |

The last batch uses row 5 of Section I with $n_w=20$. The verifier's times leave out the check of $\mathrm{acc}$, which takes 1.2 to 1.8 ms.

With 112 small proofs the prover spends 3.4 µs per block. Building and committing the trace is the largest step, at 1.4 µs. The wiring in steps 1 to 3 takes 0.44, the sums of Lemma 13 take 0.63, and computing $f_0$ and the first round on it takes 0.39. The other 0.53 go mostly to opening the commitment.

### The baseline

The baseline runs the base system's prover on the same merge circuits, with codes of rate about 1/2 and batches that fill its shapes. [A script](../../code/recursion/verifier-trace-batch-prover/baseline_shapes.py) chooses the number of queries by the base system's closed formula, in floating point and without certificates. These are the best shapes that we found.

The baseline can verify its own proofs, so we run three tiers of it, merging eight proofs at a time above the first. Let $T_i$ be the time of one merge at tier $i$. It includes the base system's own witness phase, whose share is in parentheses.

| Batch | $T_1$, s | $T_2$, s | $T_3$, s | Proof at tier 1; above it, kB |
| --- | --- | --- | --- | --- |
| 14 small | 0.52 (0.07) | | | 280 |
| 56 small | 2.16 (0.27) | 1.75 (0.39) | 1.84 (0.60) | 321; 265 |
| 44 large | 2.20 (0.27) | 1.92 (0.52) | 2.06 (0.76) | 321; 269 |
| 36 large, at 148 bits | 2.02 (0.24) | 1.99 (0.50) | 2.09 (0.71) | 332; 307–308 |

Charging $T_3$ for every tier from the third up, a large tree costs $(T_1+T_2/8+T_3/56)/n_c$ per wallet proof. For the last three batches this is 43, 56 and 64 ms. The tuned witness phase takes 1.1 ms per small proof and 1.4 to 1.5 per large one, and putting it into the first tier gives 39, 52 and 59 ms.

### Comparison

Without the witness phase, the baseline takes 29 to 30 µs per call, and the wide prover takes 3.5 on 112 small proofs. On equal batches, the wide prover is 3.8 times faster for 14 small proofs and 7.4 times for 56, with proofs that are 1.5 and 3.8 times larger. The baseline's proof is the cheaper one to verify in a circuit: its merge of 56 takes 100 calls per wallet proof, against 296 for the wide merge of 112. Outside a circuit it verifies in 21 ms, including the check of $\mathrm{acc}$.

At $\nu=17$ the wide prover needs about 1.0 GB of memory, and the tuned witness phase 0.27 to 0.36 GB. The baseline needs 2.3 to 2.4 GB with its witness phase included.

The tuned witness phase is cheap only while the public table is small. Its time grows with the wallet circuit's matrix. It also grows if a higher merge is to take proofs for different circuits, since that forces a longer accumulated claim. The check of each incoming wallet proof is a further cost on both sides, unless the witness phase reuses that run of the verifier.

**Other batch provers.** Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329), and [Setty](https://eprint.iacr.org/2026/1656)'s BinarySpartan also prove batches of BLAKE3 calls. Their published times are from other machines, so they give only a sense of scale. Flock's authors report 82,000 calls per second on one core of an Apple M4 Max, or 12 µs per call. Two more sets of runs include the witness, and are for independent calls at 100 bits. At each prover's best batch size, Setty's runs on 12 cores of an M4 Max come to 15 µs per call and core for Flock, and about 14 for BinarySpartan. [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) time Flock on one core of an AMD EPYC. In their Table 5 it takes 27 µs per call for $2^{11}$ calls, 18 for $2^{13}$ and 16 for $2^{17}$, with proofs of 379, 408 and 502 kB. The last verifies in 27 ms.

With the witness phase and at 128 bits, the wide prover takes 4.4 to 4.6 µs per call at $\nu=17$. With the tuned witness phase on both sides, a merge of the first tier costs 5.0 ms per small wallet proof against the baseline's 34.8, or 7.0 times less, and 6.7 against 45.3 for large ones, or 6.8 times less. For a whole tree we estimate 6.8 to 7.6 µs per call of the first tier. But their proofs grow slowly, while ours grow from 429 kB at $2^{14}$ calls to 2.1 MB at $2^{17}$.

## K. Above the first tier

This section is a sketch of the rest of a tree, outside the theorems above, with estimates of what it would cost.

### A sketch of a circuit that verifies wide proofs

Call the wide proofs that a circuit verifies its *children*. The hard part of verifying a child is computing the values $`\bar{u}_0[x_j]`$, which are weighted sums of the 1.8 to 15 million bits in its opened columns. The base system's prover cannot afford that. But the circuit has to hash those columns anyway, so the bits are already in its trace, and the sums are linear claims on committed bits. As we saw after Lemma 4, the embedded round can take in such a claim, if its weight is a table over $(i,d)$ times a table over $(e,y)$.

So lay out the calls that hash the columns with the child and the query in the index $(i,d)$, and the step of the leaf's chain in $e$. Four children with 210 queries each fit in the 1,024 places. The circuit makes public each child's $z$, $`e_{\mathrm{lo}}^{*}`$ and $\gamma$, which fix the weights. One more sumcheck, the *column step*, reduces the sums to a single value, and this enters step 4 as a third term.

A full design would have to meet at least these conditions.

- All the new public words stand in the first message. There are 48 beside the usual 8, and 12 more if the four children's sums are public.
- The three matrix values of Lemma 12 enter the transcript of the accumulation, together with the child's last transcript state.
- The child's circuit digest is part of the witness and is bound by $\mathrm{Hd}$, and its tier is wired into every counter (Lemma 16).
- The copies of the wiring are indexed by bits of $d$.
- Leaves at levels $l\ge 1$ are hashed as words, and trees take the bits of an index in groups of three. Both changes add work.

The fit is tight. Four children of the shape in row 4 of Section I need $4\cdot 32{,}587=130{,}348$ of the 131,072 blocks. The first tier spends 251 calls on $\mathrm{Hd}$, the statements and the accumulation, and 181 blocks on padding. The same overhead here would leave 292 to 473 blocks, before the new public words and the column step. That is under 120 per child, or less than the 134 calls of one level-0 query. If this is not enough, a merge takes three children, as it must at 148 bits.

### A whole tree

With four children per merge, a large tree has one upper merge for every three in the first tier. Row 4 grinds 22 bits, at 8.2 ns per trial, and adds about 30 ms net, so a merge of small proofs takes 0.47 s to prove. An upper merge has two further parts, which we estimate from measured steps. The column step has the form of step 3 and needs two more passes over the message bits, 4 of a block's 104 slots, so we allow 0.03 s. For the witness phase we allow 0.32 to 0.43 s.

That range comes from the base system, merging four proofs above its merge of 56 small ones. Its witness phase takes 0.22 s at tier 2 and 0.33 s at tier 3, and we add 0.10 s for the extra calls that wide children need, at the tuned phase's time per call. For large wallet proofs we scale as in the baseline's table, which gives 0.39 to 0.52 s, or 0.37 to 0.49 s at 148 bits. The estimates are in milliseconds per wallet proof.

| Wallet proofs | Children per upper merge | Proving | First witness phase | Conversion and column step | Upper witness phases | Sum | Gain over the baseline |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Small | 4 | 5.6 | 1.1 | 0.2 | 0.9–1.3 | 7.8–8.2 | 4.8–5.0 times |
| Large | 4 | 7.4 | 1.4 | 0.3 | 1.5–2.0 | 10.6–11.1 | 4.6–4.9 times |
| Large, at 148 bits | 3 | 9.7 | 1.5 | 0.4 | 2.6–3.4 | 14.2–15.0 | 3.9–4.2 times |

The gains have the tuned witness phase on both sides. The estimates assume full merges, and it takes 448 small proofs to fill a single upper one. If an upper merge at 128 bits holds only three children, they can have the shape in row 1. The same allowances then give 8.7–9.2 ms for small proofs and 11.9–12.6 ms for large ones, a gain of 4.1 to 4.5 times.

Tachyon aims at [tens of thousands of transactions per second](../../goals.md#r32). At 50,000 large wallet proofs per second and 128 bits, the wide tree would occupy about 540 cores, against about 2,600 for the baseline with the tuned witness phase. On both sides, checking the incoming proofs takes 142 more, or 48 with the tuned code. These counts scale the times of one job on one core, and leave out what parallel jobs lose by sharing caches and memory.

### The final proof

The base system reaches its final proof through two *wraps*, proofs that each verify a single proof and are smaller than it. Over its own root of 182 kB, the first wrap proves 3,159 calls (Section H of [its page](../short-proofs/blake3-leaf-proof.md)). The root of a wide tree takes about 33,000 calls to verify, along with the weighted sums of its opened bits, which the base system's circuits cannot afford. So a wide tree needs a further step before the wraps, which ends in a proof with the base system's commitment. [The variant with that commitment](../short-proofs/wide-aggregation-level.md) needs no such step. For the commitment of this page, the step is an open problem.

With the first tier alone, a validator would download 19 to 32 kB of proof per payment. A whole merged payment in Tachyon takes [0.77 kB](../../code/shared/tachyon-sizes) on chain, by our count.

### Merging two at a time

Tachyon merges proofs in pairs, and there the wide prover gains nothing. Two verifiers of the shape with $\nu=14$ fit in one proof of that shape, so a wide merge of two would have 429 kB, and we estimate 0.24 s for it. The base system's higher-rate merge of two (Section H of [its page](../short-proofs/blake3-leaf-proof.md)) takes 0.21 s in all in [our run](../../code/recursion/verifier-trace-batch-prover/baseline.out), and has 115 kB.

## L. Lean and the prototype

**Lean.** The protocol and its theorems are proved on paper, and Lean checks some of the general lemmas under them. [One folder](../../lean/short-proofs/johnson-correlated-agreement) has Lemma 7 for $\ell=1$ with slightly weaker constants (`bad_count`), the counting steps of Lemmas 6 and 9 (`johnson`, `stratified_count`), and the quadratic cases of Lemma 10 (`eq_round_sound`, `plain_round_sound`). The case $\ell=255$, which the embedded round uses, is on paper. [A second](../../lean/short-proofs/batch-keccak-prover) checks that the constants of Lemma 1 form an embedding (`rmfe_eval_points`). [A third](../../lean/recursion/verifier-trace-batch-prover) has Lemma 14 and the classical half of Lemma 15 (`into_P`, `out_of_P`, `database_bound`).

**The prototype.** [The code](../../code/recursion/verifier-trace-batch-prover) has the prover and verifier, the merge circuit with its witness phase, outer verifier and test of admissibility, the runs of the baseline, and the scripts for Sections I to K. A second verifier is written from Section B with full tables in place of the shortcuts of Lemma 12, and the two must agree on every test. They share the field, the hash, the constants, the parser, the block's forward maps, the byte layouts and the order of rounds. [The tests](../../code/recursion/verifier-trace-batch-prover/tests.out) compare the block with the `blake3` crate, and the verifiers' calls with Section I. They cover honest proofs, invalid traces and wiring, committed rows that differ from the trace, and changed proofs and statements. For each of the tests on $`\mathsf{x}_0`$ and the tier, the checks of steps 2, 3, 7 and 9, the roots, the grinding and the check of $\mathrm{acc}$, there is a false proof that this check alone refuses. One test runs the forgery from the end of Section B, which passes under the digest of the unchanged circuit and fails once the digest is recomputed.

## M. Related work

**Embeddings.** [Cascudo, Cramer, Xing and Yuan](https://eprint.iacr.org/2018/429) and [Block, Maji and Nguyen](https://eprint.iacr.org/2018/395) developed these embeddings for secure computation. Our packing of 4 by 256 is the concatenation in Lemma 5 of the first paper. [Escudero et al.](https://eprint.iacr.org/2023/173) and [Lin, Xing and Yao](https://eprint.iacr.org/2023/150) treat normalization.

Among proof systems, the closest use to ours is in Appendix A of [Limbo](https://eprint.iacr.org/2021/215), where instances over $`\mathbb{F}_2`$ are embedded only for the check. [Kales and Zaverucha](https://eprint.iacr.org/2022/588) combine an embedding with interpolation and a test at a random point, as we do, but have the prover supply the embedded products. [Cascudo and Giunta](https://eprint.iacr.org/2021/694) and [Bootle, Chiesa, Guan and Liu](https://eprint.iacr.org/2022/1056) bring embeddings to IOPs. They send the embedded witness as an oracle and test that it lies in the right subspace, the test that Lemma 5(c) spares us. [Ron-Zewi and Rothblum](https://eprint.iacr.org/2021/1673) and [Athamnah, Ron-Zewi and Rothblum](https://eprint.iacr.org/2025/1269) get provers of linear size for Boolean circuits from a related pair of ideas, multiplication codes and code switching.

**Cheap first rounds.** Several works share the aim of [Gruen](https://eprint.iacr.org/2024/108)'s univariate skip, to keep more of a sumcheck's work in a small field. [Holmgren and Rothblum](https://eprint.iacr.org/2022/994) earlier opened a sumcheck with one polynomial of high degree over a small field, for Boolean circuits with a repeated substructure such as batches of hashes. Our steps 4 to 7 follow the outline of [Flock](https://eprint.iacr.org/2026/1329) for a batch of one circuit, a zerocheck and then a linear check. [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) describe Flock's skip of six variables. [Hu et al.](https://eprint.iacr.org/2025/717) pack a logarithmic number of parallel instances into one variable of a GKR proof, few enough to handle by lookup tables. [Wei et al.](https://eprint.iacr.org/2025/719) couple several instances in each round, and so avoid multiplying in an extension of a small prime field. [Liu and Zhang](https://eprint.iacr.org/2025/594) adapt the sumcheck to towers of fields. [Bagad, Dao, Domb and Thaler](https://eprint.iacr.org/2025/1117) and [Dao et al.](https://eprint.iacr.org/2026/587) speed up sumchecks on small values, and [Setty](https://eprint.iacr.org/2026/1656) brings such techniques together over binary fields. Our eight sums are akin to the claims along a Frobenius orbit in Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe.

**The commitment.** The level-0 code, and testing it a whole symbol at a time, follow [Diamond and Posen](https://eprint.iacr.org/2023/1784). The later levels follow [Ligerito](https://eprint.iacr.org/2025/1187), whose section 5 uses one challenge for both the sumcheck and the fold of the rows, as we do in the first $\kappa$ rounds of step 6. WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), is a close relative. Its section 4.2.1 shows that mutual correlated agreement preserves list decoding, as the second half of Lemma 8 does for interleaved words. Like step 8, WHIR singles out one candidate by a value at a random point. [Flock](https://eprint.iacr.org/2026/1329) takes Ligerito to the Johnson regime with grinding. [Gurkan, Novakovic and Rothblum](https://eprint.iacr.org/2026/310) also accept larger proofs for a faster prover, by using codes that are cheaper to encode. The stratified queries and keyed ternary trees come from the base system.
