# A zero-knowledge proof for bit circuits with three challenges

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, an aggregator replaces many wallets' proofs with a single one, by recursion over curves. Hash-based proofs can recurse too, but a circuit that computes its own Fiat–Shamir challenges leaves the random-oracle model, so [extraction is usually assumed](../../07-recursion.md). One way around this is to have [validators derive the challenges outside the circuit](../recursion/native-challenge-aggregation.md). Extraction then becomes a theorem, but each transaction must leave a *stub* on chain, with one digest for each challenge of its proof. The ten-message proof that we built for that purpose has ten challenges, and leaves 348 bytes.

We give an interactive oracle proof (IOP) for bit circuits that has only three challenges, for a stub of 96 bytes. What its verifier reads grows roughly as the cube root of the circuit's size, and it is perfectly zero knowledge against an honest verifier. It saves rounds by using polynomial division where other proofs use sumcheck. The price is a larger upload, and more work for the wallet and the aggregator. For a statement of about 2,000 BLAKE3 compressions, our prover takes 0.8 s on one core, and the upload is 150 kB.

## The idea

Start from Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The prover lays out its witness as a matrix, encodes each row with a Reed–Solomon code, and commits to the columns. A challenge picks a random combination of the rows, the *fold*, which the prover sends. Another challenge opens a few columns to check it. For $N$ entries, the fold and the columns each have length about $N^{1/2}$. [Gvili, Scheffler and Varia](https://eprint.iacr.org/2021/121) tailor Ligero to Boolean circuits, and [Feneuil and Rivain](https://eprint.iacr.org/2025/1085) build a related proof for small statements.

To do better, the prover can lay out the fold as a second matrix, commit to that, and fold again. The verifier now reads columns of two matrices and the second fold, each of length about $N^{1/3}$. [Bootle, Chiesa and Groth](https://eprint.iacr.org/2020/1426) fold repeatedly in this spirit, as do [Novakovic and Angeris](https://eprint.iacr.org/2025/1187) in Ligerito.

Two folds and a last opening already take three challenges. So every other check has to ride along with them:

| Round | The prover sends | The challenge picks |
|-|-|-|
| 1 | The first matrix: the witness, and quotients that show that its gates hold | The first fold, and weights that batch all constraints |
| 2 | The second matrix, which holds the first fold, and two short polynomials | The second fold, and columns of the first matrix |
| 3 | The second fold, and one combined quotient | Columns of the second matrix |

Three things make this fit.

**The gates need no round of their own.** Let the circuit be many parallel copies of one small circuit. We call them *lanes*, and give each a row. Take one gate, $w_1w_2=w_3$, and interpolate each of its wires across the lanes, to get polynomials $W_1,W_2,W_3$. The gate holds in every lane exactly when $W_1W_2-W_3$ is divisible by the polynomial that vanishes at the lanes' points. The verifier can test that at a random point $r$, and the values $W(r)$ are a combination of the rows: they are the fold.

It is usual to draw a challenge that merges all the gates, and then to commit to one quotient. We save that round by putting every gate's quotient in the first message. This is affordable for bits, because $s$ bit gates pack into one gate over $\mathrm{GF}(2^s)$.

**A remainder does the summing.** The verifier needs only one weighted sum of all the quotients' coefficients. We interleave the coefficients, $e$ sequences to a row, so that this sum appears in a remainder modulo $X^e+\tau$, for a random $\tau$. A division, unlike a long sum, can be checked one column at a time.

**Squaring separates packed bits.** The first matrix holds $s$ bits to a symbol, but the gates need the fold of each bit on its own. Take $s=2$, so that lane $l$ has a symbol $`U_l=b_l+\beta b'_l`$ in $\mathrm{GF}(4)$. With weights $\omega_l$ from a large field, the prover claims two folds, $F=\sum_l\omega_lb_l$ and $`F'=\sum_l\omega_lb'_l`$. Folding the symbols gives the verifier just one equation for these two values. But in characteristic 2, squaring is additive and leaves bits alone, so the same symbols give a second:

```math
\sum_l\omega_lU_l=F+\beta F',\qquad\sum_l\omega_lU_l^2=F+\beta^2F'.
```

Together they determine $F$ and $F'$. In general, repeated squaring turns one opened column into $s$ claims about the first fold. Each says that a committed polynomial takes some value at some point, and a quotient proves that with no further round.

## What it gives, and what it costs

The IOP's guarantees need no assumption and no bound on the attacker. Theorem 1 bounds its knowledge error round by round, and Theorem 2 shows that it is zero knowledge. For $N$ gates and round errors of $2^{-\lambda}$, with $\lambda\le N^{1/3}$, the verifier reads $O(\lambda(\lambda+\log N)N^{1/3})$ bits and does $O(\lambda N\log N)$ field operations (Proposition 5). Sending the first fold in the clear gives a larger variant with only two challenges (Corollary 3).

Section F compiles the IOP into a *wallet proof*, made of the stub and a *body*. The wallet uploads both. An aggregator checks many bodies inside one *final proof*, and then drops them. Here are the costs for a statement of about 2,000 *hash calls*, each one BLAKE3 compression. We measure the lines for three challenges with [our prover and verifier](../../code/short-proofs/three-coin-bit-iop/full/), on one core of an Intel Xeon 8488C, and compute those for two challenges. The last line is from [the ten-message proof's page](../recursion/native-challenge-aggregation.md), on the same processor.

| Proof | Level | Stub (bytes) | Body (kB) | Hash calls to check it | Wallet's time (s) | Wallet's memory (MB) |
|-|-:|-:|-:|-:|-:|-:|
| Three challenges | 100 | 96 | 150 | 2,920 | 0.78 | 90 |
| Three challenges | 128 | 96 | 201 | 3,940 | 0.83 | 87 |
| Two challenges | 100 | 64 | 346 | 5,940 | | |
| Two challenges | 128 | 64 | 459 | 7,880 | | |
| Ten messages | 130 | 348 | 120 | 1,760 | 0.44 | 49 |

At *level* $\lambda$, a cheater's attempt at any one round succeeds with probability at most $2^{-\lambda}$. This counts up to 20 bits of proof of work, or *grinding*, that the wallet does in each round. Unlike the IOP, the wallet proof hides its witness only computationally, since it relies on salted hashes (Theorem 6(d)).

Compiled in our way, ten challenges would leave 320 bytes, so three shorten the stub by a factor of 3.3. The whole saving is smaller, because the final proof also stays on chain. For the ten-message proof and a block of 910 transactions, its computed size is 237 kB, or 260 bytes for each. Ours would have more to prove. At a similar level the aggregator hashes more than twice as much, and for each body it does [15.6 million field products](../../code/short-proofs/three-coin-bit-iop/full/check.out), where the ten-message proof needs [703 products](../../code/recursion/native-challenge-aggregation/prover/check.out). We know no cheap way to do those inside a circuit.

The bounds for the compiled proof cover classical attackers, with the challenges from a random oracle. Given an extractor for the final proof, Theorem 6 extracts the wallets' witnesses, by a reduction to collision resistance that rewinds the attacker. Rewinding is lossy. Assuming 256-bit hashes of generic strength, and leaving out the final proof's own error, the reduction guarantees 57 and 60 [bits](../../conventions.md#security-bounds) for three challenges at the two levels.

A second bound needs no rewinding, and guarantees 97 and 125 bits. It applies when the bodies are shown, and all of the proof's hashes are random oracles that the statement does not evaluate.

Both bounds tolerate a few messages with the same digest, so the digest hash need only resist multicollisions. Relying on that, we can cut the digests from 32 bytes to 21, for a stub of 63 bytes. This costs one bit of the first bound, but lowers the second to 88 and 92.

The theorems are argued on paper, and Lean proves some of their algebraic steps (Section I). The statements that we cost are hash calls whose counter, length and flag words are fixed, joined by linear constraints. A whole payment would need more kinds of gate than we count.

## A. Definitions and tools

All fields have characteristic 2, so we write $+$ for $-$. A *Laurent polynomial* $R$ may have negative exponents, and $R[n]$ is its coefficient at exponent $n$. The letters in the tools below, and in Proposition 5, are local to them.

In round $i$ of an IOP, the prover sends a string $\Pi_i$, its *oracle*, and the verifier answers with a uniform *challenge* $\rho_i$. At the end the verifier reads a few positions, which are fixed by the instance $\mathbf{x}$ and the challenges. Data sent in the clear count as one position that is always read.

Under Fiat–Shamir a cheating prover can retry any one round, so soundness is measured round by round. We think of the cheater as doomed until a lucky challenge lets it escape. Section F also needs the witness to be readable from the first message alone.

**First-message round-by-round knowledge soundness.** An IOP has this property, with errors $\varepsilon_i$, if there are a deterministic decoder $\mathsf{Dec}(\mathbf{x},\Pi_1)$, which returns a witness or $\bot$, and a labeling of partial transcripts as *doomed* or *alive*, such that:

- the empty transcript is doomed;
- the verifier rejects every doomed full transcript;
- if $\mathsf{Dec}$ returns $\bot$, a doomed prefix extended by any $\Pi_i$ becomes alive with probability at most $\varepsilon_i$ over $\rho_i$. We call this its *escape probability*.

*Grinding* makes retries more expensive. With $b_i$ grinding bits, the prover must try about $2^{b_i}$ nonces for each draw of challenge $i$. The *level* is the largest $\lambda$ with $\varepsilon_i2^{-b_i}\le 2^{-\lambda}$ for all $i$.

**Perfect special honest-verifier zero knowledge.** For every valid pair of instance and witness, and every choice of challenges, the distribution of everything that the verifier reads can be sampled efficiently from the instance and the challenges.

Folding is sound because of *mutual correlated agreement*. If a random combination of words equals a low-degree polynomial on a large set, then almost always each of the words equals one on that same set. We use the bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (their Lemma 5.3, and Theorem 5.12 for two words), of which we write out [a short proof](johnson-correlated-agreement.md). Its condition $A^2>nD$ is the Johnson bound.

**Fact M (mutual correlated agreement).** Take $n$ distinct points of a field, words $`u_0,\ldots,u_{\ell}`$ on them with $\ell\ge 1$, and integers $2\le D\le A\le n$ with $`D<n`$ and $A^2>nD$. Call $\gamma$ *bad* if $\sum_i\gamma^iu_i$ equals a polynomial of degree below $D$ on a set of at least $A$ points on which some $u_i$ equals no such polynomial. The number of bad values is at most

```math
\mathcal{M}(n,D,A,\ell)=\frac{8}{3}\cdot\frac{\ell n^2(\mu+\frac{1}{2})^3}{D-1},
```

where $\mu\ge 3$ is the least integer with $A\ge(1+\frac{1}{2\mu})\sqrt{n(D-1)}$.

At such low agreement, one word can be close to several polynomials. Their number is small, because two of them share few points.

**Lemma 1 (Corrádi).** Let $L$ subsets of an $n$-set have size at least $A$ and pairwise intersections of size at most $D$, with $A^2>nD$. Then $L\le n(A-D)/(A^2-nD)$, and $L\le 1$ if $2A>n+D$. We write $\mathrm{Cor}(n,D,A)$ for the smaller bound that applies.

*Proof.* Shrink the sets to size $A$, and let $c_x$ count the sets that contain $x$. Then $\sum c_x=LA$ and $\sum c_x^2\le LA+L(L-1)D$. Cauchy–Schwarz gives $L^2A^2/n\le LA+L(L-1)D$, so $L(A^2/n-D)\le A-D$. Two sets meet in at least $2A-n$ points, which gives the second bound. ∎

**Lemma 2 (three standard facts).**

(a) Cut $n$ points into $t$ equal parts, the *strata*, and draw one uniform point in each. All $t$ lie in a fixed set $S$ with probability at most $(|S|/n)^t$.

(b) For a $\mathrm{GF}(2)$-basis $`\beta_0,\ldots,\beta_{s-1}`$ of $\mathrm{GF}(2^s)$, the matrix $`(\beta_u^{2^j})_{j,u<s}`$ is invertible.

(c) A nonzero polynomial of degree at most $d_i$ in its $i$-th variable vanishes at independent uniform points of sets $S_i$ with probability at most $\sum_id_i/|S_i|$.

*Proof.* (a) The probability is the product of the densities of $S$ in the strata. Their mean is $|S|/n$, so the inequality of arithmetic and geometric means applies. (b) If $\sum_jy_j\beta_u^{2^j}=0$ for all $u$, then the additive polynomial $\sum_jy_jX^{2^j}$ has $2^s$ roots. Its degree is at most $2^{s-1}$, so it is zero. (c) This is the Schwartz–Zippel lemma, by induction on the variables. ∎

[Lean proves](../../lean/short-proofs/three-coin-bit-iop) Lemma 1 and Lemma 2(a) and (b).

## B. The protocol

Our running example is the first line of the table of costs: 2,016 hash calls at level 100. Section H lists its parameters.

### Fields and domains

Bits are packed into a small field $\mathbb{K}=\mathrm{GF}(2^s)$, with $\mathrm{GF}(2)$-basis $`(\beta_u)_{u<s}`$. The verifier draws most of its random elements from an extension $\mathbb{F}$ of degree $c\ge 2$, whose elements have $f=sc$ bits. We write $\mathbb{F}^{\circ}$ for the elements of degree exactly $c$ over $\mathbb{K}$. Two random elements, whose error terms are large, come from a field $\mathbb{E}$ of degree $`\phi\in\{1,2\}`$ over $\mathbb{F}$, and *coordinates* refer to a fixed $\mathbb{F}$-basis of $\mathbb{E}$. In the example the three fields have 18, 108 and 216 bits.

The $m$ lanes are named by distinct points $h_1,\ldots,h_m\in\mathbb{K}$. These have the vanishing polynomial $Z(Y)=\prod_l(Y+h_l)$ and the Lagrange polynomials $B_l(Y)$.

The rows that hold bits will be polynomials in a fixed $\pi\in\mathbb{K}[X]$ of degree $\eta\ge 1$. A first reading can take $\pi=X$. The example takes $\pi=X^2+X$, so that such a row has one value at $x$ and $x+1$, and needs half the storage.

The first matrix is encoded on a set $`\mathcal{D}_1`$ of $n_1$ nonzero points of $\mathbb{K}$ with $\pi(x)\ne 0$. It is cut into $t_1$ equal strata, such that points of different strata have different values of $\pi$. The second is encoded on a set $`\mathcal{D}_2`$ of $n_2$ points of $\mathbb{F}\setminus\mathbb{K}$, cut into $t_2$ equal strata. The verifier will open one column in each stratum.

### The relation

The witness is a box of bits, with one side for each fold and one for the row that is left. An *assignment* is a bit array $w[l,i,v]$, for lane $l$, *cell* $i$ and *wire* $v$. A lane has $m_2=sa$ cells, in a fixed bijection $i\leftrightarrow(u,i')$ with $`u<s`$ and $`i'<a`$. A cell has $k_2\ge 2$ wires, so a lane packs into $k=ak_2$ symbols of $\mathbb{K}$.

The example has 336 lanes of 54 cells of 1,035 wires. A lane holds six hash calls, and a call takes eight cells: one for its inputs, and one for each of its seven rounds. A round reads its own wires, the end of the previous round, and the message. The general relation keeps just that pattern.

The cells $`i<m_1\le m_2`$ are *used*. A used cell has a *type* $\mathrm{ty}(i)$, and two neighbors $`\mathrm{pv}(i),\mathrm{ms}(i)<m_2`$, for "previous" and "message". Its constraints sit in *slots*, which are pairs $p=(p_0,p_1)$ with $`p_0<p^{*}`$ and $`p_1<a_0`$. For each type and slot there is a polynomial $`\Phi_{\mathrm{ty},p}`$ over $\mathbb{K}$. It reads the wires of the cell, the top $P_t$ wires of $\mathrm{pv}(i)$ and the bottom $P_b$ wires of $\mathrm{ms}(i)$, where $P_t,P_b\le k_2$. We write $`\Phi_{i,p}`$ for $`\Phi_{\mathrm{ty}(i),p}`$ on the wires that cell $i$ reads.

Fix a degree $d\ge 2$. Each of these polynomials is of one of two kinds, and $[\mathrm{copy}]$ stands for 0 at the first kind and 1 at the second.

- A *gate* has degree at most $d$, and must vanish. If the $g_u$ are polynomials over $\mathrm{GF}(2)$, then $\sum_u\beta_ug_u$ vanishes on bits exactly when all the $g_u$ do. So one slot holds $s$ bit gates, with no challenge needed to batch them.
- A *copy* has degree at most 1, and exports a value from its lane, such as $s$ packed bits. Its value in lane $l$ is the *copy symbol* $C[l,i,p]\in\mathbb{K}$.

Lanes are joined to one another, and to public values, by the *glue*. This is a system of linear constraints $`(\Gamma C)_{\iota}=\mathbf{x}_{\iota}`$ on the copy symbols, for $\iota=1,\ldots,N_g$. Both the matrix $\Gamma$ and the instance $\mathbf{x}$ are over $\mathbb{E}$.

A *witness* for $\mathbf{x}$ is an assignment on which every gate vanishes in every lane and the glue holds.

For zero knowledge we set aside a block of $\lceil t_1/a\rceil$ consecutive wire indices $v$, which no $\Phi$ reads. These are the *tail wires*. In the example they are 11 of the 1,035.

### Round 1: the bits and the quotients

The first matrix has rows that hold bits, rows that hold the gates' quotients and the copies, and two masking polynomials. The packing of gates, the masks, the treatment of the glue and the outline of the soundness proof come from Section B of [our two-challenge proof with an encrypted witness](../recursion/registered-escrow-leaves.md).

**Bit rows.** There are $m$ *lane rows* and $f$ *mask rows*, and each such row $U$ has bits $`\mathrm{bit}_U[i,v]`$. The lane rows hold $w$, with uniform bits on the tail wires. The mask rows are uniform, and are indexed by pairs $(j,u')$ with $`j<c`$ and $`u'<s`$. The same bits give polynomials in two directions, along a row and across the rows:

```math
U(X)=\sum_{v<k_2,\ i'<a}\pi(X)^{av+i'}\sum_{u<s}\beta_u\,\mathrm{bit}_U[(u,i'),v],\qquad W_{iv}(Y)=\sum_U\omega_U(Y)\,\mathrm{bit}_U[i,v].
```

The prover encodes $U(X)$, each of whose coefficients packs the same wire of $s$ cells. The gates are applied to the $`W_{iv}(Y)`$. The weight $\omega_U$ is $B_l$ for lane $l$, and $`ZY^j\beta_{u'}`$ for the mask row $(j,u')$. So $`W_{iv}\in\mathbb{K}[Y]`$ has degree below $m+c$. The masks vanish at the lanes' points, which leaves $`W_{iv}(h_l)=w[l,i,v]`$.

**Symbol rows.** Substitute the $`W_{iv}`$ into a constraint. Let $`\Phi_{i,p}^{*}`$ be the quotient $`\Phi_{i,p}(W)/Z`$ for a gate, and $`\Phi_{i,p}(W)`$ itself for a copy. For a witness, both lie in $\mathbb{K}[Y]$. The prover will commit to their coefficients, in a basis that makes the copy symbols visible.

For each $p_0$, fix $I\ge 1$ and $J\ge 0$ such that $(I+1)m+J\le d(m+c)+1$, and $`Im+J>\deg\Phi_{i,p}^{*}`$ for all $i$, $p_1$ and all values of the bits. Here the degree is that of a rational function. It is at most $d(m+c-1)-m$ for a gate and $m+c-1$ for a copy, so such a choice exists. The polynomials $`\chi\in\{Z^jB_l:j<I\}\cup\{Z^IY^j:j<J\}`$ are a basis for the degrees below $Im+J$, and we write

```math
\Phi_{i,p}^{*}=\sum_{\chi}\mathrm{co}[i,p,\chi]\,\chi.
```

For a copy, evaluating at $h_l$ gives $\mathrm{co}[i,p,B_l]=C[l,i,p]$.

Giving each pair $(p_0,\chi)$ a row of its own would make the columns far too tall, since the example has about 30,000 such pairs. So we interleave many of them in one row. Fix $e\ge 2$ with $\gcd(e,2^s-1)=1$, and a row length $`k^{*}\ge\max(\eta k,\ ea_0m_1,\ e(t_1+1))`$. There are $n_Q$ *symbol rows* $Q\in\mathbb{K}[X]$, of degree below $`k^{*}`$. For $`j<e`$, *strand* $j$ of $Q$ is the sequence of coefficients $Q[en+j]$. A fixed injective map sends each pair $(p_0,\chi)$ to a strand $(Q,j)$ with $`j<e-1`$, which holds

```math
Q[e(a_0i+p_1)+j]=\mathrm{co}[i,p,\chi].
```

Strand $e-1$ of every row is uniform, to hide the others, and all remaining coefficients are 0. The example has $e=127$ and 244 symbol rows.

Fix $P\ge 1$ such that every copy symbol that the glue reads sits at an exponent below $P$. We write $\Gamma[\iota;Q,n]$ for the coefficient, in glue constraint $\iota$, of the copy symbol at exponent $n$ of $Q$, or 0 if there is no such symbol. Put $`D=k^{*}+P`$.

**Masks.** The polynomial $M'\in\mathbb{E}[X]$ is uniform of degree below $D$, with $M'[P-1]=0$. The polynomial $`M''=\sum_{0<j<e}X^jM''_j(X^e)\in\mathbb{F}[X]`$ is uniform of degree below $`k^{*}`$, with strand 0 equal to zero. Number the rows $U$, $Q$ and $M''$ as $`R_1,\ldots,R_{N_0}`$, so that $N_0=m+f+n_Q+1$.

The prover sends the oracle $\Pi_1$. Its column at $`x\in\mathcal{D}_1`$ holds the values of all $U$ and $Q$, which must lie in $\mathbb{K}$, of $M''$, in $\mathbb{F}$, and of $M'$, in $\mathbb{E}$. Challenge 1 has six parts. Here and later, all parts of all challenges are uniform and independent.

| Part | Drawn from | Its job |
|-|-|-|
| $r$ | $\mathbb{F}^{\circ}$ | Folds the lanes |
| $\tau$ | $\mathbb{F}\setminus\mathbb{K}$ | Batches the constraints over $i$ and $p_1$, along a strand |
| $\kappa$ | $`\mathbb{F}^{*}`$ | Batches them over $p_0$, across strands |
| $\psi$ | $`\mathbb{F}^{*}`$ | Weights the mask $M''$ |
| $\theta$ | $`\mathbb{E}^{*}`$ | Batches the glue |
| $\gamma$ | $`\mathbb{E}^{*}`$ | Combines all rows, to test that they are close to polynomials |

### Round 2: committing to the fold

From the fold $`W_{iv}(r)`$, one can evaluate every constraint at $r$ and add up the results with random weights. The symbol rows should give the same total, and a remainder extracts it from them.

Take $e=3$ and a row $Q=Q_0(X^3)+XQ_1(X^3)+X^2Q_2(X^3)$. Modulo $X^3+\tau$ it becomes $Q_0(\tau)+XQ_1(\tau)+X^2Q_2(\tau)$, so each strand has been summed with powers of $\tau$. If we first multiply the row by $X^2/\tau$, the strands rotate, and $Q_1(\tau)$ lands in the constant coefficient. By adding such multipliers we can collect any combination of the strands there. The interleaving is that of [Gabizon and Williamson](https://eprint.iacr.org/2021/1167) in fflonk, and [Eagen and Gabizon](https://eprint.iacr.org/2025/385) fold by this division in Mercury.

In general, give the strand of $(p_0,\chi)$ the weight $\alpha=Z(r)\chi(r)\kappa^{p_0+1}$, and every other strand the weight $\alpha=0$. Each symbol row gets two multipliers, $\nu_Q$ for the strands and $\mu_Q$ for the glue:

```math
\nu_Q=\alpha_{Q,0}+\sum_{0<j<e}\alpha_{Q,j}X^{e-j}/\tau,\qquad\mu_Q=\sum_{0\le n<P}X^{P-1-n}\sum_{\iota}\theta^{\iota}\Gamma[\iota;Q,n].
```

The second lists the glue's weights in reverse order, so that one coefficient of $\mu_QQ$ is an inner product with the row. Put $N=\sum_Q\nu_QQ+\psi M''$ and $\mathrm{rem}=N\bmod(X^e+\tau)$. The next lemma allows negative exponents, because a cheating prover's rows may have them.

**Lemma 3 (strands).** Let the $Q$ and $M''$ be any Laurent polynomials over $\mathbb{F}$, and $N$ as above. There is exactly one $\mathrm{rem}$ of degree below $e$ with $N\equiv\mathrm{rem}$ modulo $X^e+\tau$ in $\mathbb{E}[X,X^{-1}]$. With $n$ running over all integers,

```math
\mathrm{rem}[0]=\sum_{Q,j}\alpha_{Q,j}\sum_n\tau^nQ[en+j]+\psi\sum_n\tau^nM''[en].
```

For $`0<j<e`$, $\mathrm{rem}[j]$ is $\psi\sum_n\tau^nM''[en+j]$ plus a term free of $M''$. Also $`(\mu_QQ)[P-1]=\sum_{\iota}\theta^{\iota}\sum_{0\le n<P}\Gamma[\iota;Q,n]Q[n]`$.

*Proof.* As $\tau\ne 0$, $X$ is a unit modulo $X^e+\tau$. So the quotient ring has the basis $1,\ldots,X^{e-1}$, and $X^{en+j'}\equiv\tau^nX^{j'}$. For $`0<j<e`$ and $`j'<e`$, the product $X^{e-j}X^{j'}$ has its exponent in $[1,2e-2]$. It reduces to a constant only for $j=j'$, and then $X^e/\tau\equiv 1$. The last claim is the formula for a coefficient of a product, since $\mu_Q$ has exponents $0,\ldots,P-1$. ∎

[Lean proves](../../lean/short-proofs/three-coin-bit-iop) the formulas for $\mathrm{rem}[0]$ and for $(\mu_QQ)[P-1]$.

One polynomial now gathers what the verifier needs from the rows, apart from the fold:

```math
G=\sum_Q\mu_QQ+X^P\Big[\frac{N+\mathrm{rem}}{X^e+\tau}+\sum_{n\le N_0}\gamma^nR_n\Big]+\gamma^{N_0+1}M'.\qquad(1)
```

It lies in $\mathbb{E}[X]$, has degree below $D$, and does three jobs. The fraction is a polynomial only if $\mathrm{rem}$ is the true remainder. The powers of $\gamma$ test that every row is close to a polynomial. And only the first sum contributes at exponent $P-1$, so $G[P-1]$ is the batched left side of the glue, which should equal $`\mathbf{x}(\theta)=\sum_{\iota}\theta^{\iota}\mathbf{x}_{\iota}`$.

The prover could now send the fold, $\mathrm{rem}$ and $G$, and finish with one more challenge. That is Corollary 3. But the fold and $G$ are long, so it commits to them instead.

**The second matrix.** Its rows have length $k_2$, so we cut $G$ into $a'=\lceil D/k_2\rceil\ge 2$ blocks. They start at the exponents $o_j=jk_2$ for $`j<a'-1`$, and $`o_{a'-1}=D-k_2`$. The last is moved down so that no choice of blocks can reach degree $D$. Write $G=\sum_jX^{o_j}G_j$ with $`\deg G_j<k_2`$, the last block being zero where it overlaps the one before.

There are $`m'_2=m_2+\phi a'`$ *second-level rows* $F_i\in\mathbb{F}[V]$, of degree below $k_2$. For $`i<m_2`$, the row $`F_i=\sum_vW_{iv}(r)V^v`$ is the fold of cell $i$. The $\phi$ coordinates of each $G_j$ follow. The example has 54 rows of the first kind and 14 of the second.

The verifier can no longer evaluate the constraints on the fold itself. So we treat the cells as we treated the lanes, and interpolate across them. Fix distinct points $\xi_i\in\mathbb{F}$ for $`i<m'_2`$, with Lagrange polynomials $`B'_i(\xi)`$, and put

```math
E(\xi)=\sum_iB'_i(\xi)F_i,\qquad E^{\mathrm{pv}}(\xi)=\sum_{i<m_1}B'_i(\xi)F_{\mathrm{pv}(i)},\qquad E^{\mathrm{ms}}(\xi)=\sum_{i<m_1}B'_i(\xi)F_{\mathrm{ms}(i)}.
```

At the point of a used cell, these are the rows of that cell and of its two neighbors.

Selectors say which constraints apply at which point. Let $`\mathrm{sel}_{\mathrm{ty}}`$ be the sum of the $`B'_i`$ over the used cells of that type. Write $P-1=j_0k_2+v_0$ with $`v_0<k_2`$, and let $`\mathrm{sel}_G`$ be the sum of the $`B'_i`$ over the $\phi$ rows of $`G_{j_0}`$. No other block covers exponent $P-1$, because $`k^{*}\ge k_2`$ gives $`P-1<D-k_2`$. Put

```math
S(\xi)=\sum_{\mathrm{ty}}\mathrm{sel}_{\mathrm{ty}}\sum_p\tau^{p_1}\kappa^{p_0+1}Z(r)^{[\mathrm{copy}]}\Phi_{\mathrm{ty},p}(\cdot)+\mathrm{sel}_G\,E(\xi)[v_0],\qquad(2)
```

where $`\Phi_{\mathrm{ty},p}`$ is applied to the coefficients of $E(\xi)$, the top $P_t$ coefficients of $E^{\mathrm{pv}}(\xi)$ and the bottom $P_b$ of $E^{\mathrm{ms}}(\xi)$. At the point of a used cell, $S$ is that cell's batched constraints. At the points of $`G_{j_0}`$, it gives the coordinates of $G[P-1]$. Its degree is at most $`(d+1)(m'_2-1)`$, so it is short enough to send.

The prover sends $S$ and $\mathrm{rem}$ in the clear, and the oracle $\Pi_2$, whose column at $`y\in\mathcal{D}_2`$ is $`(F_i(y))_i`$. Challenge 2 is three elements $r_2,\zeta,\gamma_2\in\mathbb{F}$, and one point $x_j$ in each stratum of $`\mathcal{D}_1`$.

### Round 3: tying the two matrices together

A point $`x\in\mathcal{D}_1`$, with its column, makes $s+\phi$ *claims* about the second matrix. Each has the form $\mathrm{lhs}(\mathrm{pl})=\mathrm{rhs}$. Here $\mathrm{lhs}$ is an $\mathbb{F}$-linear combination of the $F_i$, the point $`\mathrm{pl}\in\mathbb{K}^{*}`$ is the claim's *pole*, and the verifier computes $\mathrm{rhs}$ from the column and $\mathrm{rem}$. Let $z=\pi(x)$.

For each $`q\in\{1,2,4,\ldots,2^{s-1}\}`$ there is a *conjugate claim*, which folds the $q$-th powers of the column's bit rows:

```math
\mathrm{lhs}=\sum_{u,i'}(\beta_uz^{i'})^qF_{(u,i')},\qquad\mathrm{pl}=z^{aq},\qquad\mathrm{rhs}=\sum_U\omega_U(r)U(x)^q.
```

These are the equations that we met for $s=2$. The identity behind them is from [Soukhanov's Hashcaster](https://github.com/morgana-proofs/hashcaster), as [Diamond and Posen](https://eprint.iacr.org/2024/504) present it in their equation (16).

For each of the $\phi$ coordinates there is a *$`G`$-claim*, which says that (1) holds at $x$. Its $\mathrm{lhs}$ is that coordinate of $\sum_jx^{o_j}G_j$, its pole is $x$, and its $\mathrm{rhs}$ is that coordinate of the right side of (1), evaluated on the column. The denominator there is nonzero, because $x^e\in\mathbb{K}$ and $\tau\notin\mathbb{K}$.

A claim is true exactly when $(\mathrm{lhs}(V)+\mathrm{rhs})/(V+\mathrm{pl})$ is a polynomial, and the verifier can evaluate this quotient at any column of $\Pi_2$. [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) prove evaluations in this way in DEEP-FRI, and [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) use it in STIR to tie a committed fold to the queried points.

Number the $n_c=(s+\phi)t_1$ claims at the points $x_j$ from 1 to $n_c$. The prover sends the second fold $E(r_2)$, a polynomial in $V$ that we write as $E$ from here on, and

```math
g=\sum_{n\le n_c}\zeta^n\frac{\mathrm{lhs}_n(V)+\mathrm{rhs}_n}{V+\mathrm{pl}_n}+\Big[\sum_i\gamma_2^{i+1}F_i\Big]+V^{P_t}E^{\mathrm{pv}}(r_2)+V^{-P_b}E^{\mathrm{ms}}(r_2).\qquad(3)
```

The first sum batches the quotients. The last two terms carry the neighbors' folds, of which the verifier needs only a top and a bottom piece. They are shifted so that just those pieces stick out beyond the other terms, where they can be read off. The term in brackets, the *extra fold*, is an option that the parameters fix. It adds nothing to the length of $g$, and Section C shows what it gains.

Challenge 3 is one point $y$ in each stratum of $`\mathcal{D}_2`$.

### The verifier

The verifier reads $\Pi_1$ at the points $x_j$ and $\Pi_2$ at the points $y$. It takes $S$, $\mathrm{rem}$ and $E$ as coefficient vectors over $\mathbb{F}$, of lengths $`(d+1)(m'_2-1)+1`$, $e$ and $k_2$. It takes $g$ as one of length $`k'_2=k_2+P_t+P_b`$, for the exponents $-P_b,\ldots,k_2+P_t-1$. Then it makes four checks.

- (V1) The constraints match the symbol rows: $`\sum_{i<m_1}\tau^{a_0i}S(\xi_i)=\mathrm{rem}[0]`$.
- (V2) The glue holds: the values of $S$ at the $\phi$ points of $`G_{j_0}`$ are the coordinates of $\mathbf{x}(\theta)$.
- (V3) $S$ matches the second fold: $S(r_2)$ equals (2) at $\xi=r_2$, evaluated on $E$, on the coefficients of $g$ at exponents at least $k_2$ (the top piece), and on those at negative exponents (the bottom piece).
- (V4) The last message matches the second matrix: at each $y$, the value of $E$ is $`\sum_iB'_i(r_2)\Pi_2(y)_i`$, and $g(y)$ equals (3) evaluated on the column.

**Lemma 4 (completeness).** If the prover follows the protocol on a witness, the verifier always accepts.

*Proof.* At the point $\xi_i$ of a used cell, the three interpolated rows are $F_i$, $`F_{\mathrm{pv}(i)}`$ and $`F_{\mathrm{ms}(i)}`$. So $`S(\xi_i)=\sum_p\tau^{p_1}\kappa^{p_0+1}Z(r)\Phi_{i,p}^{*}(r)`$. Weighted by $\tau^{a_0i}$, these add up to the value that Lemma 3 gives for $\mathrm{rem}[0]$, which is (V1). At the points of $`G_{j_0}`$, $S$ takes the coordinates of $G[P-1]$. That is $`\sum_{\iota}\theta^{\iota}(\Gamma C)_{\iota}`$ by Lemma 3, which gives (V2).

Raising to the power $q$ is additive and fixes bits, so

```math
\sum_U\omega_U(r)U(x)^q=\sum_{u,i',v}\beta_u^qz^{q(av+i')}W_{(u,i'),v}(r).
```

This is the conjugate claim. The $G$-claims are (1) at $x$, coordinate by coordinate, since $x\in\mathbb{K}$. So each quotient in (3) is a polynomial of degree below $k_2$. The exponents of $g$ from $k_2$ up then come only from the top $P_t$ coefficients of $E^{\mathrm{pv}}$, and the negative ones only from the bottom $P_b$ of $E^{\mathrm{ms}}$. This gives (V3), and (V4) holds by definition. ∎

## C. Knowledge soundness

A cheating prover's oracles need not encode anything. But each is close to only a short list of encodings, so we can follow all of them at once. Suppose that nothing on the first list is a witness, and that the prover is never lucky. Then challenge 1 makes each member of that list fail (V1) or (V2). The prover must then lie, about $S$ or about the contents of the second matrix, and challenge 2 exposes the lie for each member of the second list. After that, any last message that passes (V3) fits too few columns to survive challenge 3.

Fix $\mathbf{x}$, and an arbitrary $\Pi_1$ whose entries $R_n(x)$ and $M'(x)$ lie in the right fields. Fix also the *agreements* $A_1\le n_1$ and $A_2\le n_2$, which say how many columns count as close.

**The first list** must hold more than polynomials, for two reasons. The proof will clear the denominator $X^e+\tau$ in (1), so at first it learns only that each row is a rational function. And (1) tests $X^PR_n$ rather than $R_n$, so a row may have negative exponents.

So let $`\mathcal{L}_1`$ be the set of tuples of $N_0+1$ rational functions over $\mathbb{E}$ with these two properties. Their least common monic denominator $\Delta$ has degree at most $e$, and the numerators over it have degree below $D+e$. They equal $`(x^PR_1(x),\ldots,x^PR_{N_0}(x),M'(x))`$ on a common set of at least $A_1$ points where $\Delta\ne 0$.

A member $\mathcal{T}$ is *Laurent* if $\Delta=1$ and all its degrees are below $D$. Dividing by $X^P$ then gives rows $R_n^{\mathcal{T}}$ with exponents in $`[-P,k^{*})`$. For $A_1\ge D$, interpolation shows that $U^{\mathcal{T}}$ and $Q^{\mathcal{T}}$ are over $\mathbb{K}$, and $(M'')^{\mathcal{T}}$ is over $\mathbb{F}$.

We read a Laurent member as if it were honest, and ignore any extra coefficients. The set $`\{\pi^nX^j:n\ge 0,\ j<\eta\}\cup\{X^{-j}:j\ge 1\}`$ is a basis of the Laurent polynomials. The *bits* of $U^{\mathcal{T}}$ are the $\beta_u$-coordinates of its coefficients of $\pi^{av+i'}$. They define an assignment $w^{\mathcal{T}}$, and polynomials $`W_{iv}^{\mathcal{T}}`$ with $`W_{iv}^{\mathcal{T}}(h_l)=w^{\mathcal{T}}[l,i,v]`$. Likewise we read $\mathrm{co}^{\mathcal{T}}[i,p,\chi]$ from the strands of $Q^{\mathcal{T}}$, and put $C^{\mathcal{T}}[l,i,p]=\mathrm{co}^{\mathcal{T}}[i,p,B_l]$ at copies.

**The second list** is simpler. For an arbitrary $\Pi_2$, let $`\mathcal{L}_2`$ be the set of tuples of $`m'_2`$ polynomials over $\mathbb{F}$, of degree below $k_2$, that equal $\Pi_2$ on a common set of at least $A_2$ points. The wider list $`\mathcal{L}'_2`$ allows Laurent polynomials with exponents in $[-P_b,k_2+P_t)$.

**Theorem 1 (knowledge soundness).** Suppose that

```math
A_1\ge D+P+e,\qquad A_1^2>n_1(D+2e),\qquad A_2\ge k'_2+n_c,\qquad A_2^2>n_2k_2.
```

Put $L_1=\mathrm{Cor}(n_1,D+2e,A_1)$, $L_2=\mathrm{Cor}(n_2,k_2,A_2)$, $`\mathcal{M}_1=\mathcal{M}(n_1,D+e,A_1,N_0+1)`$ and $`\mathcal{M}_2=\mathcal{M}(n_2,k_2,A_2,m'_2-1)`$. With the extra fold, suppose also that $`A_2^2>n_2k'_2`$, and put $`L'_2=\mathrm{Cor}(n_2,k'_2,A_2)`$ and $`\mathcal{M}'_2=\mathcal{M}(n_2,k'_2,A_2,m'_2)`$.

If no Laurent member $\mathcal{T}$ of $`\mathcal{L}_1`$ has $w^{\mathcal{T}}$ a witness for $\mathbf{x}$, then the labeling in the proof has escape probabilities at most

```math
\varepsilon_1=L_1\Big[\frac{d(m+c)}{|\mathbb{F}^{\circ}|}+\frac{D/e+e+2}{|\mathbb{F}\setminus\mathbb{K}|}+\frac{p^{*}+1}{|\mathbb{F}^{*}|}+\frac{N_g}{|\mathbb{E}^{*}|}\Big]+\frac{\mathcal{M}_1}{|\mathbb{E}^{*}|},
```

```math
\varepsilon_2=L_2\Big[\Big(\frac{A_1-1}{n_1}\Big)^{t_1}+\frac{(d+1)m'_2+n_c}{|\mathbb{F}|}\Big]+\varepsilon_{\mathrm{M}},\qquad\varepsilon_3=\Big(\frac{A_2-1}{n_2}\Big)^{t_2}.
```

Here $`\varepsilon_{\mathrm{M}}=\mathcal{M}_2/|\mathbb{F}|`$ without the extra fold, and $`\varepsilon_{\mathrm{M}}=\mathcal{M}_2\mathcal{M}'_2/|\mathbb{F}|^2+L'_2m'_2/|\mathbb{F}|`$ with it. There is a polynomial-time decoder $\mathsf{Dec}$ that returns $\bot$ only if no Laurent member gives a witness. So the protocol has first-message round-by-round knowledge soundness with these errors.

In the running example the two agreements are 17% and 10% of their domains, and the verifier opens 33 and 24 columns. [We compute](../../code/short-proofs/three-coin-bit-iop/bounds.py) $\varepsilon_1\le 2^{-90.8}$ and $\varepsilon_2,\varepsilon_3\le 2^{-80}$, which 10, 20 and 20 grinding bits raise to level 100.

The example also shows why the extra fold is there. Without it, $`\varepsilon_{\mathrm{M}}`$ would be [about $2^{-69}$](../../code/short-proofs/three-coin-bit-iop/exact.py), by far the largest term. With it, $E$ and $g$ each contain a random combination of the second-level rows, and either is enough to show that those rows are close to polynomials. A cheater needs both to be bad, so the two errors multiply, and $`\varepsilon_{\mathrm{M}}`$ falls to about $2^{-96}$.

The theorem is argued on paper. Within it, [Lean proves](../../lean/short-proofs/three-coin-bit-iop) the step of round 2 in which the conjugate claims determine the fold.

*Proof.* We bound the lists, give the decoder, and then take the rounds in turn. The labels below are for the case in which no Laurent member gives a witness. Otherwise $\mathsf{Dec}$ succeeds, and we label every nonempty unfinished transcript alive. A full transcript is doomed if the verifier rejects it.

**List sizes.** Two members of $`\mathcal{L}_1`$ differ in some entry, say $\mathsf{n}/\Delta\ne\mathsf{n}'/\Delta'$. The nonzero polynomial $\mathsf{n}\Delta'+\mathsf{n}'\Delta$ has degree below $D+2e$, and vanishes wherever both agree with $\Pi_1$. So Lemma 1 gives $`|\mathcal{L}_1|\le L_1`$, and likewise $`|\mathcal{L}_2|\le L_2`$ and $`|\mathcal{L}'_2|\le L'_2`$. The first list is fixed before challenge 1, and the others before challenge 2.

**The decoder.** For each lane row, decode the word $x^PU(x)$ to all polynomials of degree below $D$ with agreement $A_1$. The Guruswami–Sudan algorithm does this, since $A_1^2>n_1D$. Combine the results row by row, and keep the tuples with common agreement $A_1$. Lemma 1 bounds their number at every step. Return the first assignment among them that is a witness. The lane rows of every Laurent member are among these tuples.

**Round 1.** We first show that a $G$ which fits many columns must be the honest $G$ of some Laurent member. Clear the denominator in (1). For any $G$ of degree below $D$ and any $\mathrm{rem}$ of degree below $e$, put $`G^{*}=(X^e+\tau)G+X^P\mathrm{rem}`$, which has degree below $D+e$. Then (1) holds at $x$ exactly when $`G^{*}(x)=u^{*}(x)`$, where $`u^{*}`$ is computed from the columns:

```math
u^{*}(x)=(x^e+\tau)\Big(\sum_Q\mu_QQ+x^P\sum_n\gamma^nR_n+\gamma^{N_0+1}M'\Big)(x)+x^PN(x).
```

With the rest of challenge 1 fixed, this is a combination as in Fact M, of degree $N_0+1$ in $\gamma$. The words at positive powers of $\gamma$ are $(x^e+\tau)x^PR_n$ and $(x^e+\tau)M'$. We *exclude* the values of $\gamma$ that are bad for degree $D+e$, of which there are at most $`\mathcal{M}_1`$. We also exclude the values $\tau=\varrho^e$, where $\varrho$ is a root, in an algebraic closure, of the denominator of some member. There are at most $eL_1$ of those.

For a Laurent member $\mathcal{T}$, let $N^{\mathcal{T}}$ and $\mathrm{rem}^{\mathcal{T}}$ be as in Lemma 3. Let $G^{\mathcal{T}}$ be the right side of (1) on $\mathcal{T}$ and $\mathrm{rem}^{\mathcal{T}}$, which is a Laurent polynomial.

*Fact A (agreement).* Suppose that $\gamma$ and $\tau$ are not excluded, and $`G^{*}=u^{*}`$ on a set $\mathcal{A}$ of at least $A_1$ points. Then some Laurent member $\mathcal{T}$ agrees with $\Pi_1$ on all of $\mathcal{A}$, and has $\mathrm{rem}^{\mathcal{T}}=\mathrm{rem}$ and $G^{\mathcal{T}}=G$.

To see this, take from Fact M polynomials of degree below $D+e$ that equal those words on $\mathcal{A}$. Divide them by $X^e+\tau$, which has no zero in $\mathbb{K}$, and reduce. The result is a member whose $\Delta$ divides $X^e+\tau$, with numerators of degree below $D+\deg\Delta$. A root of $\Delta$ would exclude $\tau$, so $\Delta=1$, and this member $\mathcal{T}$ is Laurent. Let $u^{\mathcal{T}}$ be the formula for $`u^{*}`$ on $\mathcal{T}$. Then $`X^PG^{*}`$ and $X^Pu^{\mathcal{T}}$ are polynomials of degree below $D+P+e\le A_1$ that agree on $\mathcal{A}$, so $`G^{*}=u^{\mathcal{T}}`$. Modulo $X^e+\tau$ this reads $\mathrm{rem}\equiv N^{\mathcal{T}}$, and dividing gives $G=G^{\mathcal{T}}$.

Next, suppose that the prover went on honestly from a Laurent member $\mathcal{T}$. It would miss (V1) and (V2) by these two functions of challenge 1:

```math
\Psi_1=\sum_{i<m_1,\ p}\tau^{a_0i+p_1}\kappa^{p_0+1}Z(r)^{[\mathrm{copy}]}\Phi_{i,p}(W^{\mathcal{T}}(r))+\mathrm{rem}^{\mathcal{T}}[0],\qquad\Psi_2=G^{\mathcal{T}}[P-1]+\mathbf{x}(\theta).
```

By Lemma 3, $\Psi_1$ is a polynomial in $r,\tau^{\pm 1},\kappa,\psi$, with coefficients fixed by $\mathcal{T}$. Its degree is at most $d(m+c)$ in $r$, $`p^{*}`$ in $\kappa$ and 1 in $\psi$. Its exponents of $\tau$ lie in $`[-\lceil P/e\rceil,k^{*}/e]`$, a span below $D/e+2$. Each pair $(p_0,\chi)$ has exactly one strand, and the other strands have weight 0. So the coefficient of $\tau^{a_0i+p_1}\kappa^{p_0+1}\psi^0$ is this polynomial, evaluated at $r$:

```math
Z^{[\mathrm{copy}]}\Phi_{i,p}(W^{\mathcal{T}})+Z\sum_{\chi}\mathrm{co}^{\mathcal{T}}[i,p,\chi]\,\chi.
```

Since $w^{\mathcal{T}}$ is not a witness, one of three things is wrong.

- A gate fails in some lane $l$. Then that polynomial is nonzero at $h_l$, so $\Psi_1\not\equiv 0$.
- Some $C^{\mathcal{T}}[l,i,p]$ is not the copy symbol of $w^{\mathcal{T}}$. Then that polynomial divided by $Z$ is nonzero at $h_l$, and again $\Psi_1\not\equiv 0$.
- The glue fails on $C^{\mathcal{T}}$. In (1) only the $\mu_Q$ depend on $\theta$, so Lemma 3 makes $\Psi_2$ equal to $`\sum_{\iota}\theta^{\iota}((\Gamma C^{\mathcal{T}})_{\iota}+\mathbf{x}_{\iota})`$ plus a term free of $\theta$. With the rest of challenge 1 fixed, this is a nonconstant polynomial of degree at most $N_g$.

A transcript is *doomed after round 1* if $\gamma$ and $\tau$ are not excluded, and $(\Psi_1,\Psi_2)\ne(0,0)$ for every Laurent member. Lemma 2(c) and a union bound give $\varepsilon_1$.

**Round 2.** If (V1) or (V2) fails, the transcript is doomed from now on, so assume that both hold. Fix a member $`\mathcal{T}_2=(F_i)`$ of $`\mathcal{L}_2`$. Let $G$ be assembled from its blocks, let $`S^{\mathcal{T}_2}`$ be its polynomial (2), and let $\mathcal{A}$ be the set of $`x\in\mathcal{D}_1`$ where all $s+\phi$ claims hold for it. All three are fixed before challenge 2. There are two cases.

*If $|\mathcal{A}|\ge A_1$, the fold is honest, so $S$ must be a lie.* The $G$-claims let us take $\mathcal{T}$ from Fact A. Fix $q$, and let a superscript $(q)$ raise the coefficients of a polynomial to the power $q$. The conjugate claim at $x$ says that

```math
\sum_{u,i',v}\beta_u^qF_{(u,i')}[v]\,(\pi^{(q)})^{av+i'}\qquad\text{and}\qquad\sum_U\omega_U(r)(U^{\mathcal{T}})^{(q)}
```

agree at $x^q$. Both have their exponents in $`[-P,k^{*})`$, and $x\mapsto x^q$ is injective. So they agree at $A_1\ge D$ nonzero points, and are equal. Expand both in the conjugate of our basis, and compare the coefficients of $(\pi^{(q)})^{av+i'}$. This gives $`\sum_u\beta_u^q\big(F_{(u,i')}[v]+W_{(u,i'),v}^{\mathcal{T}}(r)\big)=0`$ for all $q$, and so $`F_i[v]=W_{iv}^{\mathcal{T}}(r)`$ by Lemma 2(b).

As in Lemma 4, $`S^{\mathcal{T}_2}`$ then misses (V1) by $\Psi_1$, and misses (V2) by the coordinates of $\Psi_2$. One of these is nonzero, while $S$ passes both checks, so $`S\ne S^{\mathcal{T}_2}`$. The two agree at $r_2$ with probability at most $`(d+1)m'_2/|\mathbb{F}|`$.

*If $`|\mathcal{A}|<A_1`$, the opened columns are likely to give a false claim.* By Lemma 2(a), all the $x_j$ lie in $\mathcal{A}$ with probability at most $((A_1-1)/n_1)^{t_1}$. Otherwise some claim is false, with a pole $\mathrm{pl}$. The *residue* there is $`\sum\zeta^n(\mathrm{lhs}_n(\mathrm{pl})+\mathrm{rhs}_n)`$, summed over the claims with that pole. It is a nonzero polynomial in $\zeta$ of degree at most $n_c$, so it vanishes with probability at most $n_c/|\mathbb{F}|$.

Challenge 2 must also confine the last message to members of $`\mathcal{L}_2`$. The word $`\sum_iB'_i(\xi)\Pi_2(\cdot)_i`$ is a combination as in Fact M, of degree $`m'_2-1`$ in $\xi$, whose words are an invertible linear image of the rows. Call $r_2$ *good* if it is not bad for degree $k_2$.

With the extra fold there is a second such combination. On the columns, $y^{P_b}$ times (3) has degree $`m'_2`$ in $\gamma_2$, with the words $`y^{P_b}\Pi_2(y)_i`$ and one word free of $\gamma_2$. Call $\gamma_2$ *good* if it is not bad for degree $`k'_2`$. Whatever the rest of challenge 2 is, at most $`\mathcal{M}'_2`$ values are bad. So $r_2$ and $\gamma_2$ are both bad with probability at most $`\mathcal{M}_2\mathcal{M}'_2/|\mathbb{F}|^2`$.

A good $\gamma_2$ leads only to the wider list, so we must also rule out the members of $`\mathcal{L}'_2\setminus\mathcal{L}_2`$. Each has a nonzero coefficient at an exponent outside $[0,k_2)$. That coefficient of its fold $`\sum_iB'_i(\xi)F_i`$ is a nonzero polynomial in $\xi$ of degree below $`m'_2`$, which rarely vanishes at $r_2$.

A transcript is *doomed after round 2* if (V1) or (V2) fails, or if all of the following hold.

- (i) Every $`\mathcal{T}_2\in\mathcal{L}_2`$ has $`S(r_2)\ne S^{\mathcal{T}_2}(r_2)`$, or a nonzero residue at some pole.
- (ii) Either $r_2$ is good or, with the extra fold, $\gamma_2$ is good.
- (iii) With the extra fold, the fold at $r_2$ of every member of $`\mathcal{L}'_2\setminus\mathcal{L}_2`$ has an exponent outside $[0,k_2)$.

The bounds above add up to $\varepsilon_2$.

**Round 3.** Assume (i) to (iii) and (V3), and let $\mathcal{B}$ be the set of $`y\in\mathcal{D}_2`$ where both equations of (V4) hold. Suppose, for a contradiction, that $|\mathcal{B}|\ge A_2$.

If $r_2$ is good, some $`\mathcal{T}_2\in\mathcal{L}_2`$ agrees with $\Pi_2$ on $\mathcal{B}$. If $\gamma_2$ is good, some member of $`\mathcal{L}'_2`$ does, because $V^{P_b}g$ has degree below $`k'_2`$. That member's fold at $r_2$ equals $E$ on $`|\mathcal{B}|\ge k'_2`$ nonzero points, and hence identically, so (iii) puts it in $`\mathcal{L}_2`$. In both cases, $E$ is the fold of some $`\mathcal{T}_2\in\mathcal{L}_2`$ that agrees with $\Pi_2$ on $\mathcal{B}$.

Let $`g^{\mathcal{T}_2}`$ be the rational function (3) for this member. Multiply $`g+g^{\mathcal{T}_2}`$ by $V^{P_b}$ and by all the distinct $V+\mathrm{pl}$. The product is a polynomial of degree below $`k'_2+n_c\le A_2`$ that vanishes on $\mathcal{B}$, so $`g=g^{\mathcal{T}_2}`$.

Now write each quotient in (3) as a polynomial of degree below $k_2$, plus $`(\mathrm{lhs}_n(\mathrm{pl}_n)+\mathrm{rhs}_n)/(V+\mathrm{pl}_n)`$. The poles are nonzero, and $g$ has no nonzero pole, so all the residues vanish. As in Lemma 4, the outer coefficients of $g$ are then those of $E^{\mathrm{pv}}(r_2)$ and $E^{\mathrm{ms}}(r_2)$ for $`\mathcal{T}_2`$, and (V3) says that $`S(r_2)=S^{\mathcal{T}_2}(r_2)`$. This contradicts (i). So $`|\mathcal{B}|<A_2`$, and Lemma 2(a) gives $\varepsilon_3$. ∎

Section G uses two features of this proof. It needs of $\Gamma$ and $\mathbf{x}$ only that they are fixed before challenge 1. And it uses nothing that is there for zero knowledge: the tail wires, strand $e-1$, the condition on the gcd, or $`k^{*}\ge e(t_1+1)`$. It also holds with the mask rows, $M'$ and $M''$ left out. So this *unmasked* protocol has the same bounds at its own parameters.

Two details of the batching do matter, and without either we can forge proofs in [our toy implementation](../../code/short-proofs/three-coin-bit-iop/toy.py). If two strands share a weight, the prover can split a copy symbol between them, so that (V1) sees their sum and the glue sees only one. If $\kappa=\tau$, the slots $(0,1)$ and $(1,0)$ share a weight, and two false gates can cancel.

## D. Zero knowledge

Everything that the prover sends after round 1 is computed from the first fold, $\mathrm{rem}$, $G$ and the opened columns of the first matrix. So it is enough to hide those, and the second matrix needs no masks of its own.

**Theorem 2 (zero knowledge).** Fix $\mathbf{x}$ and all challenges, and write $`\hat{w}=(W_{iv}(r))_{i,v}`$ for the first fold. The tuple made of $\hat{w}$, $\mathrm{rem}$, $G$ and the $t_1$ opened columns has the same distribution for all witnesses, and can be sampled efficiently. All of $\Pi_2$, and $S$, $E$ and $g$, are functions of this tuple. So special honest-verifier zero knowledge is perfect, even if $\Pi_2$ is read in full.

*Proof.* The tail wires give at least $t_1$ consecutive exponents $av+i'$. Fix $t_1$ of them, $n_0,\ldots,n_0+t_1-1$, and call their wires *late*. Fix all the lane bits that are not late.

We spend the prover's randomness in five steps. In each, an affine map takes randomness not yet used onto a set that depends only on $\mathbf{x}$ and the challenges, whatever the earlier randomness was. So the outputs of the steps are uniform and independent.

1. *The mask rows hide the fold.* For each wire that is not late, the $f$ mask bits map bijectively to $`W_{iv}(r)`$. Indeed, since $r\in\mathbb{F}^{\circ}$, we have $Z(r)\ne 0$, and $`\{r^j\beta_{u'}\}`$ is a $\mathrm{GF}(2)$-basis of $\mathbb{F}$. After this step all the $\mathrm{co}[i,p,\chi]$ are fixed.
2. *The late wires hide the opened bit rows.* The $t_1$ late coefficients of each $U$ are uniform in $\mathbb{K}$, and map bijectively to the values $U(x_j)$. The matrix $(\pi(x_j)^{n_0+n})$ is invertible, because the $\pi(x_j)$ are distinct and nonzero.
3. *The last strand hides the opened symbol rows.* Strand $e-1$ of each $Q$ is a polynomial $\tilde{Q}$ with more than $t_1$ coefficients, and adds $x_j^{e-1}\tilde{Q}(x_j^e)$ to $Q(x_j)$. The $x_j^e$ are distinct because $\gcd(e,2^s-1)=1$, so the strand maps onto the values $Q(x_j)$.
4. *The mask $M''$ hides the remainder.* For $j'\ge 1$, Lemma 3 makes $\mathrm{rem}[j']$ equal to $`\psi M''_{j'}(\tau)`$ plus a fixed term. So $`M''_{j'}`$ maps onto $\mathrm{rem}[j']$ for each $j'\ge 2$. Then $`M''_1`$, which has at least $t_1+1$ coefficients, maps onto $\mathrm{rem}[1]$ and the $M''(x_j)$ together, through its values at the distinct points $\tau$ and $x_j^e$.
5. *The mask $M'$ hides $G$.* As $\gamma\ne 0$, it maps bijectively onto the polynomials $G$ of degree below $D$ with $G[P-1]=\mathbf{x}(\theta)$.

The verifier's own equations give the rest of the tuple from these outputs. The coefficient $\mathrm{rem}[0]$ follows from (V1), since no $\Phi$ reads a tail wire. For each $q$, the $t_1$ conjugate claims are a Vandermonde system for the sums $`\sum_u\beta_u^q\hat{w}_{(u,i'),v}`$ at the late exponents, and Lemma 2(b) then gives the late part of $\hat{w}$. The $G$-claims give the $M'(x_j)$. Finally, the split of $G$ into blocks is fixed, so the $F_i$ are functions of $\hat{w}$ and $G$. ∎

Steps 2 and 3 explain two conditions of Section B. If the tail wires are not consecutive, or if $e$ shares a factor with $2^s-1$, their linear systems can lose rank. With either change, [our toy implementation](../../code/short-proofs/three-coin-bit-iop/toy.py) leaks at some sets of columns.

## E. Size, with two challenges and with three

To see what the second matrix buys, we first do without it. The verifier then has the whole fold, so a constraint may read any cell of its lane.

**Corollary 3 (two challenges).** Let $`\Phi_{i,p}`$ read any wires of its lane other than tail wires, with the same degree bounds, and let $A_1$ be as in Theorem 1. In round 2, let the prover send $\hat{w}$, $\mathrm{rem}$ and $G$ in the clear, as vectors of lengths $m_2k_2$ and $e$ over $\mathbb{F}$, and $D$ over $\mathbb{E}$. Let challenge 2 be the points $x_j$. The verifier checks that

```math
\sum_{i,p}\tau^{a_0i+p_1}\kappa^{p_0+1}Z(r)^{[\mathrm{copy}]}\Phi_{i,p}(\hat{w})=\mathrm{rem}[0]\qquad\text{and}\qquad G[P-1]=\mathbf{x}(\theta),
```

and at each $x_j$ it checks equation (1) and the conjugate claims. This IOP is complete, has the errors $\varepsilon_1$ and $((A_1-1)/n_1)^{t_1}$, and has perfect special honest-verifier zero knowledge.

*Proof.* Neither Theorem 2 nor round 1 of Theorem 1 depends on which wires outside the tail a $\Phi$ reads, and the first check takes the place of (V1). If the claims hold on $A_1$ points, round 2 of Theorem 1 gives $\hat{w}=W^{\mathcal{T}}(r)$, $\mathrm{rem}=\mathrm{rem}^{\mathcal{T}}$ and $G=G^{\mathcal{T}}$ for a Laurent member $\mathcal{T}$. The two displayed checks then say that $\Psi_1=\Psi_2=0$, which a doomed transcript rules out. The verifier's view is the tuple of Theorem 2. ∎

What the verifier reads is a sum, and the product of its main terms is proportional to the size of the witness. With two such terms the best balance is a square root, and with three it is a cube root.

**Proposition 4 (bits read).** Let $\mathrm{col}=s(m+f+n_Q)+(1+\phi)f$ be the number of bits in a column of $\Pi_1$, and $N_w=mm_2k_2$ the number in an assignment. With three challenges, the number of bits that the verifier reads is

```math
t_1\mathrm{col}+f\,[t_2m'_2+(d+1)(m'_2-1)+1+e+k_2+k'_2]\ge 3(2t_1t_2sf^2N_w)^{1/3}.
```

With two challenges it is

```math
t_1\mathrm{col}+f\,[m_2k_2+\phi D+e]\ge 2(t_1sfN_w)^{1/2}.
```

*Proof.* The left sides add up the lengths. For the bounds, apply the inequality of arithmetic and geometric means to $t_1sm$, $t_2fm_2$ and $2fk_2$, and then to $t_1sm$ and $fm_2k_2$. ∎

In the running example the verifier reads 52 kB of the first matrix, 22 kB of the second, 42 kB for $E$ and $g$, and 5 kB for $S$ and $\mathrm{rem}$. Merkle paths (24 kB) and salts make up the rest of the 150 kB. Proposition 4 compares only our two protocols, and says nothing about what another proof with two challenges might achieve.

The cube root is reached for every circuit, however irregular, because the glue can do all of the wiring.

**Proposition 5 (cube root).** Take a Boolean circuit of $N$ NAND gates with some wires prescribed, and an integer $1\le\lambda\le N^{1/3}$. Its satisfiability has an instance of the protocol with all $\varepsilon_i\le 2^{-\lambda}$, oracles of $O(N(\lambda+\log N))$ bits, and $O(\lambda(\lambda+\log N)N^{1/3})$ bits read. The verifier does $O(\lambda N\log N)$ field operations.

*Proof.* We lay the gates out in a cube of side $M=\lceil N^{1/3}\rceil+1$, with $m=M$ lanes of $m_1=M$ used cells. A used cell holds $M$ gates with three wires each, and spare gates get free wires. It has $`p^{*}=4M`$ slots: a gate $w_1w_2+w_3+1$ for each NAND, and a copy for each wire. The glue has $O(N)$ constraints, each of which equates two copies or prescribes a value.

Take one type, no extra fold, $\pi=X$, $\phi=a_0=1$, $d=2$ and $P_t=P_b=0$. Let $t=t_1=t_2=\lambda+3\le 4M$ and $k_2=3M+t$. Let $e$ be the power of two in $[M,2M)$, which is prime to $2^s-1$, and let $`k^{*}=P=10M^2`$, so that $D=20M^2$. Let $n_1$ be the least multiple of $2t$ above $16(D+2e)$, let $s$ be minimal with $2^s>n_1$, and let $a=\lceil M/s\rceil\le M$. Let $n_2$ be the least multiple of $2t$ above $16(k_2+n_c)$, and $A_i=n_i/2$. The domains exist, since $`m,n_1<2^s`$ and $`n_2,m'_2\le 2^{2s}-2^s`$.

The hypotheses of Theorem 1 then hold, with $`L_1,L_2\le(1/2)/(1/4-1/16)<3`$, and with $\mu=3$ in Fact M. The opened columns contribute at most $`3\cdot 2^{-t}<2^{-\lambda-1}`$ to an error. Proper subfields hold fewer than $2|\mathbb{F}|^{1/2}$ elements, so $|\mathbb{F}^{\circ}|\ge|\mathbb{F}|/2$. Every other term is therefore at most a polynomial in $N$ and $c$, divided by $|\mathbb{F}|$. So some $f=sc=O(\lambda+\log N)$ with $c\ge 2$ makes their sum at most $2^{-\lambda-1}$.

With $I=1$ and $J=2c-1$, we get $n_Q=O(M)$, $`m'_2=O(M)`$, $s=O(\log N)$ and $f=O(M)$, and Proposition 4 gives the bits read. The oracle $\Pi_1$ has $O(M^2\cdot sM)$ bits, and $\Pi_2$ has $O(sM\cdot Mf)$. Evaluating the $\mu_Q$ at $t$ points costs $O(tN)$ operations, and the claims cost $O(n_c(M+tM))$. ∎

At practical sizes, fixed costs and a cap on the size of the encoded matrices blur the exponent. The field size, the neighbors' $P_t+P_b$ coefficients and the Merkle paths change little with the statement. So at level 100, with 512 MB of encoded data, the body only doubles between 140 and 2,016 hash calls, from 77 to 150 kB, where a cube root would multiply it by 2.4.

Asymptotically, the techniques of probabilistically checkable proofs (PCPs) do far better than a cube root. [Ben-Sasson et al.](https://eprint.iacr.org/2016/324) use proof composition to get three-round IOPs for circuits with a constant number of queries. [Zeilberger, O'Connor, Gur and Spooner](https://eprint.iacr.org/2026/1868) give zero-knowledge PCPs of quasilinear length, also with a constant number of queries.

## F. From the IOP to a wallet proof

We compile the IOP with Merkle trees and Fiat–Shamir, and split its verifier in two. One half derives the challenges. It needs a random oracle, but reads only the statement and three digests, so validators can run it. The other half reads the whole proof, but needs only ordinary hash functions, so an aggregator can run it in a circuit. The method and the model are those of Sections A to E of [our page on challenges outside the circuit](../recursion/native-challenge-aggregation.md). Here the salt and the grinding nonces go inside the digests too, so the stub holds nothing else.

### The construction

There are three hashes. The challenges come from a random oracle $\mathcal{O}$, which no proved relation evaluates. The *tree hash* $h$ and the *digest hash* $H$ are concrete functions, with outputs of $\sigma_w$ and $\sigma_s$ bits.

A *circuit identifier* $\mathrm{id}$, from a finite family, fixes the level, every parameter of Section B, the grinding bits $b_i$ and the shapes of the trees. The statement is a string $\mathsf{x}$. The prover may add some data $\mathrm{pub}$ in the clear, and the glue instance is a fixed function $\mathbf{x}(\mathsf{x},\mathrm{pub})$. A witness for $\mathsf{x}$ is a pair $(\mathrm{pub},w)$ in which $w$ is a witness for that instance.

The matrices $\Pi_1$ and $\Pi_2$ go into Merkle trees, with roots $`\mathrm{rt}_1`$ and $`\mathrm{rt}_2`$. Each tree has one subtree for each stratum, and every hash in it is tagged with its address. Only the first tree has salted leaves, since by Theorem 2 the second matrix has nothing to hide. If $\eta>1$, we take $`\mathcal{D}_1`$ to be a union of fibers of $\pi$, each of size $\eta$. The bit rows are constant on a fiber, so their values form one leaf for the whole fiber. The rest of each column forms a leaf of its own.

With a uniform 32-byte salt $\mathrm{slt}$ and nonces $`\mathrm{nc}_i`$, the prover's three messages are

```math
\mathsf{m}_1=(\mathrm{slt},\mathrm{rt}_1,\mathrm{pub},\mathrm{nc}_1),\qquad\mathsf{m}_2=(\mathrm{rt}_2,S,\mathrm{rem},\mathrm{nc}_2),\qquad\mathsf{m}_3=(E,g,\mathrm{nc}_3).
```

In round $i$ it computes a digest of all its messages so far, and makes a query:

```math
\mathsf{d}_i=H(i,\mathsf{m}_1,\ldots,\mathsf{m}_i),\qquad\mathsf{q}_i=(\mathrm{id},\mathsf{x},\mathsf{d}_1,\ldots,\mathsf{d}_i).
```

The answer $`\mathcal{O}(\mathsf{q}_i)`$ consists of $b_i$ grinding bits and the challenge $\rho_i$. The prover takes the least nonce that makes the grinding bits zero. It gives up, with $\bot$, at a cap below $2^{\sigma_s-1}$.

The *stub* is $`(\mathsf{d}_1,\mathsf{d}_2,\mathsf{d}_3)`$, and stays on chain. The *body* is an injective encoding of the messages and the Merkle openings, and a verifier accepts no other encoding of them.

From the statement and the stub, a validator makes the three queries, checks the grinding bits, and forms the *record* $`\mathrm{rec}=(\mathsf{q}_3,\rho_1,\rho_2,\rho_3)`$. The other half of the verifier is $\mathrm{Check}(\mathrm{rec};\mathrm{body})$, which never calls $\mathcal{O}$. It tests the digests, the Merkle paths, that every entry lies in its field, and (V1) to (V4). A body that passes is *valid*.

An aggregator proves, for many records at once, that it knows valid bodies. This is the *final proof*, whose own hashes are all $\mathcal{O}$. The bodies can then be dropped.

Whoever holds the whole tuple of Theorem 2 and its openings, which is more than a body shows, can finish the proof under another third nonce, without knowing a witness. So a transaction's identifier must not depend on $`\mathsf{d}_3`$.

### What it guarantees

The attacker queries $\mathcal{O}$ classically. We do not ask that $H$ resist collisions, because an attacker who can open a digest in $K$ ways merely gets $K$ tries at each challenge. So fix any $K\ge 1$, and call a collision of $h$, or $K+1$ inputs with the same value of $H$, a *solution*. Our proofs build explicit *solvers* from the attacker. A *work factor* of $\mathsf{W}$ means that such a solver, with expected time $t$, finds a solution with probability at most $t/\mathsf{W}$.

In the *knowledge game*, the attacker outputs wallet proofs, either with their bodies or under final proofs. The extractor may rewind it, and must output a real run together with a witness for every wallet proof accepted in that run. The *main line* is the attacker, which contains all honest parties, followed by verification. It takes time $\mathsf{T}$ and makes $\mathsf{Q}$ queries. Before any $`\mathsf{q}_i`$ it asks that query's prefixes, and these are counted too.

In the *hiding game*, a distinguisher with access to $\mathcal{O}$ submits $n_s$ statements with their witnesses. It gets either real proofs or simulated ones. The simulator sees only $(\mathrm{id},\mathsf{x},\mathrm{pub})$, and may define $\mathcal{O}$ at points that are still undefined. The distinguisher too asks a query's prefixes first, and makes $\mathsf{Q}$ queries in all.

In what follows, lengths and errors are maxima over the identifiers. Grinding bits are minima, except in Theorem 6(d).

Since the trees use a concrete hash, an extractor cannot read $\Pi_1$ from a log of queries. Instead it goes back to $`\mathsf{q}_1`$, answers it afresh, and reruns the attacker until it has seen enough columns to decode. If two runs disagree about a column, it has a collision. We take the analysis from Proposition 5 and Theorem 1 of [the page on challenges outside the circuit](../recursion/native-challenge-aggregation.md).

**The rewinding bound.** Let message $i$ have $\ell_i$ positions. With $`r^{*}`$ rounds, put $M_1=4K\ell_1$, and $`M_i=8(r^{*}-1)K\ell_i`$ for $i\ge 2$, which for three rounds is $16K\ell_i$. Put also

```math
\varepsilon=\sum_i\varepsilon_i2^{-b_i},\qquad\mathsf{c}=(M_1+17)2^{-b_1}+8\sum_{i\ge 2}M_i2^{-b_i},\qquad\mathsf{c}'=17+M_1+8\sum_{i\ge 2}M_i.
```

Let the history of a run *designate* at most one stub for each first query, and $n$ stubs in expectation. Each must have its queries in the history, with zero grinding bits. Let a procedure $\mathrm{Out}$ give each designated stub a valid body or $\bot$, using fresh randomness and without extending the history. Let $\mathsf{C}$ bound its expected total cost, whether it treats the stubs together or one by one. Then an extractor finds a witness for every stub that got a body, except with probability

```math
4K\mathsf{Q}\varepsilon+n\exp(-M_1/8)+\frac{9\mathsf{T}+\mathsf{cQT}+\mathsf{c}'\mathsf{C}}{\mathsf{W}}.
```

Its expected time is at most $`\mathsf{T}+\mathsf{C}+M_1(\mathsf{Q}2^{-b_1}(\mathsf{T}+t_{\mathsf{Dec}})+\mathsf{C})`$, where $`t_{\mathsf{Dec}}`$ is the time of the decoder.

**Theorem 6 (the wallet proof).** Put $\ell_1=n_1+n_1/\eta+1$, or $n_1+1$ if $\eta=1$. Put $\ell_2=n_2+1$ and $\ell_3=1$.

(a) *Rewinding.* Suppose that the accepted final proofs can be extracted without rewinding, in time $t_S$ each, except with probability $\kappa_S$. Let $\mathsf{Q}\ge 2^{\max_ib_i}$, and let $n$ be the expected number of distinct first queries among the accepted wallet proofs. Then the extractor of the knowledge game fails with probability at most

```math
\kappa_S+4K\mathsf{Q}\varepsilon+n\exp(-M_1/8)+\frac{9\mathsf{T}+\mathsf{cQ}(\mathsf{T}+t_S)}{\mathsf{W}}.
```

Its expected time is at most $`\mathsf{T}+(M_1+1)2^{-b_1}\mathsf{Q}(\mathsf{T}+t_{\mathsf{Dec}}+t_S)`$.

(b) *Few bodies.* Any $K+1$ distinct valid bodies for one record give a solution.

(c) *Ideal hashes.* Suppose that $h$ and $H$ are also random oracles that the relation does not evaluate, and that the bodies are shown. Let $\mathsf{Q}$ count the queries to all three hashes. Then extraction without rewinding fails with probability at most

```math
K\mathsf{Q}\varepsilon+\mathsf{Q}^2\big(2^{-\sigma_s-\min_ib_i}+2^{-\sigma_w-1}\big)+\binom{\mathsf{Q}}{K+1}2^{-\sigma_sK}.
```

(d) *Hiding.* Suppose that a salted leaf can be told from a salted leaf for 0 with advantage at most $\delta$. Let $`\mathrm{Adv}_H`$ be the advantage against $H(1,\cdot)$ as a pseudorandom function keyed by $\mathrm{slt}$, and let each statement be proved at most $n_x$ times. Take $b_1$ to be the maximum over the identifiers, and let $\mathsf{Q}$ count the provers' queries too. Both $\delta$ and $`\mathrm{Adv}_H`$ are taken against algorithms that can run the whole game. Then the advantage in the hiding game is at most

```math
n_x\mathsf{Q}2^{b_1+1-\sigma_s}+n_s(\mathrm{Adv}_H+\ell_1\delta).
```

*Proof.* (a) Give $\Pi_1$ and $\Pi_2$ an extra position 0, always read, that holds the clear part of $`\mathsf{m}_i`$, and let $`\Pi_3=\mathsf{m}_3`$. The verifier ignores $\mathrm{slt}$ and the nonces, $\mathrm{pub}$ is fixed before challenge 1, and storing the bit rows once for each fiber only restricts the prover. So Theorem 1 gives this IOP the same errors.

Treat $`\mathsf{m}_i`$ as the root of round $i$. The proof of the rewinding bound needs two facts about roots, and both hold. First, two openings of one root at one position, to different values, contain a collision of $h$. At position 0 they cannot exist at all. Second, the digests are cumulative, so a proof's tuple of roots for one round extends its tuple for the round before. That proof makes no use of the nonces in its queries, which are empty here.

Designate one accepted stub for each first query. Its witness serves for every proof with that query, since they share the statement. Let $\mathrm{Out}$ take the stub's body from the attacker's output, or extract it from a final proof, so that $`\mathsf{C}=\max(1,n)\,t_S`$. Distinct designated stubs have distinct round-$`i`$ queries with zero grinding bits, so $n\le\mathsf{Q}2^{-b_i}$. With the hypothesis on $\mathsf{Q}$, this gives $\mathsf{C}\le\mathsf{Q}2^{-b_i}t_S$ for every $i$. Hence $\mathsf{c}'\mathsf{C}\le\mathsf{cQ}t_S$, and the time bound follows in the same way.

(b) If the $K+1$ triples $`(\mathsf{m}_1,\mathsf{m}_2,\mathsf{m}_3)`$ all differ, they are $K+1$ inputs with the digest $`\mathsf{d}_3`$. Otherwise two bodies have the same roots and positions, and differ in an opening. Walk down its path from the root. Wherever the two values are equal, the inputs either collide or are equal too. They cannot be equal all the way down, since then the siblings, the entries and the salt would all agree.

(c) We exclude three events.

- A tree query gets an answer that an earlier query got at the same address, or a value that an earlier query holds for that address. This has probability at most $\mathsf{Q}^2/2^{\sigma_w+1}$.
- The log has $K+1$ inputs with the same value of $H$. This is the binomial term.
- A round-$`i`$ digest query is answered by the $`\mathsf{d}_i`$ of an earlier $`\mathsf{q}_i`$ with zero grinding bits. There are at most $\mathsf{Q}2^{-\min b_i}$ such queries in expectation, over all rounds, so this costs $\mathsf{Q}^22^{-\sigma_s-\min b_i}$.

When $`\mathsf{q}_i`$ is first asked, each of the first $K$ logged preimages of $`\mathsf{d}_i`$ gives a *candidate* prefix of a transcript. We read its $j$-th string by descending from $`\mathrm{rt}_j`$ in the log as it stood at $`\mathsf{q}_j`$, and put 0 wherever the descent fails. The candidates are fixed before the answer. So with probability at most $K\varepsilon_i2^{-b_i}$, the grinding bits are zero and a doomed candidate with $\mathsf{Dec}=\bot$ becomes alive. We exclude this too, at every query.

In an accepted proof, each digest query now precedes its $`\mathsf{q}_i`$, and each query on a path is unique and precedes the one above it. So the proof's prefixes are candidates that agree with all its openings. The last is alive, and therefore $\mathsf{Dec}$ succeeds on its first string.

(d) Let $\mathrm{Bad}$ be the event that a prover makes a round-1 query that was defined before its proof began, and let prover and simulator both output $\bot$ in that case. It is decided during the search for $`\mathrm{nc}_1`$, which uses $\mathrm{slt}$ only as the key of $H$. Replace that keyed function by a random one, at a cost of $`\mathrm{Adv}_H`$ for each proof. Because of the cap, a try repeats an earlier one with probability below $1/2$, so the search makes at most $2^{b_1+1}$ tries on average. If $`\mathsf{Q}_{\mathsf{x}}`$ earlier queries have this statement, each try hits one of them with probability at most $`\mathsf{Q}_{\mathsf{x}}2^{-\sigma_s}`$. Summing over the proofs gives the first term.

Without $\mathrm{Bad}$, no earlier query extends the final $`\mathsf{q}_1`$. So every query of the prover is fresh, or repeats one of its own failed tries. We can therefore draw the three challenges first, and use $\rho_i$ at the first fresh point of round $i$ whose grinding bits come out zero. This leaves the distribution unchanged, and fixes the opened positions before the salts are drawn. Replace the unopened leaves of the first tree by leaves for 0, one at a time, at a cost of $\delta$ each. Everything else, including the whole second tree, is a function of the tuple of Theorem 2, which the simulator samples. ∎

The number of rounds enters this proof only through the $M_i$. For the two-challenge variant, take $`\mathsf{m}_2=(\hat{w},\mathrm{rem},G,\mathrm{nc}_2)`$, $\ell_2=1$ and so $M_2=8K$, which leaves two digests in the stub.

Under a final proof, a circuit computes $h$ and $H$. So part (c) applies there only by one use of the random-oracle heuristic, as in Proposition 10 of [the page on challenges outside the circuit](../recursion/native-challenge-aggregation.md), which treats the case $K=1$. That step needs plain salted leaves, and a relation that avoids $h$ and $H$. A BLAKE3 statement under BLAKE3 trees avoids them only through its domain tags.

For plain salted leaves, a small $\delta$ in part (d) is a computational assumption on $h$. Lemma 8 of that page makes it statistical, with $\delta=2^{-j}$ on average over a public random string. The price is $2\sigma_w+2j$ truly random bits for each leaf, and two more hash calls for each opened one. At $j=128$, the running example would need 38 MB of true randomness, and its body would grow by about 2 kB. The term $`\mathrm{Adv}_H`$ would remain.

### Seeded randomness

Theorem 2 lets a first matrix meet only one set of challenges, since the $f$ mask bits of a wire hide just one value $`W_{iv}(r)`$. This matters for a wallet that expands its randomness from a seed. A clone, or a restored copy, might build the same masks again and open them under other challenges. The remedy is to derive the randomness from everything that can affect the proof.

**Proposition 7 (seeded randomness).** Derive all of the prover's randomness as $\mathrm{PRF}(\mathrm{seed};\mathrm{tag},\mathrm{id},\mathsf{x},\mathrm{pub},w)$, with the input injectively encoded, and with a uniform seed that is used only as this key. Let $\mathrm{tag}$ fix the instantiations and domain tags of $\mathcal{O}$, $H$ and $h$. Let it also fix a deterministic prover: the map from the randomness to the masks, tail wires, leaf salts and $\mathrm{slt}$, and the encoding, order and cap of the nonces. Then Theorem 6(d) holds with the advantage against the PRF added once for each seed, for a simulator that is also told which requests repeat earlier ones under the same seed.

*Proof.* Replace the PRF by a random function, one seed at a time. A new input gets fresh randomness. A repeated input has the same tag, and so the same deterministic prover and the same hashes. It gives the same proof, because the nonces are least and the split of $G$ into blocks is fixed. The simulator likewise repeats its output. ∎

So a clone or a restored wallet either repeats a proof exactly or uses new masks. Fresh randomness may also be appended to the PRF's input.

The tag is needed. Without it, two builds or two networks could expand one seed to the same rows, yet differ in their salts, nonces or hash tags, and so open those rows twice. For the same reason, a prover that grinds in parallel must still return the least nonce, although no verifier can test that it does. The proposition does not cover faults. A fault that changed a digest during a repeated request would make our prover open its rows twice as well, as in the attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic signatures.

## G. Merging: a sketch

A final proof cannot be merged again, because its hashes are the oracle. To merge repeatedly, we could treat a *merge proof*, one of our proofs whose circuit runs $\mathrm{Check}$ on others, as we treat a wallet proof. Its stub stays on chain, validators derive its challenges, and its body is dropped once a parent has checked it. Since a child could otherwise prove a true statement under the challenges of a false one, a merge proof must bind each child's whole record, identifier and statement included, in its own statement, and validators must check that binding against the records that they derive. It can run the unmasked protocol of Section C, since it is computed from the wallets' proofs and $\mathcal{O}$, and so reveals nothing that they do not.

The difficulty is extraction. To get a child's body by rewinding, the extractor needs many bodies of the parent, and each of those takes many bodies of the grandparent. The cost is exponential in the depth.

A direct route avoids this. Let a merge proof pack its children's bodies into a polynomial $\mathcal{W}$, and publish the value of $\mathcal{W}$ at a point chosen after it has committed. This is the out-of-domain sampling of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). An evaluation is linear, so the glue can enforce it, at the price of a fourth challenge. The value stays in the stub, and every later query must contain it.

**Lemma 5 (a public evaluation).** Let $\mathbb{A}$ be an extension of $\mathbb{K}$ of degree $c_a$. Fix a list of copy symbols that all sit at exponents below $P$ in their rows. Let $\mathcal{W}(w)\in\mathbb{A}[X]$, of degree below $k_w\ge 2$, pack these symbols of $w$, with $c_a$ to a coefficient. Insert a round after $(\Pi_1,\mathrm{pub})$, in which the verifier sends a uniform $\mathsf{a}\in\mathbb{A}$ and the prover answers with $\mathsf{y}\in\mathbb{A}$. Add to the glue the $c_a$ constraints that say $\mathcal{W}(\mathsf{a})=\mathsf{y}$.

Let $\Lambda(\mathsf{x},\Pi_1,\mathrm{pub})$ be the set of the $\mathcal{W}(w^{\mathcal{T}})$, over the Laurent members for which $w^{\mathcal{T}}$ is a witness for the original glue. Then $|\Lambda|\le L_1$. If no $\mathcal{W}\in\Lambda$ has $\mathcal{W}(\mathsf{a})=\mathsf{y}$, the escape bounds of Theorem 1 hold, with $N_g+c_a$ in place of $N_g$.

*Proof.* The new constraints are $\mathbb{K}$-linear in the copy symbols, and are fixed before challenge 1. If no member of $\Lambda$ satisfies them, then no $w^{\mathcal{T}}$ is a witness for the larger glue. ∎

The extractor reruns the attacker from the moment when $\mathsf{a}$ was drawn. Whenever the merge proof turns up in the result, at any depth, its stub shows another value. The attacker may falsify most of these, but if even a small fraction fit one polynomial of valid bodies, list decoding finds it. To see that enough of them do, consider a highest merge proof at which they do not. It has no parent, or its parent can be decoded, so we can get its bodies. But by Lemma 5, a merge proof with a valid body usually shows a value of one of just a few such polynomials. So there is rarely a merge proof of this kind at all. The argument takes a single step from parent to child, so its loss is polynomial in the number of merges. [Another page](../recursion/kept-symbol-merge-node.md) proves a theorem of this kind, for a design that keeps one evaluation of each merge proof's own body.

For our proof the route has two obstacles. First, a merge proof needs room to check two others like itself, field arithmetic included, and one check of the running example takes 11.5 million products (Section H). Most of them add up the glue's weights, so the glue would have to be regular enough for that sum to have a short form, such as a product of geometric series. Second, the loss is large. Validators must cap the number of merges, say at $N$. The fraction of true values that the argument yields is below $1/N$, and these values may be spread over $KL_1$ polynomials, so decoding takes on the order of $k_w(KL_1N)^2$ reruns for each merge. Two bodies of the running example fill $k_w\approx 2^{14}$ coefficients of 126 bits, so $N=2^{10}$ means about $2^{34}$ reruns even at $KL_1=1$, and the running example has $L_1=115$. A factor of $2^{34}$ in the collision term of Theorem 6(a), which is quadratic in the attacker's work, would take about 17 of its 57 bits.

## H. Parameters and costs

### Laying out BLAKE3

A BLAKE3 compression has 14 half-rounds, each made of four quarter-rounds. A quarter-round updates four 32-bit words $a,b,c,d$ in two like steps. A step adds $b$ and a message word to $a$, XORs $a$ into $d$ and rotates $d$, adds $d$ to $c$, and XORs $c$ into $b$ and rotates $b$. The changes in $d$ and $b$ reveal the new $a$ and $c$, so we need to commit to only half of the words, and to no carries. The letters here are local.

**Lemma 6 (BLAKE3 layout).** Commit to the two new values of $d$ and the two of $b$ in each quarter-round. Then a hash call with fixed counter, length and flag words takes 7,936 bits: 512 for the message, 256 for the chaining value, and 512 for each half-round. It takes 7,168 bit gates of degree at most 3, of which 3,360 are cubic. A half-round reads its own bits, the message, and the previous half-round or, for the first, the chaining value. The 256-bit output is linear in the last half-round.

*Proof.* Each new $a$ or $c$ is the XOR of the new $d$ or $b$, rotated back, with the previous one. So the state after a half-round is linear in its 512 bits, and the operands and results of its 16 additions are affine.

For $z=x+y\bmod 2^{32}$, the carries are $c=x\oplus y\oplus z$. The gates $c_0=0$ and $`c_{i+1}=\mathrm{maj}(x_i,y_i,c_i)`$, for $`i<31`$, have degree 2, and force $z$ by induction on $i$. For three operands, $x+y+m'\equiv u+v\pmod{2^{32}}$, where $u=x\oplus y\oplus m'$, and $v$ is their shifted majority, of degree 2. With $c=u\oplus v\oplus z$, the majority $\mathrm{maj}(u_i,v_i,c_i)=(u_i\oplus v_i)(u_i\oplus z_i)\oplus v_i$ has degree 3, except at $i=0$, where $v_0=0$. That makes 30 cubic gates in each of 112 additions. ∎

A cell holds one or two half-rounds, so it has 512 or 1,024 wires besides its tail wires. It reads 1,024 wires of its neighbors, so $P_t+P_b=1{,}024$ for the larger cells. For the smaller ones we add the length of the tail, which one of the two pieces must span, although no constraint reads it. The message, the chaining value and the output are exported as copies, with 15 symbols for every 256 bits at $s=18$. One more cell in each lane copies the lane's last output. The glue can then impose any $\mathbb{K}$-linear relation on these symbols.

The counter, length and flags are constants of a cell's type, and so are the same in all lanes. A payment would also need variable flags, selections, adders and range checks. Those take more types or slots, which we do not count.

### Sizes and times

[A few programs](../../code/short-proofs/three-coin-bit-iop) choose the parameters. Given a number of hash calls, a level, and a budget for the *encoded data* (the size of both matrices), [search.py](../../code/short-proofs/three-coin-bit-iop/search.py) looks for the smallest body. Then [bounds.py](../../code/short-proofs/three-coin-bit-iop/bounds.py) rebuilds each parameter set with integer domains and agreements, checks the hypotheses of Theorems 1 and 2, and evaluates the $\varepsilon_i$, with list sizes rounded down to integers. The sets with two challenges come from [variants.py](../../code/short-proofs/three-coin-bit-iop/variants.py), and have one hash call in each lane.

Here are the computed sizes for 512 MB of encoded data. Each entry gives level 100 and then level 128.

| Hash calls proved | Three challenges: body (kB) | Hash calls to check it | Two challenges: body (kB) | Hash calls to check it |
|-:|-:|-:|-:|-:|
| 140 | 77 / 100 | 1,610 / 2,050 | 141 / 191 | 2,480 / 3,340 |
| 500 | 100 / 134 | 1,990 / 2,690 | 190 / 248 | 3,320 / 4,330 |
| 1,000 | 123 / 162 | 2,420 / 3,210 | 245 / 317 | 4,230 / 5,460 |
| 2,016 | 150 / 201 | 2,920 / 3,940 | 346 / 459 | 5,940 / 7,880 |

The trees are binary, with 32-byte nodes and 64-byte salts, and every hash is BLAKE3. A body leaves out the roots, which the verifier can recompute. The subtrees are unbalanced, so the figures are means over the opened positions. With three challenges at level 100, the largest body is at most 1.2 kB above the mean.

Here are the parameters of the four three-challenge sets at level 100. The last is the running example.

| Hash calls | $`a,m,k_2,m_1,m'_2`$ | $`a_0,p^{*},e,n_Q,k^{*},P`$ | $n_1,A_1,t_1,L_1$ | $`n_2,A_2,t_2,L_2,L'_2`$ | $b_1$ |
|-:|-|-|-|-|-:|
| 140 | 1, 140, 535, 17, 24 | 2, 15, 34, 104, 1156, 204 | 262108, 20079, 23, 169 | 1132472, 43393, 17, 38, 518 | 9 |
| 500 | 2, 250, 525, 33, 46 | 1, 30, 67, 177, 2211, 335 | 262132, 27583, 26, 111 | 469260, 29329, 20, 22, 102 | 9 |
| 1,000 | 2, 250, 1039, 33, 46 | 1, 60, 125, 186, 4156, 625 | 262140, 37135, 30, 139 | 460698, 32858, 21, 24, 109 | 10 |
| 2,016 | 3, 336, 1035, 49, 68 | 1, 60, 127, 244, 6223, 889 | 262086, 44894, 33, 115 | 246816, 24488, 24, 16, 60 | 10 |

All four have $s=18$, $f=108$, $\phi=2$, $d=3$, $\pi=X^2+X$ and the extra fold. Their errors are $\varepsilon_1\le 2^{-90.8}$ and $\varepsilon_2,\varepsilon_3\le 2^{-80}$, and they grind $b_2=b_3=20$ bits. The four sets at level 128 have $f=126$, and also grind 18 or 19 bits in round 1.

In all eight sets, every count $\mathcal{M}$ of bad values is below $2^{49}$. Without the extra fold, the term $`\mathcal{M}_2/|\mathbb{F}|`$ would cap the four sets above at levels 85 to 89. Choosing the parameters again to reach level 100 would cost several kB.

[Our prover and verifier](../../code/short-proofs/three-coin-bit-iop/full/) run all eight sets. The statement is a chain $`x_{j+1}=\mathrm{BLAKE3}(x_j,x_{j-1})`$ with a secret start and a public end, so the glue reads almost every copy symbol. The hashes $h$, $H$ and $\mathcal{O}$ are BLAKE3 in keyed mode, with their tags and addresses as public keys, and the randomness is seeded as in Proposition 7. The statement's calls are not keyed, so the flag word keeps them apart from all three, while only the keys keep $\mathcal{O}$ apart from $h$ and $H$, which a final proof's circuit computes. The nonces have 3 bytes, so an honest prover gives up with probability about $2e^{-16}\approx 2^{-22}$. It gives up again on the same request, unless it appends fresh randomness to the PRF's input. The digests have 32 bytes, and $H$ chains on the previous one. With shorter digests the chain must keep the full 32 bytes. Over 32 proofs for each set, the mean body and the mean number of hash calls [are within 0.1% of the computed values](../../code/short-proofs/three-coin-bit-iop/full/check.out). [The times](../../code/short-proofs/three-coin-bit-iop/full/time.out) are for one core of an Intel Xeon 8488C, with AVX-512 and GFNI, and include the mean time for grinding.

| Hash calls proved | Proving (s) | Peak memory (MB) | $\mathrm{Check}$ (ms) | Products in $\mathbb{F}$ for $\mathrm{Check}$ (millions) |
|-:|-:|-:|-:|-:|
| 140 | 0.49 / 0.46 | 133 / 94 | 1.7 / 2.3 | 1.0 / 1.2 |
| 500 | 0.51 / 0.52 | 79 / 70 | 3.3 / 4.3 | 2.8 / 3.6 |
| 1,000 | 0.66 / 0.66 | 107 / 97 | 6.0 / 7.6 | 6.0 / 7.7 |
| 2,016 | 0.78 / 0.83 | 90 / 87 | 12 / 14 | 11.5 / 15.6 |

A validator derives the record in about 20 µs. In the running example, encoding and hashing the two matrices takes 0.42 s, the quotients 0.15 s and grinding 0.05 s. The prover never holds an encoded matrix. It encodes one coset of the domain at a time, hashes those columns, keeps only the tree, and computes the opened columns again at the end. So the budget for encoded data sets the wallet's time rather than its memory.

A larger budget gives a smaller body, because a longer code needs fewer opened columns. For 2,016 hash calls and three challenges we compute:

| Encoded data | 64 MB | 128 MB | 256 MB | 512 MB | 1 GB |
|-|-:|-:|-:|-:|-:|
| Body at level 100 (kB) | 239 | 194 | 168 | 150 | 140 |
| Body at level 128 (kB) | 363 | 266 | 227 | 201 | 185 |

At level 256, with 48-byte nodes, 96-byte salts and 512 MB of encoded data, the body takes 299, 390, 477 and 603 kB for 140, 500, 1,000 and 2,016 hash calls.

The hash calls to check a body count only its hashing: one for every 64 bytes, plus the tree nodes. A circuit that runs $\mathrm{Check}$ must also do its field arithmetic, and most of that is in the glue. In the running example, about 60 copy symbols for each of 2,016 calls have weights in $\mathbb{E}$, to be added up at 33 points. So the $\mu_Q(x_j)$ take 9.4 million of the 11.5 million products in $\mathbb{F}$. The $\nu_Q(x_j)$ take another million, and the right sides of the conjugate claims take 264,000.

### What Theorem 6 gives at these sizes

[We count](../../code/short-proofs/three-coin-bit-iop/bounds.py) the [bits](../../conventions.md#security-bounds) $\log_2\mathsf{T}$ at which a bound reaches $1/2$, with $\mathsf{Q}=\mathsf{T}$ and the best $K$. For part (a), we take $\kappa_S=0$ and $t_S\ll\mathsf{T}$, and assume that the concrete hashes have the generic work factors in Section J of [the page on challenges outside the circuit](../recursion/native-challenge-aggregation.md). In practice $H$ keeps one running state, as wide as a tree node, and collisions of that state cap $\mathsf{W}$. The table is for a width of 256 bits, and its ranges are over the four three-challenge sets at 512 MB.

| Digest (bytes) | Stub (bytes) | Part (a), level 100 | Part (a), level 128 | Part (c), level 100 | Part (c), level 128 |
|-:|-:|-:|-:|-:|-:|
| 21 | 63 | 55–56 | 58–59 | 88 | 92–93 |
| 24 | 72 | 56 | 58–59 | 96 | 104–105 |
| 32 | 96 | 56–57 | 59–60 | 97 | 125 |

Part (a) is held down by its term $\mathsf{cQT}/\mathsf{W}$. That is quadratic in the attacker's work, so the reduction keeps less than half of the roughly 127 bits of $\mathsf{W}$. Level 128 does better mainly because it grinds more in round 1, which lowers $\mathsf{c}$. With $b_1=20$, level 100 gives 57 to 60 bits, and the two-challenge sets, which grind 18 to 20 bits there, give 60 to 62. Some sets for other budgets have a smaller $b_1$, and fall up to 4 bits below the table unless they grind more.

A wider state helps more. With 384 bits and $b_1=20$, part (a) at level 100 gives at least 78, 87 and 90 bits for the three lengths of digest. But this also widens the tree nodes and the hashing of all the columns and clear data, so the sizes and hash calls above no longer apply. The sets at level 256 are sized for nodes of that width, and grind 4 or 9 bits in round 1. With 48-byte digests, and so a stub of 144 bytes, they give 86 to 88 bits in part (a) and just under 192 in part (c).

The extractor's time matters too. An argument about a ledger would use the extracted witnesses to find a collision in the statement's own hashes, so those must hold for that long, decoding included. Decoding so near the Johnson bound is slow, but the analysis may use any larger $A_1$. At the least $A_1$ with $A_1^2>2n_1(D+2e)$, the decoder needs no multiplicities, and we estimate $`mn_1^2<2^{45}`$ operations for the sets at level 100. Their $\varepsilon_2$ rises to at most $2^{-64}$, which [does not move](../../code/short-proofs/three-coin-bit-iop/exact.py) the table's figures for part (a). With 32-byte digests, and generic 256-bit hashes in the statement, this step of such an argument would also give 57 bits.

With the larger $A_1$ and 32-byte digests, part (c) at level 100 [would fall](../../code/short-proofs/three-coin-bit-iop/bounds.py) from 97 bits to 83–88, so its figures keep the stated $A_1$. There a multiplicity of 13 is enough in all eight sets, and even plain elimination decodes a proof in fewer than $2^{82}$ operations, with no queries.

### Compared with our other wallet proofs

| Wallet proof | Stub (bytes) | Upload (kB) | Hash calls to check it |
|-|-:|-:|-:|
| Three challenges, level 128 | 96 | 201 | 3,940 |
| [Ten messages](../recursion/native-challenge-aggregation.md) | 348 | 120 | 1,760 |
| [Ordinary recursion](blake3-leaf-proof.md) | 0 | 89 | 1,466 |
| [Encrypted witness](../recursion/registered-escrow-leaves.md), mode 1 | 24–29 | 2,450–2,500 | |

The ten-message proof's statement has adders and products as well as hash calls. With round errors of $2^{-130}$ (Theorem 11 of its page), its rewinding bound gives 57 bits. Of its 348 bytes, 28 are a salt and nonces, which Section F would move into the body. Checking it takes 1,760 hash calls, with ternary trees, and 703 field products, against our 3,940 and 15.6 million.

Ordinary recursion is the cheapest in every column, but its soundness is heuristic.

The last line is not like for like. That proof uploads its whole witness, encrypted under the wallet's own registered key, which a reduction can read from the log of queries. It has two challenges but leaves only one digest, because in mode 1 the final proof draws the second challenge for the whole batch. That takes a round trip between wallet and aggregator. Its bound gives 100 to 120 bits, given correct circuits, but with tree nodes of 320 bits or more, against our 256.

Two more of our pages give proofs for other statements. Part A of [the supplement to Release, then absorb](release-absorb-proofs.md) also reaches three challenges, with a single Merkle root, for repeated bit circuits. [Proofs with one challenge](single-challenge-proofs.md) leave 29 to 32 bytes, and upload 0.38 to 2.99 MB for 74 hash calls.

## I. Tests, open problems and related work

### Tests and Lean proofs

[Our toy implementation](../../code/short-proofs/three-coin-bit-iop/toy.py) runs the prover, the verifier and the simulator of the compiled three-challenge protocol, with five lanes, $s=8$, $e=4$ and the extra fold. We wrote thirteen cheating strategies against it, and the verifier rejected each in every trial. One puts an entry outside its field. The other twelve were accepted in every trial once the matching check or condition was removed. In a separate test, a cheater who fits only some columns of the first matrix, and so should pass sometimes, passed 83 of 600 trials, where we predict 82. For zero knowledge, the toy takes one witness's view, and solves for randomness that gives the same view from a second witness.

The toy does not exercise the decoder, the bad values of Fact M, or partial agreement on the second matrix. At full size, [the verifier](../../code/short-proofs/three-coin-bit-iop/full/) refuses proofs with a flipped bit or a changed nonce. It also refuses provers that use a false gate, a false statement or a cut chain, fold other bits than they committed, alter their last message, skip the grinding or set a padding bit. It accepts each changed nonce and each of those provers once the matching checks are removed. [A separate script](../../code/short-proofs/three-coin-bit-iop/blake3_layout.py) tests the layout of Lemma 6, on a BLAKE3 test vector and on altered traces.

[Lean proves](../../lean/short-proofs/three-coin-bit-iop) several algebraic and counting steps, each on its own. They are Lemma 1, Lemma 2(a) and (b), the formulas of Lemma 3 for $\mathrm{rem}[0]$ and for the glue, the conjugate claims in Lemma 4, and the step of Theorem 1 in which the conjugate claims determine the fold. The theorems that join these steps are argued on paper.

### Open problems

The main open problem is a cheap way to do the verifier's field arithmetic inside a circuit. The size of the final proof depends on it, and so does merging. A final proof like the ten-message proof's would already add 260 bytes to each transaction, nearly three times our stub.

We also leave these questions open.

- Are three challenges really better than two? Proposition 4 separates only our own protocols.
- Can many wallet proofs share their third challenge, and can the protocol be combined with an encrypted witness?
- Does zero knowledge need the mask $M''$?
- Can an extractor still work when the attacker sees simulated proofs, now that the salt is hidden inside the digests?
- What do the compiled proofs guarantee against quantum attackers, and what do they give a whole ledger?

### Related work

Beyond the works credited above, several nearby ones use out-of-domain points. [Arnon, Chiesa and Yogev](https://eprint.iacr.org/2023/1062) use them with quotients, to keep successive oracles consistent. [Zhang et al.](https://eprint.iacr.org/2026/1561) in LiftWHIR, and [Jia et al.](https://eprint.iacr.org/2026/2147) in ReedWeave, combine such points with interleaved codes.

There are several other ways to prove statements about packed bits. [Cascudo and Giunta](https://eprint.iacr.org/2021/694) embed many bits in each element of a large binary field, [Diamond and Posen](https://eprint.iacr.org/2023/1784) work over towers of binary fields, and [Abdugafarov et al.](https://eprint.iacr.org/2026/855) treat bit strings as polynomials.

Repeated folding of tensor codes leads to linear-time provers in the work of [Bootle, Chiesa and Liu](https://eprint.iacr.org/2020/1527), who add zero knowledge, and of [Bootle, Chiesa, Guan and Liu](https://eprint.iacr.org/2022/1056), who handle every field. [Bünz, Fenzi, Rothblum and Wang](https://eprint.iacr.org/2025/2065) build nearly optimal polynomial commitments from tensor codes. For zero knowledge in very few rounds, [Ben-Sasson, Chiesa, Gabizon and Virza](https://eprint.iacr.org/2016/021) give two-round proofs of quasilinear length, and [Gur, O'Connor and Spooner](https://eprint.iacr.org/2024/1854) prove a zero-knowledge PCP theorem.

On merging, [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) accumulate proofs with hashes alone, to a bounded depth, and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) do so to any depth in linear time. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially no security when circuits may call the oracle and extraction needs no rewinding, and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study how its security depends on depth.
