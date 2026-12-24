# A fast zero-knowledge proof for hundreds of hidden hash calls

When a shielded payment is built from hashes alone, the wallet may have to prove hundreds of hash calls without showing their inputs: it opens commitments and climbs Merkle trees. How quickly can it do that on its own, without [hiring a server](../zero-knowledge/private-server-proving.md)?

Our test statement has the shape of 18 Merkle paths. It consists of 18 chains of 18 calls to TurboSHAKE128, the hash that [Bertoni et al.](https://eprint.iacr.org/2023/342) build on twelve rounds of the Keccak permutation. Each call hashes five secret 32-byte values, and its digest is one of the five in the next call. Which one is also secret. Only the last digest of each chain is public.

For these 324 calls we give a hash-based, non-interactive proof whose size is 47.1 kB. A prototype whose hashing is simplified produces the proof on a single core in around 1.1 ms when it is *warm* (its tables already built and held in cache), and in around 15 ms when run in a new process.

We prove the protocol secure in the random-oracle model, against classical attackers. Every round has error at most $2^{-128}$, as our [profile P1](../../conventions.md#security-bounds) asks. With $Q$ oracle queries in all, the probability that a proof is accepted and no witness can be extracted is at most $Q/2^{128}+2Q^2/2^{256}$ (Theorems 1 and 2). A proof made with true randomness can be simulated without the witness, within $`2560\,Q/2^{256}`$ (Theorem 3). A wallet can also expand its randomness from a secret key, in such a way that, barring faults, running the prover again shows only whether the request was the same (Theorem 4).

## The idea

**Commit to very little.** Twelve Keccak rounds contain 19,200 AND gates, and encoding and hashing all their outputs would be slow. We commit to 3,328 bits per call: the input state, the state after six rounds, and 128 bits of bookkeeping. Everything else is reached by sumchecks, as in the GKR protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396). A claim about the output of a round becomes a claim about its input, for all calls at once, until it is a claim about committed bits. The checkpoint in the middle turns 324 computations of twelve rounds into 648 *copies* of six rounds, so there are only six sumchecks to send.

**Stay with bits as long as possible.** A sumcheck's first challenge turns every bit into a 128-bit field element, and from then on each gate costs field multiplications. So the prover does the work of the first rounds before it sees their challenges, while a product is still an AND.

Take one wire in three copies, with bits $f_0,f_1,f_2$, and form the polynomial $f_0(1+X)+f_1X+f_2(X^2+X)$. Its values at 0 and 1 are $f_0$ and $f_1$, and its top coefficient, the "value at $\infty$", is $f_2$. Multiplying two such polynomials evaluates an AND gate in all three copies at once. For example, the bits $(1,0,1)$ give $1+X^2$ and the bits $(0,1,1)$ give $X^2$. The product $X^2+X^4$ vanishes at 0 and at 1 and has top coefficient 1, which spells $(0,0,1)$.

The sumcheck needs the whole product, which has degree at most 4 and is fixed by five values. The field GF(4) has exactly five points if we count $\infty$, and a product in it costs only three ANDs. With four variables we cover $3^4=81$ copies, and the points form a grid of $5^4=625$. Since the product's coefficients are bits, its values on the grid amount to just 625 bits.

A weighted sum of each bit over all the gates gives 625 field elements, which answer the first four rounds for any challenges. So by the time that gates need field multiplications, the tables are 81 times shorter. The same trick is usually played with two copies per variable, where it needs 729 bits to cover only 64 copies.

**Multiply by polynomials.** The commitment is in the style of Ligero: a Merkle tree over Reed–Solomon codewords, called *rows*. The prover sends random combinations of the rows, and the verifier checks them at a few points. We would like to argue that bad rows pass on no large set of points, by a union bound over all such sets. At our sizes that bound loses over 2,000 bits, and a combination with 16-bit scalar coefficients pays for only 16 of them. But if the coefficients are random *polynomials* of degree below 79, a combination pays for $79\cdot 16$ bits and is only a tenth longer. Two combinations are enough. Each opened point is then worth 1.5 bits of soundness, against 0.88 on the same code for [the usual tests](../../06-short-proofs.md), which work up to the Johnson radius.

The price is that the rows are only shown to be *fractions* of polynomials. A last step, the *gadget*, rules out true fractions while it checks the final claim.

**Hide with one-time pads.** The prover commits to random pads beside the witness and adds a fresh one to each sumcheck message. The verifier's checks are almost all linear, so it can carry the unknown pads along as one more linear claim, which is settled when the commitment is opened.

## What it costs

[Our prototype](../../code/short-proofs/hidden-hash-call-proof/README.md) produced these figures. It uses a simplified version of the hashing in the protocol that we prove (Section H). The bounds above cover only the parameters in the first row of the table. The other rows show how the prototype scales. The runs with 432 and 504 calls drop the checkpoint and send a sumcheck for every one of the twelve rounds. Each time is a [median](../../code/short-proofs/hidden-hash-call-proof/times.out) measured on one core of an Intel Xeon 8488C.

| Calls | Proof (kB) | Proving, warm (ms) | Proving, new process (ms) | Verifying (ms) |
| --- | --- | --- | --- | --- |
| 324 of TurboSHAKE128 | 47.1 | 1.07 | 15 | 4.9 |
| 432 of TurboSHAKE128 | 50.3 | 1.29 | 14 | 3.0 |
| 504 of TurboSHAKE128 | 50.5 | 1.56 | 17 | 3.8 |
| 324 of SHAKE128, with 24 rounds | 49.7 | 2.05 | 17 | 4.6 |

The proving columns count grinding and checking the witness. They do not count fetching it, and at 324 calls the witness is 52 kB.

It is quite possible that a wallet starts cold. Nine in ten fresh processes proving 324 calls finish within approximately 16 ms and use about 24 MB of memory. Setup accounts for 9 ms of that time and the first proof for 1.3 ms, while starting and ending the process use up the remainder. A wallet that runs the verifier on its own proof before sending it spends the verifier's time on top of this.

Each TurboSHAKE128 call in the batch of 324 uses 3.3 µs of proving time, about 120 times the [0.027 µs](../../code/short-proofs/batch-keccak-prover/times.out) that vector code spends on the bare computation. Our [batch Keccak prover](batch-keccak-prover.md) offers no hiding. Working in batches of $2^{19}$, it spends approximately 1.5 µs per call on its layers, commitment and opening (see Section G of that page).

This speed comes at the expense of proof size. Our [short standalone wallet proof](standalone-leaf-proof.md) trades the other way: for a payment with exclusion proofs, which makes 337 SHAKE calls, it takes 23.6 kB and 54 ms warm, with its checks. Add one upload to the proving time, and that proof lands before this one on links slower than about 3.5 Mbit per second.

## Where it stops

The statement measures the cost of hashing. A real payment also needs comparisons, amounts and signatures.

The oracle must be one that the statement never calls, so it cannot be built from Keccak. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show how a GKR-style proof can fail when its circuit computes the challenge hash. The wiring of the calls must also be fixed and hashed into the transcript. The theorems do not cover wiring that the prover chooses, and [Dao, Miller, Wright and Grubbs](https://eprint.iacr.org/2023/691) show what can go wrong when a transcript leaves public data out.

Against quantum queries, the bound on the extractor's failure reaches 1/2 at $2^{62.2}$ queries, after a small change to the hash inputs (end of Section F). Zero knowledge against quantum queries is not proved.

The proof cannot be merged with others or *rerandomized* into an unlinkable one. Simulation extractability, which would allow extraction from an attacker who has seen simulated proofs, is not proved. Checking our proof within another proof would depend on the random-oracle heuristic and would call for a different prover, because the verifier's hash function is not Keccak. Counting calls of 64 bytes, [we find](../../code/short-proofs/hidden-hash-call-proof/counts.py) that the verifier makes about 1,800 hash calls; roughly 600 of them expand the polynomial multipliers and roughly 730 check the Merkle openings. Evaluating the multipliers requires another 1.5 million 16-bit products. [Deriving the multipliers from a short seed](seeded-polynomial-pin.md) is better suited to recursion: the prototype on that page merges two of its own proofs in 1,475 calls, using a circuit that lacks a security proof.

## Related work

The commitment descends from Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). With scalar multipliers and the smallest threshold, Lemma 1 is the degree-enforcing commitment that Feneuil and Rivain use in [Threshold Computation in the Head](https://eprint.iacr.org/2023/1573) and [SmallWood](https://eprint.iacr.org/2025/1085). [Jo](https://eprint.iacr.org/2026/1432) has the count that improves its error at larger thresholds, also for scalars.

Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster) has sumcheck rounds on three copies at a time, and the use of the Frobenius map to reach bits packed in field elements. [Diamond and Posen](https://eprint.iacr.org/2024/504) describe it and compare it with their ring switching. Doing the first rounds on small values follows [Bagad, Domb and Thaler](https://eprint.iacr.org/2024/1046) and [Bagad, Dao, Domb and Thaler](https://eprint.iacr.org/2025/1117). On a binary axis, Lemma 2(b) is the round of [Gruen](https://eprint.iacr.org/2024/108) (Section 3), which leaves the weight out of the polynomial sent and omits the value that the claim fixes. Hiding a sumcheck under committed pads follows [Frigo and shelat](https://eprint.iacr.org/2024/2010). The step to a non-interactive proof follows the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), which [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) analyze from round-by-round soundness.

[Kostrzewa et al.](https://eprint.iacr.org/2025/1764) also prove Keccak without committing to its rounds. [Liu and Zhang](https://eprint.iacr.org/2025/594) and [Hu et al.](https://eprint.iacr.org/2025/717) speed up sumchecks for Boolean circuits in general, and [Setty](https://eprint.iacr.org/2026/1656) proves large batches of hashes over binary fields.

## A. Notation, relation and games

Challenges mostly lie in $`K=\mathrm{GF}(2^{128})=\mathbb{F}_2(x)`$. Committed symbols lie in its subfield $F=\mathrm{GF}(q)$, $q=2^{16}$, and $\theta_1,\ldots,\theta_8$ is a basis of $K$ over $F$. The characteristic is 2, so adding and subtracting are the same, and squaring is an automorphism $\varphi$ of $K$. We write $`F[X]_{<d}`$ for the polynomials of degree below $d$, and $\langle a,b\rangle=\sum_i a_ib_i$.

**Keccak.** A state $S$ has 25 *lanes* of 64 bits, with bits $`S_{l,z}`$ for $`l<25`$ and $`z<64`$. A round is $S'=\chi(LS)+RC$, where $L$ is an invertible $`\mathbb{F}_2`$-linear map and $RC$ is a constant in lane 0. The lanes form five *planes* of five, and $\chi$ acts within each plane at each $z$:

```math
\chi(b)_i=b_i+b_{i+2}+b_{i+1}b_{i+2}\qquad(\text{indices modulo }5).
```

A *call* has $2J$ rounds, with $J\ge 2$. TurboSHAKE128 has $J=6$ and SHAKE128 has $J=12$.

To compare states, we pack pairs of lanes into elements of $K$. *Cell* $p$ is $`\sum_zx^zS_{2p,z}+x^{64}\sum_zx^zS_{2p+1,z}`$, and cell 12 is lane 24 alone. A cell is zero exactly when its bits are. *Slot* $`s<5`$ is the pair of cells $2s,2s+1$, which holds one 32-byte value.

**The relation.** A fixed map gives each call $c$ a parent $\mathrm{par}(c)$, or none. The statement $\mathsf{x}$ gives a digest $\mathrm{pub}(c)\in K^2$ for each call without a parent. A witness $\mathsf{w}$ gives every call an input state whose cells 10 to 12 equal the constant $\mathrm{fix}$, the sponge's padding and capacity. Output cells 0 and 1 of each call $c$ must equal some slot of the input of $\mathrm{par}(c)$, or $\mathrm{pub}(c)$ if there is no parent.

**Copies.** A copy $I=(c,\sigma)$, with $`\sigma\in\{0,1\}`$, is half of a call. It runs rounds $\sigma J+1,\ldots,\sigma J+J$ on a state $S^0(I)$, giving $S^1(I),\ldots,S^J(I)$. The copies are arranged in a grid $`\{0,1,2\}^a\times\{0,1\}^b`$, with $a$ *ternary* axes and $b$ *binary* ones, of which $\sigma$ is one. We will have $3^4\cdot 2^3=648$ copies.

The state $S^0(I)$ has an extra lane, number 25. At $\sigma=0$, four of its bits are the *selectors* $e_1(c),\ldots,e_4(c)$. Setting $e_s(c)$ says that the digest of $c$ sits in slot $s$ of its parent, and setting none selects slot 0. The other bits of lane 25 have weight zero in every claim.

For knowledge soundness we show that a prover without a witness must be lucky in some round.

**Definition 1 (round-by-round knowledge).** Consider a public-coin proof with messages $m_i$ and uniform challenges $\xi_i$, in which only $m_1$ is an oracle, read at a few points. It has errors $\varepsilon_i$ with extractor $\mathcal{E}(\mathsf{x},m_1,\xi_1,m_2)$ if every prefix ending in $m_i$ defines a *bad set* $`\mathcal{B}_i`$ with $`\Pr[\xi_i\in\mathcal{B}_i]\le\varepsilon_i`$, and the extractor outputs a witness on every accepted transcript that avoids all the bad sets.

**Definition 2 (knowledge).** An attacker with access to the random oracle outputs $(\mathsf{x},\pi)$, and the verifier runs. The extractor gets the ordered list of the queries of both, and does not rewind. The knowledge error is the probability that the verifier accepts and the extractor outputs no witness.

**Definition 3 (zero knowledge).** An attacker with access to the random oracle picks $(\mathsf{x},\mathsf{w})$ in the relation. It gets either the prover's output or that of a simulator, which sees only $\mathsf{x}$ and may program the oracle. It goes on querying and guesses which. In the *replay* game it makes many requests $(\mathsf{B},\mathsf{x},\mathsf{w},\nu)$, each with a conforming build $\mathsf{B}$ of the prover (Section G) and a request nonce $\nu$ of its choice. There the simulator also learns which requests are equal.

## B. Testing the rows with polynomial multipliers

An honest row lists the values of a polynomial of degree below $k$ at $n$ evaluation points. A dishonest prover may commit to any *words* $U_i$, that is, any functions on those points. The verifier picks multipliers of degree below $\rho$ and asks for $s$ combinations of the words, which should then have degree below $k+\rho-1$. Combination $a$ also includes a committed mask $U_a^0$, for hiding.

The test cannot show that the words are polynomials. Suppose that one word is $1/(X-\beta)$, for some $\beta\in F$ that is not an evaluation point. Its product with a multiplier is a polynomial whenever the multiplier vanishes at $\beta$, which happens with probability $1/q$ however large the degree. So the lemma concludes only that the words are fractions, with one denominator of low degree.

**Lemma 1 (polynomial-multiplier test, with masks).** Let $r=\rho-1$, $N=k+r$ and $`A^{*}\ge A=k+2r+1`$. Fix any words $U_i$ and $U_1^0,\ldots,U_s^0$ over $F$ on $n$ points of $F$, and draw each $`z_{a,i}`$ uniformly from $`F[X]_{<\rho}`$. Except with probability

```math
\varepsilon_1=q^{-s\rho}\binom{n}{A}\Big/\binom{A^{*}-\rho}{N},
```

the following holds. Whenever polynomials $`g_a\in F[X]_{<N}`$ equal $`U_a^0+\sum_iz_{a,i}U_i`$ for all $a$ on a set $S$ of at least $`A^{*}`$ points, there are $D\ne 0$ of degree at most $r$ and $`P_i\in F[X]_{<N}`$ with $DU_i=P_i$ on $S$. The fractions $P_i/D$ depend only on the words and $S$.

*Proof.* For a set $S'$ of at least $N$ points, let $\mathcal{V}(S')$ be the space of its possible denominators: those $`D\in F[X]_{<\rho}`$ for which every $DU_i$ agrees on $S'$ with a polynomial of degree below $N$. Call $S'$ *rigid* if $\mathcal{V}(S')=0$. Supersets of rigid sets are rigid. Say that a set *passes* if each of the $s$ combinations agrees on it with a polynomial of degree below $N$. We must bound the probability that a rigid set of at least $`A^{*}`$ points passes.

*One set.* Let $\lvert T\rvert=A=N+\rho$, and let $(u,v)$ be the coefficient of $X^{A-1}$ in the polynomial that interpolates $uv$ on $T$. This form is a sum over $T$ with nonzero weights, so it is nondegenerate. Polynomials of degree below $N$ are orthogonal to those of degree below $\rho$. By counting dimensions, a word has degree below $N$ on $T$ exactly when it is orthogonal to $X^l$ for all $`l<\rho`$.

Write $`z_{a,i,j}`$ for the coefficients of $`z_{a,i}`$. Combination $a$ then has degree below $N$ on $T$ exactly when the linear map

```math
z_a\mapsto\Big(\sum_{i,j}z_{a,i,j}\,(X^{j+l},U_i)\Big)_{l<\rho}
```

takes one particular value, fixed by $U_a^0$. The map fails to be onto exactly when some nonzero $D=\sum_ld_lX^l$ has $(X^j,DU_i)=0$ for all $i$ and all $`j<\rho`$, which says that $D\in\mathcal{V}(T)$. So a rigid $T$ passes with probability $q^{-s\rho}$.

*A large rigid set has many small ones.* Let $S$ be rigid, with $m=\lvert S\rvert>A$, and let $R_0\subset S$ have $N$ points. Interpolation on $R_0$ fixes each $P_i$ as a function of $D$, so $`\bigcap_{y\in S}\mathcal{V}(R_0\cup\{y\})=\mathcal{V}(S)=0`$. The space of all $D$ has dimension $\rho$, so $R_0$ with at most $\rho$ further points is already rigid.

Call $y$ a *core point* if $`S\setminus\{y\}`$ is not rigid, so that $y$ lies in every rigid subset. If there were $\rho+1$ core points, we could choose $R_0$ to avoid them, since $m\ge N+\rho+1$, and the rigid set built on $R_0$ would miss one. So there are at most $\rho$.

Let $\nu(m)$ be the least number of rigid $A$-subsets in a rigid set of $m$ points. Counting pairs of such a subset and a point outside it gives $(m-A)\nu(m)\ge(m-\rho)\nu(m-1)$. Since $\nu(A)=1$,

```math
\nu(m)\ge\prod_{j=A+1}^m\frac{j-\rho}{j-A}=\binom{m-\rho}{N}.
```

*The bound.* If a rigid set of at least $`A^{*}`$ points passes, so do its subsets, and hence at least $`\binom{A^{*}-\rho}{N}`$ rigid $A$-sets pass. The expected number that pass is at most $\binom{n}{A}q^{-s\rho}$, and Markov's inequality gives $\varepsilon_1$. Finally, for two solutions on $S$, the polynomial $`P_iD'-P'_iD`$ has degree below $A$ and vanishes on $S$, so it is zero. ∎

Our parameters have $`A^{*}=A`$, where the divisor is 1 and the argument is a plain union bound. The case of one combination is Theorem 1(b) of [the general study of polynomial multipliers](reed-solomon-polynomial-multipliers.md). [Ligero with polynomial challenges](ligero-polynomial-challenges.md) has the test without masks, with further error terms.

## C. Sumcheck rounds

The protocol shrinks its claims with two kinds of round. A *grid round* removes one axis from a weighted sum of products, and a *halving* cuts the length of an inner product in two.

On a binary axis we interpolate with $L_0=1+X$ and $L_1=X$. A ternary axis adds $L_2=X^2+X$. For a point $\tau$, with one coordinate $`\tau_{\alpha}\in K`$ per axis, and a table $f$ on the grid, put

```math
w_{\tau}(I)=\prod_{\alpha}L_{I_{\alpha}}(\tau_{\alpha}),\qquad\hat{f}(\tau)=\sum_Iw_{\tau}(I)f(I).
```

In a grid round the prover sends a polynomial $h=\sum_ih_iX^i$. Its values at 0, 1 and $\infty$, weighted by the $L_s(\tau)$, should add up to the claim. That weighted sum is $`\Lambda_{\tau}h=h_0+\tau(h_1+h_2)`$ on a binary axis, and $`\Lambda_{\tau}h=h_0+\tau(h_1+h_2+h_3)+\tau^2h_4`$ on a ternary one. Here $\tau$ stands for the coordinate on the axis in question.

**Lemma 2 (grid round).** Let $d=2$ on a binary axis and $d=4$ on a ternary one.

- (a) $`\Lambda_{\tau}(L_sL_{s'})`$ is $L_s(\tau)$ if $s=s'$, and 0 otherwise.
- (b) Let $`T=\sum_j\sum_Iw_{\tau}(I)A_j(I)B_j(I)`$. Along one axis replace each table $A_j$ by $\sum_sL_s(X)A_j(s,\cdot)$, and likewise $B_j$. Keep the weights of the other axes, and call the sum $h(X)$. Then $\deg h\le d$, $`\Lambda_{\tau}h=T`$ and $`h(\xi)=T+\sum_{i=1}^d\kappa_i(\xi)h_i`$, where $\kappa_i(\xi)=\xi^i+\tau$ for $i\le 3$ and $\kappa_4(\xi)=\xi^4+\tau^2$. After all axes the sum is $`\sum_j\hat{A}_j(\xi)\hat{B}_j(\xi)`$.
- (c) For $\mathrm{err}\ne 0$ and any $\delta_1,\ldots,\delta_d$, the polynomial $\mathrm{err}+\sum_i\kappa_i(\xi)\delta_i$ has at most $d$ roots $\xi$.
- (d) If no $`\tau_{\alpha}`$ is 0 or 1, an unweighted term $\sum_IA(I)B(I)$, with any tables, can join $T$ with no extra message or degree.
- (e) For tables of bits, the product over $a$ ternary axes is fixed by $5^a$ bits, which can be computed with $(3\cdot 5^a-3^a)/2$ ANDs.

*Proof.* (a) Expanding gives $`\Lambda_{\tau}h=(1+\tau)h(0)+\tau h(1)+(\tau^2+\tau)h_4`$. Among the products $`L_sL_{s'}`$, only $L_0^2$ is nonzero at 0, only $L_1^2$ is nonzero at 1, and only $L_2^2$ has degree 4. In each case the value is 1. Part (b) follows from (a) by bilinearity, on eliminating $h_0$. In (c) the coefficient of $\xi^i$ is $\delta_i$, and if all of these vanish the polynomial is the constant $\mathrm{err}$. For (d), use the tables $`A/w_{\tau}`$ and $B$.

(e) The product has coefficients in $`\mathbb{F}_2`$ and degree at most 4 along each axis. So it is fixed by its values on the grid whose axes each have the four points of GF(4) and $\infty$, and each value is the product of the factors' values. The $3^a$ points with coordinates in $`\{0,1,\infty\}`$ each cost one AND and give one bit. Squaring pairs up the other points and conjugates their values. Each of the $(5^a-3^a)/2$ pairs therefore needs one product in GF(4), which costs three ANDs and gives two bits. ∎

So the prover sends only $h_1,\ldots,h_d$, and the verifier has nothing to check. It just updates its claim linearly by (b), which is what will let us pad the messages. At $a=4$, part (e) gives 625 bits and 897 ANDs per 81 gates. A linear term is a product with the table $B=1$, whose extension is public: it is $`\prod_{\alpha}(\xi_{\alpha}^2+\xi_{\alpha}+1)`$ over the ternary axes.

**Lemma 3 (halving).** Split vectors $Y,W$ into lower halves $Y_0,W_0$ and upper halves $Y_1,W_1$, filling the upper halves with zeros if needed. Put $Y'=Y_0+\xi Y_1$, $W'=W_1+\xi W_0$, $c_0=\langle Y_0,W_1\rangle$ and $c_1=\langle Y_1,W_0\rangle$. Then

```math
\langle Y',W'\rangle=c_0+\xi\langle Y,W\rangle+\xi^2c_1.
```

If $W\ne 0$, then $W'=0$ for at most one $\xi$. If the entries of $Y$ are themselves vectors and one lies outside a given subspace, then the same holds for $Y'$, except for at most one $\xi$.

*Proof.* Expand the product. For the rest, a nonzero affine function of $\xi$, with values in a quotient space, has at most one zero. ∎

In a halving the prover sends $c_0$ and $c_1$, and again the verifier only updates its claim.

One more lemma serves the prover's speed, and plays no part in security. The protocol weights bit $z$ of a lane by $t^z$, for a challenge $t$. If $K$ is written in the basis of powers of $t$, then $\sum_zt^zS_z$ is just the lane's 64 bits, and multiplying it by a weight $\kappa$ is a carry-less product. The lemma converts $\kappa$ to that basis, up to a fixed factor, without inverting a matrix.

**Lemma 4 (the prover's power basis).** Let $`K=\mathbb{F}_2(t)`$, let $\mathsf{m}$ be the minimal polynomial of $t$, and let $\lambda\ne 0$ be an $`\mathbb{F}_2`$-linear functional on $K$. For each $\kappa\in K$ we have $`\sum_{j\ge 0}\lambda(\kappa t^j)X^{-j-1}=N_{\kappa}/\mathsf{m}`$ for some $`N_{\kappa}\in\mathbb{F}_2[X]_{<128}`$. Moreover $`N_{\kappa}(t)=\kappa N_1(t)`$ and $N_1(t)\ne 0$.

*Proof.* The sequence $\lambda(\kappa t^j)$ obeys the recurrence $\mathsf{m}$, so $\mathsf{m}$ times the series is a polynomial of degree below 128. Replacing $\kappa$ by $t\kappa$ multiplies the series by $X$ and drops a constant, so $`N_{t\kappa}\equiv XN_{\kappa}`$ modulo $\mathsf{m}$. By linearity $`N_{\kappa}(t)=\kappa N_1(t)`$. The powers of $t$ span $K$, so $N_1\ne 0$, and its degree is too small for it to vanish at $t$. ∎

## D. From bits to the commitment

The sumchecks end in a linear claim about the bits of the states $S^0(I)$. The *switch* turns it into a claim about committed symbols, and the gadget checks that claim against the commitment.

### The switch

Pack the 26 lanes of $S^0(I)$ into 104 symbols $`\mathsf{s}_{\varrho}(I)=\sum_{c<16}\beta_cS_{\varrho,c}^0(I)\in F`$, where $\beta$ is a basis of $F$ over $`\mathbb{F}_2`$ and $`S_{\varrho,c}^0`$ is bit $c$ of symbol $\varrho$. Every element of $F$ encodes 16 bits, so nobody has to prove that the committed values are bits.

A single bit is not an $F$-linear function of its symbol $\mathsf{s}$. It is a trace, however, and so a linear combination of the 16 conjugates $\varphi^j(\mathsf{s})$. The claim therefore splits into 16 parts $Q_j$, one per conjugate, and applying $\varphi^{-j}$ to part $j$ makes it linear in the symbols. The prover sends 15 of the parts, the claim determines the other, and the verifier combines them with random coefficients $\lambda_j$. Part (c) of the lemma does this under pads $p_j$. Let $`\beta^{*}`$ be the basis dual to $\beta$ under the trace.

**Lemma 5 (switch).** For weights $`U_{\varrho,c}\in K`$ on the bits and $w(I)\in K$ on the copies, put

```math
\tilde{U}_{\varrho,j}=\sum_cU_{\varrho,c}\varphi^j(\beta_c^{*}),\qquad M_{\varrho,j}=\sum_Iw(I)\varphi^j(\mathsf{s}_{\varrho}(I)),\qquad Q_j=\sum_{\varrho}\tilde{U}_{\varrho,j}M_{\varrho,j}.
```

(a) We have $`\sum_Iw(I)\langle U,S^0(I)\rangle=\sum_{j<16}Q_j`$. Also $`M_{\varrho,j}=\sum_c\varphi^j(\beta_c)\hat{S}_{\varrho,c}^0`$, where $\hat{S}^0=\sum_Iw(I)S^0(I)$.

(b) For $\lambda_0=1$ and any $`\lambda_1,\ldots,\lambda_{15}`$, we have $`\sum_j\varphi^{-j}(\lambda_jQ_j)=\sum_{\varrho}\langle\omega_{\varrho},\mathsf{s}_{\varrho}\rangle`$, where $`\omega_{\varrho}(I)=\sum_j\varphi^{-j}(\lambda_j\tilde{U}_{\varrho,j}w(I))`$.

(c) Fix a claimed value $v$, elements $`p_1,\ldots,p_{15},\delta,\gamma`$ of $K$, and any messages $`m_1,\ldots,m_{15}`$. Define a new claimed value and a new linear form by

```math
v'=v+\sum_{j\ge 1}\big(m_j+\varphi^{-j}(\lambda_jm_j)\big),\qquad T'=\sum_{\varrho}\langle\omega_{\varrho},\mathsf{s}_{\varrho}\rangle+\gamma\delta+\sum_{j\ge 1}\varphi^{-j}(\lambda_j\gamma)p_j.
```

Put $\mathrm{err}=v+\sum_jQ_j$, $d_j=m_j+Q_j+\gamma\varphi^j(p_j)$ and $`\delta^{*}=\delta+\sum_{j\ge 1}\varphi^j(p_j)`$. Then

```math
v'+T'=\mathrm{err}+\gamma\delta^{*}+\sum_{j\ge 1}d_j+\sum_{j\ge 1}\varphi^{-j}(\lambda_jd_j).
```

If $`\mathrm{err}+\gamma\delta^{*}\ne 0`$, this vanishes with probability at most $1/\lvert K\rvert$ over uniform $`\lambda_1,\ldots,\lambda_{15}`$.

*Proof.* (a) Bit $c$ of $\mathsf{s}$ is $`\mathrm{Tr}(\mathsf{s}\beta_c^{*})=\sum_{j<16}\varphi^j(\mathsf{s})\varphi^j(\beta_c^{*})`$, and $\varphi$ fixes bits. Part (b) holds because $\varphi^{-j}$ is a field automorphism. For (c), substitute for $m_j$ and use (b). If some $d_j\ne 0$, the last sum is uniform. Otherwise the value is $`\mathrm{err}+\gamma\delta^{*}`$. ∎

An honest prover has $`\mathrm{err}=d_j=\delta^{*}=0`$. The verifier cannot check that $\delta$ is the right sum of conjugates of the pads, since that condition is not linear over $K$. It draws $\gamma$ after $\delta$ is committed, so that a wrong $\delta$ cancels a given error for at most one $\gamma$.

### The gadget

The final claim is $\langle\omega,y\rangle=v$, where $`y\in K[X]_{<k}`$ is a combination of the rows. The prover could simply send $y$, but its 752 coefficients would take 12 kB. The gadget, shared with [the seeded version of the test](seeded-polynomial-pin.md), takes 3 kB.

It splits $y$ into $\mu$ interleaved pieces and folds them into one short polynomial $h$, on which the claim can be checked directly. To tie $h$ to the commitment, the prover then sends a long polynomial $g'$ whose coefficients lie in the small field. The verifier can compare $g'$ with $h$ at one random point, and with the committed word at every opened point.

**Pieces.** Let $k=\mu H$. Take monic polynomials $X_j\in F[X]$ of degree $j$, such that $`X_{\mu i+j}=X_j\cdot X_i(X_{\mu})`$ for $`j<\mu`$, and treat a polynomial as its vector of coefficients in this basis. The monomials are one example. The prototype takes $\mu$ a power of 2 and $`X_j=\prod_i\mathsf{t}_i^{j_i}`$, where the $j_i$ are the bits of $j$ and $`\mathsf{t}_i`$ is the $i$-fold iterate of $X^2+X$.

Each $p\in K[X]$ is uniquely $`\sum_{j<\mu}X_j\,p_{(j)}(X_{\mu})`$, and we call the $`p_{(j)}`$ its pieces. The degrees of the terms differ modulo $\mu$, so $`\deg p<\mu d`$ exactly when every piece has degree below $d$.

**Folding by multiplying.** For $`i,j<\mu`$, the product $X_iX_j$ has degree below $2\mu-1$, so its top piece $`(X_iX_j)_{(\mu-1)}`$ is a constant. That constant is 0 for $`i+j<\mu-1`$ and 1 for $i+j=\mu-1$, so the matrix of constants is invertible. Hence each $u\in K^{\mu}$ has a polynomial $`\hat{u}\in K[X]_{<\mu}`$ with $`(\hat{u}p)_{(\mu-1)}=\sum_ju_jp_{(j)}`$ for all $p$.

**Moving to the small field.** Let $F(\zeta)=K$. Write each coefficient of $p$ in the basis $1,\zeta,\ldots,\zeta^7$ and replace $\zeta$ by $`X_{\mu}`$. This defines an $F[X]$-linear map $p\mapsto[p]$ from $K[X]$ to $F[X]$, which adds at most $7\mu$ to the degree. For $\eta\in F$, let $`\pi_{\eta}:K\to F`$ be the $F$-linear map with $`\pi_{\eta}(\zeta^e)=X_{\mu}(\eta)^e`$ for $`e<8`$. Put $`\Phi(p)=p_{(\mu-1)}(\zeta)`$. Checking on the generators $\zeta^eX^d$ gives three identities:

```math
[p](\eta)=\pi_{\eta}(p(\eta)),\qquad\Phi(f(X_{\mu})\,p)=f(\zeta)\,\Phi(p),\qquad\Phi([p])=\Phi(p).
```

**The steps.** The gadget takes a word $V$ over $K$ and a claim $\langle\omega,y\rangle=v$. For an honest prover, $V$ lists the values of $y$.

- (i) Run halvings over $j$ on the pieces $`y_{(j)}`$ and $`\omega_{(j)}`$, without pads. They leave coefficients $u_j$, folded weights $\bar{\omega}$ and a claimed value $\bar{v}$.
- (ii) The prover sends $`h=\sum_ju_jy_{(j)}`$, of degree below $H$. The verifier checks that $\langle\bar{\omega},h\rangle=\bar{v}$ and draws $\zeta$, which is rejected unless $F(\zeta)=K$.
- (iii) The prover sends $`g'=[\hat{u}y]\in F[X]_{<k_2}`$, where $k_2=k+8\mu-1$. The verifier checks that $\Phi(g')=h(\zeta)$.
- (iv) A point $\eta$ *passes the gadget* if $`g'(\eta)=\pi_{\eta}(\hat{u}(\eta)V(\eta))`$.

**Lemma 6 (gadget).** The gadget is complete. For soundness, let $DV=P$ on a set $S$, with $`0\ne D\in F[X]_{<\rho}`$ and $`P\in K[X]_{<k+r}`$. Suppose that $P/D$ is not a polynomial of degree below $k$ that meets the claim. Then, outside 2 challenges per halving and $H+r-1$ values of $\zeta$, if both checks hold, fewer than $k_2+r$ points of $S$ pass.

*Proof.* Completeness follows from Lemma 3, the three identities and $\deg[\hat{u}y]\le(\mu-1)+(k-1)+7\mu$.

For soundness we first trade $D$ for a denominator that is a polynomial in $`X_{\mu}`$, and so acts on each piece separately. Let $\bar{D}$ be the characteristic polynomial of multiplication by $`X_{\mu}`$ on $F[X]/(D)$. It is monic of degree $\deg D$, and by Cayley–Hamilton $`\bar{D}(X_{\mu})=DD'`$ for some $D'\in F[X]$. Put $M=D'P$, which has degree below $\mu(H+r)$. Call a piece $`M_{(j)}`$ *legal* if it is $`\bar{D}y_{(j)}`$ with $`\deg y_{(j)}<H`$. Then $P=Dy$ with $`\deg y<k`$ exactly when all pieces are legal.

So either some piece is illegal, or all are legal and the claim is false. By Lemma 3, an illegal piece survives a halving except for one challenge. A false claim survives except at the two roots of $`d_0+\xi\,\mathrm{err}+\xi^2d_1`$, where $\mathrm{err}$ is the error in the claim and $d_0,d_1$ are the errors in the messages. Since $h$ meets the folded claim, the folded piece $`\bar{m}=\sum_ju_jM_{(j)}`$ differs from $\bar{D}h$. The difference has degree below $H+r$, and its roots are the bad $\zeta$.

Now let $\Delta=Dg'-[\hat{u}P]$, which has degree below $k_2+r$. If $\Delta=0$, multiplying by $D'$ and applying $\Phi$ gives $\bar{D}(\zeta)h(\zeta)=\bar{m}(\zeta)$, so $\zeta$ is bad. Otherwise $\Delta$ has fewer than $k_2+r$ roots, and every passing point of $S$ is one of them. ∎

## E. The protocol

**The rows.** A row is a polynomial of degree below $k$, and the verifier will see its values at $n_q$ points. Its lowest $k-k_d\ge n_q+1$ coefficients are a uniformly random *tail*, which hides those values and has weight zero in every claim. The other $k_d$ positions are *columns*. There is one column for each copy, and the rest are *spare*. The prover commits to $120+s$ rows over $F$.

- The 104 data rows $`f_{\varrho}`$ hold the symbols $`\mathsf{s}_{\varrho}(I)`$, with uniform filler in the spare columns.
- The pad row $p$ and the mask row $m$ are uniform in $`K[X]_{<k}`$, except for one entry $\delta$ of $p$, which step 4 specifies. Each is stored as 8 rows, its coordinates in the basis $\theta$.
- The $s$ masks $f_a^0$ for Lemma 1 are a little longer, and uniform in $`F[X]_{<k+r}`$.

Every pad is its own column of $p$. Two columns will matter for hiding. One copy column, $c^{\circ}$, holds no pad. One spare column, $`c^{*}`$, holds the pad for the message $c_0$ of the last halving in step 4.

**The running claim.** The verifier keeps a value $v$, which is claimed to equal an expression $T$ in the committed data. The expression has three parts:

- an *active form*, which the current rounds are shrinking;
- *deferred terms* $\sum_IA(I)\langle U',S^0(I)\rangle$ with public $A$ and $U'$, which are already linear in the committed bits and wait for the last sumcheck;
- $\langle\ell,p\rangle$, where the public vector $\ell$ records the weight of each pad used so far.

To send $c$ *padded* is to send $\tilde{c}=c+p_j$, for a new pad $p_j$. When the verifier uses that message with weight $\kappa$, it adds $\kappa\tilde{c}$ to $v$ and $\kappa$ to $\ell_j$. Whenever it multiplies $v$ by a scalar, as in a halving, every term of $T$ that is not being halved is multiplied too. Both parties stop if a challenge in $K$ is 0 or 1.

**Step 1: commit.** The oracle holds the values of all rows at $n$ points of $F$. The verifier draws the multipliers $`z_{a,i}`$, and the prover sends the $s$ *responses* $`g_a=f_a^0+\sum_{i\le 120}z_{a,i}f_i`$. Their job is to *pin* the rows, that is, to single out by Lemma 1 one fraction for each of the 120 rows $f_i$, before any other challenge is drawn.

**Step 2: turn the relation into one claim.** The verifier draws $\tau$ on all axes but $\sigma$, and weights $u^1\in K^2$, $u^0\in K^{13}$, $u^f\in K^3$ and $`\vartheta_{ss'}\in K`$ for $`1\le s<s'\le 4`$. The claim is $`\sum_cw_{\tau}(c)E(c)=0`$, where

```math
\begin{aligned}E(c)={}&\langle u^1,\mathrm{out}(c)+\mathrm{pub}(c)+\mathrm{slot}_0\rangle+\sum_{s=1}^4e_sB_s\\&+\langle u^0,S^J(c,0)+S^0(c,1)\rangle+\langle u^f,(\text{cells 10 to 12 of }S^0(c,0))+\mathrm{fix}\rangle,\\B_s={}&\langle u^1,\mathrm{slot}_0+\mathrm{slot}_s\rangle+\sum_{s'>s}\vartheta_{ss'}e_{s'}.\end{aligned}
```

Here states are read as vectors of cells, $\mathrm{out}(c)$ is cells 0 and 1 of $S^J(c,1)$, and the slots are those of $S^0(\mathrm{par}(c),0)$. Items that a call lacks are zero. Thus $u^1$ checks the digest, $\vartheta$ checks that at most one selector is set, $u^0$ checks the checkpoint and $u^f$ checks the sponge's padding.

Constants go into $v$, terms linear in $S^0$ are deferred, and the products $e_sB_s$ stay in $T$ until the first sumcheck takes them up. What remains is $\langle Y_0,W_0\rangle+\langle Y_1,W_1\rangle$, where $`Y_{\sigma}=\sum_cw_{\tau}(c)S^J(c,\sigma)`$, $W_0=u^0$, and $W_1$ is $u^1$ followed by zeros. Run one padded halving on it, with challenge $\xi$, and set $`\tau_{\sigma}=\xi/(1+\xi)`$. Since $`Y_0+\xi Y_1=(1+\xi)(L_0(\tau_{\sigma})Y_0+L_1(\tau_{\sigma})Y_1)`$, the active form is now

```math
\sum_Iw_{\tau}(I)\sum_{l,z}u_l\,t^z\,S_{l,z}^J(I),
```

with $t=x$ and public lane weights $u_l$.

**Step 3: walk back through the rounds.** For each *layer* $d=J-1,\ldots,0$, the following three parts turn a form of this shape in $S^{d+1}$ into a form in $S^d$. Write $\mathsf{b}=LS^d$, so that the active form is quadratic in $\mathsf{b}$.

*(a) The sumcheck.* Move the round constants into $v$. With $`\tau'_i=t^{2^i}/(1+t^{2^i})`$ we have $`t^z=w_{\tau'}(z)\prod_{i<6}(1+t^{2^i})`$, so the bit position $z$ becomes six more binary axes, and the scalar is absorbed into $u$. By Lemma 2(d), add in the products $e_sB_s$, placed at $\sigma=0$, if $d=J-1$, and all the deferred terms if $d=0$. These are taken as constant in $z$, which changes nothing because binary weights sum to 1. Run $a+b+6$ padded grid rounds, ending at a point $\xi$.

*(b) The last products.* The sumcheck leaves products of the secret values $`\hat{\mathsf{b}}_l(\xi)`$. In each plane, the five products regroup as three:

```math
\sum_iu_i\hat{\mathsf{b}}_{i+1}\hat{\mathsf{b}}_{i+2}=\hat{\mathsf{b}}_1(u_0\hat{\mathsf{b}}_2+u_4\hat{\mathsf{b}}_0)+\hat{\mathsf{b}}_3(u_1\hat{\mathsf{b}}_2+u_2\hat{\mathsf{b}}_4)+\hat{\mathsf{b}}_0(u_3\hat{\mathsf{b}}_4).
```

So the quadratic part is an inner product $\langle Y,W\rangle$ with 15 entries, or 19 in the top layer $d=J-1$. It would become linear if the prover revealed $Y$, so we shorten $Y$ and hide it first. Let $m'=5$, or 7 in the top layer. Put $m'$ new entries in front, with $Y_i$ a new pad and $W_i=0$, and fill with zeros to length $4m'$. Two padded halvings give $Y''$ and $W''$ of length $m'$, and each entry of $Y''$ now contains its own pad.

The prover sends $\tilde{y}=Y''$. The verifier draws $\varsigma$, adds $`\sum_{i=1}^{m'}\varsigma^i\tilde{y}_i`$ to $v$, and replaces $\langle Y'',W''\rangle$ by $`\sum_i(\tilde{y}_iW''_i+\varsigma^iY''_i)`$. The first summand uses $\tilde{y}$ and the second checks it. Everything is now linear. The pads go to $\ell$, the terms that came from $e_sB_s$ are deferred, and the rest pulls back through $L$ to a form $\langle U,\hat{S}^d\rangle$, which in layer 0 also absorbs the deferred terms. Here $`\hat{S}^d=\sum_Iw_{\tau}(I)S^d(I)`$, with $\tau$ reset to the coordinates of $\xi$ on the axes of the copies.

*(c) Restoring the shape, if $d>0$.* The 1,600 weights $`U_{l,z}`$ no longer have the shape $u_lt^z$. Five padded halvings over the lanes leave $`\sum_z\bar{U}_z\bar{M}_z`$, where $`\bar{M}_z=\sum_lu_l\hat{S}_{l,z}^d`$ for new lane weights $u_l$. The prover sends the 64 values $`\bar{M}_z`$ padded. The verifier draws a new $t$, multiplies $v$ by $t^{64}$, and uses entry $z$ with weight $`t^z+t^{64}\bar{U}_z`$. This cancels the old active form and leaves $`\sum_zt^z\bar{M}_z`$.

**Step 4: switch to symbols.** The verifier draws $\gamma$ together with the last $\varsigma$. Apply Lemma 5 to $\langle U,\hat{S}^0\rangle$. The prover sends $m_j=Q_j+\gamma\varphi^j(p_j)$ with 15 new pads $p_j$, having committed to $\delta=\sum_j\varphi^j(p_j)$. The verifier draws the $\lambda_j$ and updates the claim as in Lemma 5(c). Seven padded halvings over $\varrho$ then fold the data rows into one row $`G=\sum_{\varrho}o_{\varrho}f_{\varrho}`$, with column weights $\alpha$ that are zero on the spare columns. Now

```math
T=\langle\alpha,G\rangle+\langle\ell,p\rangle,\qquad\ell(c^{*})=1,\qquad\ell(c^{\circ})=0.
```

**Step 5: merge and mask.** Both parties stop unless $\alpha(c^{\circ})\ne 0$ and the $`o_{\varrho}`$ span $K$ over $F$, two conditions that hiding needs. The prover sends $`\mathsf{e}_0=\langle\ell,G\rangle`$, $`\mathsf{e}_2=\langle\alpha,p\rangle+\langle\ell,m\rangle`$ and $`\mathsf{e}_3=\langle\alpha,m\rangle`$, and the verifier draws $\psi$. With $y=G+\psi p+\psi^2m$, expanding gives

```math
\langle\ell+\psi\alpha,y\rangle=\mathsf{e}_0+\psi T+\psi^2\mathsf{e}_2+\psi^3\mathsf{e}_3.
```

Run the gadget on this claim, with $v$ in place of $T$. The word $V$ is the same combination of the committed words as $y$ is of the rows.

**Step 6: open.** The verifier draws a uniform set of $n_q$ points and reads the oracle there. It accepts if each point agrees with all the responses $g_a$ and passes the gadget.

## F. Knowledge soundness

**Theorem 1 (the interactive protocol).** The protocol meets Definition 1 with the following errors, where $`\Theta=\max(A^{*},k_2+r)-1`$.

| Challenge | Error |
| --- | --- |
| The multipliers | $\varepsilon_1$ of Lemma 1 |
| The weights of step 2 | $(2a+b)/2^{128}$ |
| A halving or a binary grid round | $2/2^{128}$ |
| A ternary grid round | $4/2^{128}$ |
| $\varsigma$, with $\gamma$ in layer 0 | $7/2^{128}$ |
| $t$ | $64/2^{128}$ |
| The $\lambda_j$ | $1/2^{128}$ |
| $\psi$ | $3/2^{128}$ |
| $\zeta$ | $(H+r-1)/2^{128}$ |
| The opened points | $\binom{\Theta}{n_q}/\binom{n}{n_q}$ |

An honest prover is accepted unless it stops or $\zeta$ is rejected. With the parameters of Section H it stops with probability below $2^{-118}$.

*Proof.* The first bad set is the failure event of Lemma 1. Let $S$ be the set of points that agree with all the responses, and let $\mathrm{Pass}\subseteq S$ be those that also pass the gadget. The last bad set consists of the $n_q$-subsets of $\mathrm{Pass}$ if $\lvert\mathrm{Pass}\rvert\le\Theta$, and is otherwise empty. An accepted transcript that avoids both therefore has $`\lvert S\rvert\ge A^{*}`$ and $\lvert\mathrm{Pass}\rvert\ge k_2+r$, and Lemma 1 gives fractions $P_i/D$ that are fixed before the second challenge. Call one of the 120 rows $f_i$, or a combination of them, *legal* if its fraction is a polynomial of degree below $k$.

*Suppose that one of these rows is illegal.* Division by $D\in F[X]$ acts on each coordinate over $\theta$ separately, so a data row, $p$ or $m$ is illegal. By Lemma 3, an illegal data row makes $G$ illegal, except for one challenge per halving of step 4. Then $G+\psi p+\psi^2m$ is legal for at most two values of $\psi$. Lemma 6 gives the remaining bad sets, outside which $`\lvert\mathrm{Pass}\rvert<k_2+r`$. This is a contradiction.

*Suppose that all 120 are legal.* The polynomial $f_i=P_i/D$ differs from the committed word on $S$ only at roots of $D$, of which there are at most $r$. So Berlekamp–Welch decoding on $k+2r$ points of $S$ returns it, and this is the extractor. The rows define $S^0(I)$, $p$ and $m$, and running Keccak defines the other $S^d(I)$. If the inputs are a witness, we take the remaining bad sets to be empty.

Otherwise some $E(c)$ is nonzero as a linear form in $u^0,u^1,u^f,\vartheta$. For if all their coefficients vanished, every checkpoint and all the padding would be right, at most one selector per call would be set, and each digest would equal its public value or the selected slot. The $`w_{\tau}(c)`$ are linearly independent polynomials in $\tau$, of degree at most $2a+b-1$. By the Schwartz–Zippel lemma, the error $\mathrm{err}=v+T$ is nonzero outside a fraction $(2a+b)/\lvert K\rvert$ of the weights of step 2.

We now follow this error through the rounds. Let $d_i$ be the difference between entry $i$ of a message and its honest value for the committed rows. The error after the round is as follows.

| Round | New error |
| --- | --- |
| Grid round | $\mathrm{err}+\sum_i\kappa_i(\xi)d_i$, as in Lemma 2(c) |
| Halving | $`d_0+\xi\,\mathrm{err}+\xi^2d_1`$ |
| Step 3(b) | $`\mathrm{err}+\sum_id_i(W''_i+\varsigma^i)`$, of degree at most $m'$ |
| Step 3(c) | $\sum_zt^zd_z+t^{64}(\mathrm{err}+\langle\bar{U},d\rangle)$ |
| Switch | The expression of Lemma 5(c) |
| Step 5 | $`d_0+\psi\,\mathrm{err}+\psi^2d_2+\psi^3d_3`$ |

The bad set consists of the challenges that make the new error vanish. Lemma 5(c) bounds it for the switch. In layer 0, where $m'=5$, we also call $\gamma$ bad if $`\gamma\delta^{*}`$ cancels the new error, which adds $1/\lvert K\rvert$. Every other entry is a nonzero polynomial in its challenge, and all remaining steps are identities. So the claim on $y$ is false, and Lemma 6 again gives a contradiction.

*Completeness.* An honest prover has $`\mathrm{err}=d_i=\delta^{*}=0`$ throughout, so it remains to bound the stops. There are fewer than 200 challenges in $K$, and one of them is 0 or 1 with probability at most $400/\lvert K\rvert$. Lemma 7 below bounds the failure to span.

For $\alpha(c^{\circ})$, start in layer 0. The coefficient of $\varsigma$ in $U$ is a nonzero form on three distinct lanes, pulled back through the invertible $L$, so $U=0$ for at most 5 values of $\varsigma$. The matrix $`\varphi^j(\beta_c^{*})`$ is invertible, so otherwise some $`\tilde{U}_{\varrho,j}\ne 0`$. Then $`\omega_{\varrho}(c^{\circ})`$ is either uniform over the choice of the $\lambda_j$ or a nonzero constant. By Lemma 3 the seven halvings add one bad value each. ∎

### Making it non-interactive

We use a Merkle tree and the Fiat–Shamir transform, with a random oracle $\mathsf{H}$ whose uses have separate domains. The leaf for a point is $\mathsf{H}$ of its position and the values of all rows there. The tree is binary, with 256-bit nodes.

**The transcript.** The *circuit digest* $\mathrm{cid}$ is a constant of the protocol, the digest of all the fixed data that the verifier reads: constants, layout, parent map and parameters, but no prover code. The first state is $`\mathrm{st}_0=\mathsf{H}(\mathrm{cid},\mathsf{x})`$. In round $i$, the query $`\mathsf{H}(\mathrm{st}_{i-1},m_i,\text{nonce})`$ returns the next 256-bit state $`\mathrm{st}_i`$, the challenge, and $\Gamma_i$ *grinding bits* that must be zero. The root stands in for $m_1$. A long answer, such as the 37,920 bytes of the multipliers, is read block by block from the same input and a counter, and counts as one value of $\mathsf{H}$.

The opened points are read from 512 draws of 12 bits, skipping repeats and values of $n$ or more. An answer that yields too few points is rejected. Every set of $n_q$ points is equally likely, so a bad set is hit with at most its density.

**Grinding nonces.** These have 16 bits, start at 0, and occur only in rounds with $\Gamma_i>0$. The prover moves to the next nonce if the grinding bits are not zero, if $`\mathbb{F}_2(t)\ne K`$, if $F(\zeta)\ne K$, if there are too few points, or if the Merkle paths would need more than a fixed number of nodes. So it sends the least valid nonce. The verifier does not check that the nonce is the least, which would cost it about 1,300 hashes. A wallet that breaks this rule makes proofs that are valid but recognizable.

With the parameters of Section H, a fraction 0.64 of the sets of points have paths that fit, and the draws fall short with probability below $2^{-340}$. Any fraction of at least 0.4 makes the nonces of the last round run out with probability below $2^{-140}$. The other rounds grind at most 8 bits and reject far fewer challenges, so the completeness error stays below $2^{-118}$.

**The format.** A proof has a fixed length, which the verifier checks. Path nodes come in a fixed order, and unused places must be zero.

The opened leaves already determine $n_q$ values of each $g_a$ and of $g'$, so those values need not be sent. Each of these polynomials is written as its values at as many fixed points as it has coefficients. The proof omits $n_q$ of them: every opened one, and then the lowest others.

The verifier needs the later challenges before it can fill these in. So the message $`(g_a)_a`$ and the message $g'$ are each absorbed by a query of their own, which counts as a round with an empty bad set. The next challenge comes from a query on the resulting state, with an empty message, and the proof includes those two states. The verifier draws its challenges from the states sent, interpolates through the values sent and the opened ones, and checks that it recomputes the same states. A state that is sent must be an output of the oracle, never the inner state of an invertible duplex.

In the end the verifier has rebuilt and accepted a full transcript. The format only drops data that can be recomputed and adds rejections, so Theorems 2 and 3 hold for it.

**Theorem 2 (knowledge).** With $Q$ oracle queries in all, the verifier's included, the knowledge error is at most $Q\max_i2^{-\Gamma_i}\varepsilon_i+2Q^2/2^{256}$.

*Proof.* The input to a query holds at most two *pointers*, values that should be oracle outputs: two children, or a state and a root. Let Coll be the event that a fresh output equals an earlier output, or a pointer in this or an earlier input. Query $j$ causes it with probability at most $(3j-1)/2^{256}$, and these sum to at most $2Q^2/2^{256}$.

Without Coll, each pointer has at most one preimage, which was asked before the pointer was first used or is never asked. So at each fresh transcript query, the list of queries determines at most one chain back to $(\mathrm{cid},\mathsf{x})$. It also determines the oracle $m_1$, which we read under the root when the chain's query of round 1 is made. A leaf that is missing, or whose input names another position, is set to zero. Neither the chain nor $m_1$ changes later. The fresh answer has zero grinding bits and a challenge in $`\mathcal{B}_i`$ with probability at most $2^{-\Gamma_i}\varepsilon_i$.

An accepted proof has its chain and its paths in the list, so its opened leaves are those of $m_1$, and Definition 1 applies. The extra rejections only remove proofs. ∎

**Quantum queries.** Suppose that every hash input also names its position in the tree or the transcript. Then the round errors of Theorem 1, with grinding counted, meet the conditions of [our quantum bound](../quantum-proofs/depth-bounded-quantum-soundness.md). At the parameters of Section H, its Theorem 1(b) says that with $T$ queries in all, an accepted proof yields no witness with probability at most $6T^2/2^{128}+6.02T^3/2^{256}+2T/2^{256}$. This reaches 1/2 at $T=2^{62.2}$.

## G. Zero knowledge

The message $`\mathsf{e}_0`$ has no pad. It is hidden by the filler in column $`c^{*}`$, provided that the 104 filler symbols, which lie in $F$, fold to a uniform element of $K$. That is why step 5 checks the span.

**Lemma 7 (span).** The $`o_{\varrho}`$ fail to span $K$ over $F$ with probability below $2^{-190}$.

*Proof.* The seven halvings act on 104, 52, 26, 13, 7, 4 and 2 rows, with challenges $\xi_1,\ldots,\xi_7$. The coefficient $`o_{\varrho}`$ is the product of the challenges at which row $\varrho$ was in the upper half. The first two splits are even. At each later split, the first upper entry was in the lower half before and is entry 0 afterward. So the span contains $V_0=\mathrm{span}(1,\xi_1,\xi_2,\xi_1\xi_2)$, and $\xi_iV_0$ for $i=3,\ldots,7$.

If $\dim V_0=d$, fewer than $1.01q^{7-d}$ hyperplanes contain $V_0$. Each is the kernel of a map $`\mathrm{Tr}_{K/F}(\kappa\,\cdot)`$, and so contains $\xi_iV_0$ with probability $q^{-d}$. Given $d$, the span therefore fails with probability below $1.01q^{7-6d}$.

It remains to bound the probability of a small $d$. Let $W_0=\mathrm{span}(1,\xi_1)$. For $d\le 3$ we need $\xi_1\in F$, or $\xi_2$ to be one of at most $q^2(q+1)$ ratios of elements of $W_0$, which has probability at most $1.01q^{-5}$ in all. For $d\le 2$ we need $\xi_1\in F$, or $\xi_2\in F$, or $W_0$ to be closed under multiplication by $\xi_2$, which puts both challenges in $\mathrm{GF}(q^2)$. This has probability at most $3q^{-7}$. The case $d=1$ has probability $q^{-14}$. The total is below $1.03(q^{-17}+q^{-16}+3q^{-12}+q^{-14})$. ∎

**Theorem 3 (zero knowledge).** Fix all the verifier's challenges. For every witness, the messages of steps 2 to 4 are uniform. If step 5 does not stop, the following are jointly uniform with them: $`\mathsf{e}_0`$, $`\mathsf{e}_3`$, $y$, the responses $g_a$, and the values of the 112 data and pad rows at the $n_q$ opened points and at any one further point. The rest of the verifier's view is a function of these.

For the non-interactive proof, made with true randomness and the parameters of Section H, the advantage in Definition 3 is at most $Qn/2^{256}$. Here $Q$ counts the prover's queries too.

*Proof.* We order the items so that each is a surjective additive function of fresh randomness of the prover, given the earlier items and the randomness that they used. Take them in the order sent, but put each $\tilde{y}$ before the two halvings of its step. Then $`\tilde{y}_i`$ is its pad plus a function of the witness, the challenges and earlier messages. Every padded message is a new pad plus a function of these and of the pads under $\tilde{y}$. Since $\gamma\ne 0$, the message $m_j$ is a bijective function of $p_j$, and $\delta$ is then determined.

No message so far depends on the filler, the tails, the row $m$ or the entry $p(c^{\circ})$, and the stopping rule reads only the view. Next, $`\mathsf{e}_0`$ is uniform through $`G(c^{*})=\sum_{\varrho}o_{\varrho}\mathsf{s}_{\varrho}(c^{*})`$. On the columns, the map $`(m,p(c^{\circ}))\mapsto(y,\mathsf{e}_3)`$ is a bijection: substitute $m=(y+G+\psi p)/\psi^2$, and $`\mathsf{e}_3`$ has the nonzero coefficient $\alpha(c^{\circ})/\psi$ on $p(c^{\circ})$.

The values of the data and pad rows at $n_q+1$ points are uniform through their tails, which span all degrees up to $n_q$. The tail of $y$ is a bijective function of the tail of $m$. We take the responses last, and each $g_a$ is a bijective function of $f_a^0$. For the rest of the view, completeness fixes $`\mathsf{e}_2`$, the polynomial $y$ fixes the gadget's messages and the opened values of $m$, and the responses fix the opened values of the $f_a^0$.

*The simulator* samples all the oracle's transcript answers, those for failed nonces included. It then samples the view above, takes uniform digests for the unopened leaves, and programs the transcript queries. It stops with no output when the prover would.

Compare it with a prover that has the witness, but samples those answers and digests first and programs them. That prover equals the real one unless a programmed input was asked before, and it equals the simulator unless an unopened leaf is ever asked. A leaf query names one position, where 112 symbols are uniform given the view, so leaf queries succeed with probability at most $Qq^{-112}$. Now follow one unopened leaf up to the root, and then along the transcript. Each input contains a fresh uniform 256-bit value if the previous input was new. This gives at most $12+145$ terms $Q/2^{256}$, one for each level of the tree and each step of the transcript. The sum is below $Qn/2^{256}$. ∎

The leaves need no salt, since the tails supply their randomness. But the hiding of the non-interactive proof is only computational: it needs the bound on the attacker's queries.

### Seeded randomness

A wallet would rather expand its randomness from a key than trust a random generator. This brings the familiar hazard of reused randomness in Fiat–Shamir proofs. If two runs of our prover use the same rows but reach different challenges, they share a root and pads, and between them they can open more points than the tails can hide. That can happen with a single request, if the two runs use different builds of the prover, or if the grinding nonce depends on timing. The following rules prevent both.

- The key $\mathrm{ck}$ is derived from the spending key under its own domain, and is in no viewing key.
- A build $\mathsf{B}$ must *conform*. That is, it is a deterministic function of the request, its randomness and the oracle, and with true randomness it is distributed as the prover above, least nonces included.
- Its *build digest* $\mathrm{bid}$ is the digest under $\mathsf{H}$ of its code, its tables and the layout of its randomness. The tables that it reads must be those under $\mathrm{bid}$, so they are shipped as code, rebuilt, or hashed as they are read. The build digest enters only the PRF, so a proof does not show it.
- All the prover's randomness is $`\mathrm{PRF}(\mathrm{ck};\mathrm{bid},\mathrm{st}_0,\nu,\mathsf{H}(\mathrm{enc}(\mathsf{w})))`$, where $\nu$ is the request nonce. The encoding $\mathrm{enc}$ is injective on all the free inputs, which are 160 bytes and a slot number per call. Padding, checkpoints and lane 25 are computed from those bytes.
- The prover evaluates the relation, in time independent of the witness, and refuses if it fails.

**Theorem 4 (replay).** Take the parameters of Section H, and consider the replay game with $N_P$ requests and no faults, where $\mathrm{ck}$ is uniform and independent of the attacker. With $Q$ counting the queries of all parties, the advantage is at most

```math
\mathrm{Adv}_{\mathrm{PRF}}+Q^2/2^{257}+N_PQn/2^{256}.
```

Here $`\mathrm{Adv}_{\mathrm{PRF}}`$ is taken at $N_P$ outputs of about 49 kB each, and at the attacker's time plus $N_P$ runs of the prover. If the PRF is $\mathsf{H}$ under its own domain with a 256-bit key, it is at most $Q/2^{256}$. With several wallets it is paid once per key.

If witnesses hold values derived from the same seed as $\mathrm{ck}$ under other domains, add the advantage against the key derivation, with those values given to the attacker. The theorem does not cover a witness from which $\mathrm{ck}$ can be computed, such as one that holds the spending key: the attacker knows the witness, so it could run the prover itself and compare.

*Proof.* Replace the PRF by a random function. Unless $\mathsf{H}$ has a collision, equal inputs to the random function mean equal requests $(\mathsf{B},\mathsf{x},\mathsf{w},\nu)$. Those run one deterministic program on one input and give the same bytes, which the simulator repeats. Unequal inputs give independent randomness. Apply Theorem 3, whose simulator does not read $\mathsf{B}$, once for each distinct request. ∎

The wallet stores nothing between runs. The game does not show the prover's running time, and it excludes faults: a fault that alters a message in a repeated request would again lead the same rows to different challenges.

## H. Parameters and the prototype

| Parameter | Value |
| --- | --- |
| Ternary and binary axes; rounds per copy | $a=4$, $b=3$; $J=6$ |
| Points; coefficients per row; columns | $n=2560$; $k=752$; $k_d=668$ |
| Responses; coefficients per multiplier; threshold | $s=2$; $\rho=79$; $`A^{*}=A=909`$ |
| Pieces in the gadget | $\mu=8$ |
| Opened points; path nodes | $n_q=79$; 337 |
| Grinding bits | 4 at step 2; 1 at each halving or binary round; 2 at each ternary round and at $\psi$; 3 at $\varsigma$; 6 at $t$; 8 at $\zeta$ and at the opened points |

**Soundness.** Lemma 1 compares $\binom{n}{A}\approx 2^{2397}$ sets of points with $q^{s\rho}=2^{2528}$. [By our computation](../../code/short-proofs/hidden-hash-call-proof/bits.py), the error is $2^{-131.3}$ at the multipliers and, with grinding counted, $2^{-129.4}$ at the opened points. For every round whose challenge lies in $K$, the grinding bits cover Theorem 1's count of bad challenges, which is 11 at step 2, say, and 171 at $\zeta$. Hence the largest error among the 143 rounds is $2^{-128}$. In expectation, the prover tries some 1,300 nonces.

**Size.** Steps 2 to 5 send $2+6\cdot 43+2+5\cdot 74+29+3=664$ elements of $K$. Parts (a) and (b) of step 3 send 43 in each layer, with 2 more at the top, and part (c) sends 74. All but the last three elements have a pad, so the 661 pads and $\delta$ fit in one row beside $c^{\circ}$.

| Part of the proof | Bytes |
| --- | --- |
| Messages of steps 2 to 5, before the gadget | 10,624 |
| Responses $g_a$ | 3,004 |
| Gadget | 3,072 |
| Opened leaves | 19,276 |
| Merkle paths | 10,784 |
| Root and two states | 96 |
| Nonces, as the prototype writes them | 286 |
| Total | 47,142 |

The statement's 18 digests add 576 bytes. [A script](../../code/short-proofs/hidden-hash-call-proof/counts.py) computes the table, the cost of grinding, and how often the paths fit, for a tree that joins perfect subtrees of 2,048 and 512 leaves.

**The prototype** implements Section E, using the parameters above. Its hashing differs from that of Sections F and G, and therefore Theorems 2 to 4 do not apply to it. Its oracle chains raw SHA-256 and BLAKE3 compressions, with their states also used as challenges and keys, and after each message it grinds with a dedicated query. Its Merkle tree has a flat top, and the first state hashes the parameters instead of a circuit digest. Its randomness depends on the statement, the entire witness and a seed; the seed is taken from a test generator rather than from a key, a build digest and a request nonce. Because the prover divides by the lane weights, a zero weight makes it fail; at step 2 this happens with probability $13/2^{128}$. The code does not run in constant time.

[Its tests](../../code/short-proofs/hidden-hash-call-proof/tests.out) use a verifier that shares the prover's code. Besides honest and altered proofs, they run cheating provers against single sumcheck rounds and against the opened points, with challenges cut short or few points opened. The cheats succeed at about the predicted rates. A [separate test](../../code/short-proofs/hidden-hash-call-proof/test-keccak.py) checks the Keccak code that generates the test statements against reference outputs of TurboSHAKE128 and SHAKE128.

## What Lean proves

The [Lean file](../../lean/short-proofs/hidden-hash-call-proof/PinGadget.lean) proves Lemma 1 in full (`rigid_line_bound`, `rigid_line_unique`). It evaluates the bound at the parameters of Section H, where it is at most $2^{-131}$ (`pin_hidden_calls`), and exhibits a word that meets it with equality at the smallest size (`pin_tight`). It also proves Lemma 7 (`span_rows`), the identities of Lemma 4 (`dual_poly_identity`), and those of Lemma 5 with the bound in part (c) (`twist_identity`, `twist_err`, `twist_switch`).

For the sumcheck rounds, Lean has Lemma 2(a) to (d) on a single axis (`grid_complete`, `tail_roots_one`, `glue_sum`), part (e) on any number of axes, the last claim of Lemma 3, and the counts of bad challenges in the proof of Theorem 1. Lemma 6 is there one step at a time (`gadget_start`, `gadget_round`, `gadget_link`, `gadget_sound`, `gadget_complete`), without the induction over the halvings. The protocol, Keccak and the oracle are not modeled, so Theorems 1 to 4, which put the lemmas together, rest on the paper proofs above.
