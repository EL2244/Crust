# A Keccak payment proof with sixteen challenges

With hashes in place of curves, a shielded payment is mostly a list of hash calls on hidden inputs: derive a key, open a commitment, climb a Merkle tree. How quickly can a wallet prove such a list, and with how few challenges from the verifier?

Challenges matter because of what happens to the proof afterward. [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, merges wallets' proofs so that they need not stay on chain. In [one way of doing that with hashes](../recursion/light-wallet-batch-absorber.md), a *block prover* proves that it checked hundreds of wallet proofs, while validators recompute their Fiat–Shamir challenges outside the circuit. Each payment then leaves a *stub* on chain, with about one digest for every challenge.

Here we build a zero-knowledge argument with 16 challenges, a 500-byte stub and no setup. It covers 640 product constraints and 27 calls of TurboSHAKE128, whose permutation is twelve rounds of Keccak ([Bertoni et al.](https://eprint.iacr.org/2023/342)). That is room for a payment with two inputs and two outputs, without its spend authorization. The proof takes 50 kB, and our prototype makes it in about 0.34 ms with warm caches, or in about 7 ms from a new process. A short stub is not enough to save space on chain, however. Our verifier hashes more than that of [the light proof](../recursion/light-wallet-batch-absorber.md), whose stub has 1.4 kB, so fewer payments fit in a batch, and by our estimate this takes back the whole saving.

## The idea

A Keccak round is a linear map on a 1,600-bit state, followed by a quadratic map $\chi$ that acts separately on 320 *rows* of five bits, and by the addition of a constant. A layered proof, such as [ours for hundreds of hash calls](hidden-hash-call-proof.md), commits to very few states and walks backward through the rounds, spending new challenges on each one. At the other extreme, the prover can commit to the state after every round. The whole computation is then one system of quadratic equations, and all the rounds can be tested at once. But the commitment grows by 200 bytes per round.

So skip every second state. A skipped state can be reached forward from the state before it and backward from the state after it, and the two results must agree. [Baum et al.](https://eprint.iacr.org/2026/109) meet in the middle in this way, keeping only every sixth state, and make their proofs almost four times smaller at the price of equations of degree 16. We want to stay at degree 2, and the obstacle is that $\chi^{-1}$ is cubic.

It is only just cubic. If a row $b$ is $\chi(a)$, then each bit of $a$ is a quadratic in $b$ plus a single cubic term. For $a_0$ that term is $b_1b_3b_4$, and for $a_3$ it is $b_1b_2b_4$. Let the prover commit to one more bit, the *hint* $g=b_1b_3+b_2b_4$. A bit is its own square, so

```math
b_4\,g=b_1b_3b_4+b_2b_4,\qquad b_1\,g=b_1b_2b_4+b_1b_3.
```

One hint has made both terms quadratic, and the equation that checks the hint is quadratic too. With a second hint we reach all five terms. Two rounds then cost seven committed bits per row instead of ten, still at degree 2. [Baum et al.](https://eprint.iacr.org/2026/164) make a similar trade for AES in version 2 of FAEST, where half-size values in every second round keep the degree at 3.

What remains is to test 162 copies of one quadratic system, six for each call. A sumcheck would halve the claim with every challenge, and we fold much harder. A single challenge shrinks an inner product by a factor of $N$ if the prover sends $2N-2$ field elements. So 3,072 products go in three steps, with $N=8$, 16 and 24, where halving would take twelve. At the end there is one linear claim about the committed data. We check it against random columns of a Reed–Solomon-encoded matrix, as in [Ligero](https://eprint.iacr.org/2022/1608), by Ames, Hazay, Ishai and Venkitasubramaniam.

## What we prove, and what it costs

The protocol works over $K=\mathrm{GF}(2^{128})$. It commits with a hash $h$ and draws its challenges from a different hash $G$. Our proofs cover classical attackers, and hold for any constraints that are *correct*, meaning that they express the intended relation in the form that Section A requires. Section H shows that the prototype's payment constraints are correct.

**Soundness.** No challenge gives a prover without a witness a probability above $\varepsilon=46/|K|=2^{-122.5}$ of escaping detection, once a small proof of work on the last challenge is counted (Theorem 4). If $h$ and $G$ are random oracles that the relation does not call, and their inputs are unambiguously encoded, a witness can be extracted except with probability $Q\varepsilon+3(Q+1)^2/2^{256}$, where $Q$ counts hashed blocks (Theorem 5). For the prototype this bound is a heuristic, because its $h$ is TurboSHAKE128, which the relation does call.

**Zero knowledge.** With true randomness, the interactive proof is honest-verifier zero-knowledge within $42/|K|$, without restarts (Theorem 7). The non-interactive proof expands its randomness from a seed, and hides computationally (Lemma 8). If the primitives have their generic strength, the bound is about $`2^{-106}+Q\,2^{-117.8}`$ per proof, against $Q$ queries and hash calls.

These parameters fall short of our [profile P1](../../conventions.md#security-bounds), which asks for an error of $2^{-128}$ per challenge, by 5.5 bits. The 16-byte salts would also give only 64 bits against Grover's algorithm; doubling them adds 0.7 kB. Non-malleability is not covered, and faults and timing are outside the model.

We give two parameter sets. Here they are beside three other wallet proofs in these notes.

| Proof | Statement | Proving, warm | Size | Verifier's hash calls |
| --- | --- | --- | --- | --- |
| **Main set** | a payment, 27 calls of 12 rounds | 0.34 ms | 49.8 kB | about 585 |
| **Faster set** | the same | 0.31 ms | 54.7 kB | about 503 |
| [Light proof](../recursion/light-wallet-batch-absorber.md) | a benchmark, on a non-standard hash | 0.19 ms, or 0.27 ms with the check of its table | 40.5 kB | 325 |
| [Layered proof](hidden-hash-call-proof.md) | 324 calls of 12 rounds, no payment logic | 1.07 ms | 47.1 kB | about 1,800 |
| [Standalone proof](standalone-leaf-proof.md) | a payment, 55 calls of 24 rounds | 13 ms, or 17 ms with its safety checks | 15.3 kB | about 800, beside some 900,000 products in $K$ |

Part of the speed is owed to how small the statement is. Each call accounts for 12.5 µs here, compared with 3.3 µs in the layered proof, which divides its work among twelve times as many calls. The standalone proof is less than a third as large and is backed by stronger theorems, but even with its checks left out it spends about ten times as long per Keccak round.

For the first three proofs, the last column counts calls of $h$ only, which is the hashing that a block prover would have to prove. For the other two it counts calls of a hash other than Keccak, challenges included, so they compare only roughly.

Our estimate puts a payment in a full batch at 3.8 to 4.4 kB on chain, authorization not included, whereas for a complete merged payment in Tachyon we [count 0.77 kB](../../code/shared/tachyon-sizes/). The figure comes from scaling the light proof's block proof by our verifier's hash calls. Theorem 5 does not extend to a batch. After four adjustments to the proof, and given a correct layout of the block proof, a bound that extracts by rewinding covers one, and guarantees only 55 bits (Section E).

## A. Definitions

Let $`K=\mathbb{F}_2[X]/(X^{128}+X^7+X^2+X+1)`$, and let $F=\mathrm{GF}(2^{16})$ be its subfield. The prover commits to elements of $K$, which we call *cells*. A cell $`w=\sum_{\beta}X^{\beta}\,\mathrm{bit}_{\beta}(w)`$ holds two of the 25 64-bit lanes of a Keccak state. We use throughout that a nonzero polynomial of total degree $d$ vanishes at a uniform point with probability at most $d/|K|$.

**Keccak.** A round maps a state $S$ to $\chi(LS)+\mathrm{rc}$, where $L$ is linear over $`\mathbb{F}_2`$ and the constants of the 12 rounds are $`\mathrm{rc}_0,\ldots,\mathrm{rc}_{11}`$. The rows are indexed by $(y,z)$, with $`y<5`$ and $`z<64`$. On each row, $b=\chi(a)$ is given by $`b_i=a_i+(a_{i+1}+1)a_{i+2}`$, with indices modulo 5.

**The relation.** The statement is a string $x$ together with a public table $\mathsf{Tab}$, whose digest lies in $x$. The witness is 217 *input cells* and 16 *auxiliary cells*. A fixed map fills each cell of the start state of call $`c<27`$ with an input cell, an output cell of an earlier call, or a public constant such as the padding. A call's *output cells* are the 5 cells that hold the rows $`y<2`$ of its state after 12 rounds. The relation $R$ holds if a predicate $R_0$ holds of $x$, $\mathsf{Tab}$ and the input, auxiliary and output cells. A few input cells are read only by $R_0$.

**The constraints.** The predicate is expressed by 640 constraints $A_nB_n+L_n=0$. Here $A_n,B_n,L_n$ are $K$-affine forms in those cells and in the bits of the auxiliary cells. Their coefficients are polynomials, fixed by $x$ and $\mathsf{Tab}$, in 33 *inner variables*, to which the verifier will give random values. This lets one constraint do the work of several. For example, two 32-byte strings are equal exactly if $u_0+u_1Y$ is the zero polynomial, where $u_0$ and $u_1$ are the differences of their halves.

Each constraint gets a weight $\omega_n$, and the weights are distinct non-constant monomials in 53 other variables. Put

```math
\Gamma=\sum_n\omega_n(A_nB_n+L_n).
```

The constraints are *correct* if $\Gamma$ has degree at most 8, and $R_0$ holds exactly when every $A_nB_n+L_n$ is the zero polynomial in the inner variables. Since the weights are distinct monomials in variables of their own, $\Gamma\ne 0$ exactly if $R_0$ fails, and $\Gamma$ has no constant term.

**The prototype's payment.** Each of the two input notes (coins) takes 12 calls: its key, its commitment, two nullifiers, a Merkle leaf that holds two notes, and seven five-ary nodes. The two output commitments and a binding of the key take the other 3. A *nullifier* is the value that marks a note as spent, and here it changes with the *era*, a period of the chain (compare [routed nullifiers](../sets/routed-nullifiers.md)).

The paths are this short because they end in a table of $32\times 256$ roots rather than at a single root. Half of the table belongs to the current era and half to the one before. With $2\cdot 5^7$ notes under each root, an era holds $2^{29.25}$ notes. A note from an era before these two can be spent only if a *checkpoint* (Section H) has carried it forward in every era between its own and the current one. A checkpoint takes the place of a payment's second input and second output, and our costs per payment count none.

The constraints are selections, 32-byte equalities and 52-bit carry chains, and one less familiar test. The prover picks a column of the table with 256 bits $v_i$, and a single constraint shows that at most one of them is set. Write $i=(i_1,i_2)\in[16]^2$ and $`\upsilon_i=\xi_{i_1}\zeta_{i_2}`$, for 32 inner variables $\xi,\zeta$. Then

```math
\Big(\sum_i\upsilon_iv_i\Big)\Big(\sum_i\upsilon_i^2v_i\Big)+\sum_i\upsilon_i^3v_i=\sum_{i\ne j}\upsilon_i\upsilon_j^2\,v_iv_j.
```

The monomial $`\xi_{i_1}\xi_{j_1}^2\zeta_{i_2}\zeta_{j_2}^2`$ determines $(i,j)$, so the sum is zero only if every $v_iv_j$ in it is. The test has degree 6 and its weight has degree 2, which is where the bound of 8 comes from.

Among other options, the predicate also allows a second asset and a fee set after proving. Its full statement appears in Section H, with the checks that it leaves to a ledger. The theorems apply to any correct constraints, and they concern the proof, not a ledger.

The predicate has a [*simulation trapdoor*](../../08-zero-knowledge.md), the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a preimage of one fixed digest frees the public outputs. It is there so that a privacy argument can simulate proofs without programming a hash, though the simulators of Section F do not need it. The digest is a public constant, so nobody generates a secret, but whoever found a preimage could forge proofs.

**Round-by-round knowledge.** We bound a cheating prover one challenge at a time, with a form of the notion of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). Each prefix of a transcript that ends in a challenge is labeled *doomed* or *alive*. The empty prefix is doomed, and a doomed full transcript is rejected. A deterministic extractor $E$ reads the first two messages and the challenge between them. The protocol has *errors* $\varepsilon_i$ if:

- the first challenge makes the prefix alive with probability at most $\varepsilon_1$;
- for $i\ge 2$, if the prefix is doomed and $E$ outputs no witness, then whatever the next message is, challenge $i$ makes the prefix alive with probability at most $\varepsilon_i$.

The first message is a list of columns, and the verifier reads only those picked out by the last challenge. A column may be *erased*, and the verifier rejects if it reads one. Erased columns will represent Merkle leaves that the prover never hashed.

**Hiding.** The adversary chooses a true $(x,\mathsf{Tab},w)$. It sees either a proof made from a fresh seed, or a simulation from $(x,\mathsf{Tab})$ that may program $G$. All parties together make $Q$ queries to $G$. The errors of several proofs add.

**Primitives.** In the prototype, $G$ is BLAKE3 with extended output, which [we assume](../systems/hash-modes.md) acts as a programmable random oracle up to its 128-bit security level. The hash $h$ is TurboSHAKE128, and $\delta_h$ bounds the advantage in telling $h(\nu\Vert m)$ from $h(\nu\Vert 0)$, for a chosen $m$ and a hidden uniform 16-byte salt $\nu$. Seeds have 32 bytes and are expanded by AES-256 in counter mode, with public counters. The advantage against this generator, summed over the hidden seeds of one proof (46 in the main set), is at most $`\varepsilon_{\mathrm{prg}}`$.

## B. Two rounds as one quadratic system

The second hint is $\eta=b_2(b_0+b_3)$. In the following equations, the first five express $\chi^{-1}$ and the last two check the hints.

**Lemma 1 (two hints).** For bits $a_0,\ldots,a_4,b_0,\ldots,b_4,\eta,g$, put

```math
\begin{aligned}
E_0&=a_0+b_0+b_2+b_4+g+b_1(b_2+b_3)+b_4(b_1+b_3+g),\\
E_1&=a_1+b_0+b_1+b_3+\eta+b_4(b_0+\eta)+b_3(b_1+g),\\
E_2&=a_1+a_2+b_0+b_2+b_3+b_4+\eta+b_0(b_1+b_4+g)+b_3(b_1+b_4),\\
E_3&=a_3+b_0+b_2+b_3+g+b_0b_4+b_1(b_2+g),\\
E_4&=a_4+b_1+b_3+b_4+\eta+b_0(b_1+b_3+\eta),\\
E_5&=\eta+b_0b_2+b_2b_3,\\
E_6&=g+b_1b_3+b_2b_4.
\end{aligned}
```

All seven vanish exactly if $b=\chi(a)$, $\eta=b_2(b_0+b_3)$ and $g=b_1b_3+b_2b_4$. Every product has a factor among $b_0,b_1,b_3,b_4$.

*Proof.* $E_5$ and $E_6$ fix the hints. The equations $E_0,\ldots,E_4$ are unitriangular in $a$, so each $b$ has exactly one solution $a$, and it remains to see that this solution is $\chi^{-1}(b)$. The inverse is $`a_i=b_i+(b_{i+1}+1)(b_{i+2}+(b_{i+3}+1)b_{i+4})`$, as its 32 cases confirm. Expanded,

```math
a_i=b_i+b_{i+2}+b_{i+4}+b_{i+1}b_{i+2}+b_{i+1}b_{i+4}+b_{i+3}b_{i+4}+b_{i+1}b_{i+3}b_{i+4}.
```

Write $`b_{ij}=b_ib_j`$ and $`b_{ijk}=b_ib_jb_k`$. The products with hints are $`b_4g=b_{134}+b_{24}`$, $`b_1g=b_{13}+b_{124}`$, $`b_0g=b_{013}+b_{024}`$, $`b_0\eta=b_{02}+b_{023}`$ and $`b_4\eta+b_3g=b_{024}+b_{13}`$. Substituting them turns $E_0$, $E_1$, $E_1+E_2$, $E_3$ and $E_4$ into the five expansions. For example, the non-linear part of $E_0$ becomes $`b_{12}+b_{14}+b_{34}+b_{134}`$. ∎

What matters is that the equations are linear in $a$. If $S$ is a committed state, the input to the second $\chi$ after it is $a=L(\chi(LS)+\mathrm{rc})$, which has degree 2 in $S$. Substituting it leaves all seven equations quadratic in the committed bits. Packed into cells, a state and its hints take 288 bytes against 400 for two states, a saving of 28%.

Could one hint do? Not in equations of this shape, linear in $a$ with constant coefficients. Whatever function of the row the hint is, it reaches at most three of the five cubic terms, as an [exhaustive search](../../code/short-proofs/keccak-payment-proof/hints.c) and a proof in Lean both show. This does not rule out hints that are shared between rows.

## C. Two ways to fold

### Three copies at a time

A sumcheck round joins two copies of a system by drawing a line through them, with one copy at $Y=0$ and the other at $Y=1$. We join three, by a polynomial of degree 2 that has the third copy as its leading coefficient, its "value at infinity". The interpolation weights and their sum are

```math
\alpha(Y)=(1+Y,\;Y,\;Y+Y^2),\qquad\sigma(Y)=1+Y+Y^2.
```

We also put $`\varphi(Y)=(1+Y^3,\,Y+Y^2+Y^3,\,Y+Y^4,\,Y+Y^2,\,Y^2+Y^3)`$ and $\lambda(t)=(1,t,t,t,t^2)$. All are indexed from 0.

**Lemma 2 (three copies).** Let $q$ be a quadratic form, $\ell$ a linear form and $d_0,d_1,d_2$ vectors over a commutative ring of characteristic 2. Let $\hat{d}=\sum_i\alpha_i(Y)d_i$ and $H=q(\hat{d})+\sigma(Y)\ell(\hat{d})$. Then $`H=\sum_{i<5}t_i\varphi_i`$, with $t_i=q(d_i)+\ell(d_i)$ for $`i<3`$. The $\varphi_i$ are a basis of the polynomials of degree at most 4. If $H=\sum_kh_kY^k$, then

```math
\sum_{i<3}\alpha_i(\tau)\,t_i=\sum_k\lambda_k(\tau)\,h_k.
```

*Proof.* Polarizing $q$ gives

```math
q(\hat{d})=\sum_i\alpha_i(\alpha_0+\alpha_1+\alpha_2)\,q(d_i)+\sum_{i<j}\alpha_i\alpha_j\,q(d_i+d_j).
```

The sum of the $\alpha_i$ is $\sigma$, and $\alpha_i\sigma=\varphi_i$. The cross terms are $\alpha_0\alpha_1=\varphi_3$, $\alpha_1\alpha_2=\varphi_4$ and $\alpha_0\alpha_2=\varphi_3+\varphi_4$. This proves the first claim. For any combination $H$ of the $\varphi_i$, we have $t_0=H(0)$, $t_1=H(1)$ and $t_2=h_4$. The five $\varphi_i$ span, and so are a basis: $Y=\varphi_1+\varphi_4$, $Y^2=\varphi_3+Y$, $Y^3=\varphi_4+Y^2$, $Y^4=\varphi_2+Y$ and $1=\varphi_0+Y^3$. Finally, the functional $(1+\tau)H(0)+\tau H(1)+(\tau+\tau^2)h_4$ takes the values $1,\tau,\tau,\tau,\tau^2$ on the monomials $Y^k$. ∎

So the one polynomial $H$ carries the results of all three copies. Its value at a random point is a claim of the same shape as before, quadratic plus linear, about a single vector. The weights $\alpha_i(\tau)$ stay out of $H$ and enter only through $\lambda$, as they do for two copies in the zerocheck of [Gruen](https://eprint.iacr.org/2024/108).

### Many products at a time

The second fold shortens an inner product, in the manner of [Boneh et al.](https://eprint.iacr.org/2019/188) and of [Delpech de Saint Guilhem, Orsini and Tanguy](https://eprint.iacr.org/2021/215). For two products, note that $A_0B_0+A_1B_1$ is the middle coefficient of $(A_0+A_1r)(B_0r+B_1)$. The prover sends the other two coefficients, the verifier puts the claimed value between them and picks $r$, and one product is left. The same works for any number $N$ of blocks.

**The radix-$`N`$ step.** The claim is $`v=\sum_{i<N}\langle A_i,B_i\rangle+m`$. The prover sends $`h_d=\sum_{i-j=d}\langle A_i,B_j\rangle`$ for $`0<|d|<N`$. On the challenge $r$, set

```math
v'=r^{N-1}v+\sum_dr^{d+N-1}h_d,\qquad A'=\sum_ir^iA_i,\qquad B'=\sum_jr^{N-1-j}B_j.
```

The new claim is $v'=\langle A',B'\rangle+r^{N-1}m$.

**Lemma 3 (radix step).** The step is complete, and a false claim becomes true with probability at most $(2N-2)/|K|$.

*Proof.* We have $`\langle A',B'\rangle=\sum_{i,j}r^{i-j+N-1}\langle A_i,B_j\rangle`$. So if $\mathrm{err}$ is the error in $v$ and $\delta_d$ the error in $h_d$, the new error is $`r^{N-1}\mathrm{err}+\sum_{d\ne 0}r^{d+N-1}\delta_d`$. This polynomial has degree at most $2N-2$, and its coefficient of $r^{N-1}$ is the old error. ∎

## D. The protocol

The protocol has sixteen steps, each a message followed by a challenge. A challenge may consist of several field elements.

| Steps | What they do |
| --- | --- |
| 1–2 | Commit to the cells, test the encoding, and weight the Keccak equations |
| 3–6 | Fold the 162 copies into one, and add the 640 constraints |
| 7–10 | Fold 3,072 products into one, and open one of its factors |
| 11–13 | Turn a linear claim about bits into a linear claim about cells |
| 14–16 | Fold the committed matrix into one row, and open 64 columns |

### What is committed

**The cells.** Let $S_k$ be a call's state after $2k$ rounds. For each of $k=1,\ldots,5$, the call has 13 state cells, with the last half cell unused, and 5 hint cells, one for each $y$, holding the lanes of $\eta$ and $g$. For $k=6$ it has only the 5 output cells and the 2 hint cells for $`y<2`$. After the 27 calls come the 217 input cells and the 16 auxiliary cells. Last come uniform cells for zero knowledge: masks $`\mu_0,\ldots,\mu_{127}`$, 163 pads and one more mask $P$. That makes 3,144 cells.

**The copies.** Copy $(c,k)$, for $`k<6`$, is the pair of rounds of call $c$ that leads from $S_k$ to $`S_{k+1}`$. Since $162=3^4\cdot 2$, we index the copies by four ternary digits and a bit: $c=c_1+3c_2+9c_3$ and $k=s+2j$, with $`s<2`$ and $`j<3`$.

A copy has the data vector $`d=(LS_k,\ u,\ \mathrm{rc}_{2k})`$, where $u$ lists $(b,\eta,g)$ for every row and $`b=S_{k+1}+\mathrm{rc}_{2k+1}`$. With $`a=L(\chi(LS_k)+\mathrm{rc}_{2k})`$, each equation of Lemma 1 at each row is a quadratic form plus a linear form in $d$. Because the round constant is part of the data, these forms are the same for all copies. For $k=5$ and $y\ge 2$ the output is not committed. There we set $u=0$ and call the row *free*, since its equations need not hold.

**The matrix.** The cells are laid out in a matrix with 32 rows $`f_0,\ldots,f_{31}`$, each a polynomial over $K$ of degree at most 175. The rows are evaluated at $n$ points of $F$, and the values at one point make a *column*. The verifier will open 64 columns, so a row needs 64 coefficients of pure randomness to hide the other 112.

We put that randomness to a second use. Of the $n$ points, 64 are *seeded*, and form an $`\mathbb{F}_2`$-subspace; the other $n-64$ are *plain*. The prover chooses uniform columns at the seeded points and interpolates the rows through them. Each of those columns can then be expanded from a seed, and opening it costs 32 bytes, against 612 for a plain column in the main set.

Precisely, let $`\Xi_0,\ldots,\Xi_{175}\in F[Y]`$ have degrees $0,\ldots,175$, and let $\Xi_i$ vanish on the seeded points for $i\ge 64$. A row is $f=\sum_if^{(i)}\Xi_i$. Its first 64 coefficients are fixed by its uniform values on the seeded points, and the last 112 are its *top*. The tops $T_0$, $T_1$ and $`T_{31}`$ are uniform. For $`i<29`$, the top $`T_{i+2}`$ has a zero at position $i$, called a *diagonal cell*, and its other positions hold the cells. Spare positions get weight zero in every claim. The uniform tops and the diagonal cells serve zero knowledge (Lemma 6).

One more row $`f_{\mathrm{m}}`$, the *mask row*, is entirely uniform. Its values are $\kappa$ bytes wide, and lie in $F^{\kappa/2}$.

### The sixteen steps

The verifier carries a running value $v$, which is claimed to equal some function of the committed data. The elements sent in steps 3–9, 11 and 12 are *padded*: the prover sends the true value plus a pad cell that is used only there, as [Frigo and shelat](https://eprint.iacr.org/2024/2010) do. Such elements enter $v$ linearly. So the verifier tracks the weight of each in $v$, and gives its pad the same weight in the final linear claim, where the two cancel. Until then, we write $v$ with the pads removed.

**Step 1.** The prover sends the $n$ columns. The challenge is $`\rho_0,\ldots,\rho_{36}`$.

**Step 2.** Let $\pi:K^6\to F^{\kappa/2}$ be a fixed $F$-linear surjection. The prover sends all 176 coefficients of

```math
U=f_{\mathrm{m}}+\pi\Big(\big(\textstyle\sum_i\rho_{l+i}f_i\big)_{l<6}\Big).
```

The challenge is $`\theta_0,\ldots,\theta_{17},\tau_1,\tau_2,\tau_3`$. Equation $E_i$ at row $(y,z)$ gets the weight $`\theta_{\lfloor m/2\rfloor}X^{64(m\bmod 2)+z}`$, where $m=7y+i$. To keep the free rows apart, we sum the weighted equations in two *parts*: $`q_{\mathrm{lo}}+\ell_{\mathrm{lo}}`$ over $`y<2`$, and $`q_{\mathrm{hi}}+\ell_{\mathrm{hi}}`$ over $y\ge 2$. Call $c$ gets the weight $`\alpha(\tau;c)=\prod_i\alpha_{c_i}(\tau_i)`$.

**Step 3 (fold $j$).** For each part and each $s$, let $`H_{\mathrm{part},s}=\sum_c\alpha(\tau;c)H`$, where $H$ is the polynomial of Lemma 2 for the copies $j=0,1,2$ of call $c$. In the basis $\varphi$, its coordinates $t_0,t_1,t_2$ should be zero, except that $t_2$ for $(\mathrm{hi},1)$ comes from the free rows. The prover sends that $t_2$ and every $t_3$ and $t_4$, which makes 9 elements, and the verifier sets the other coordinates to 0. The challenge is $r_0,\psi,\tau_0$. Set $`q=q_{\mathrm{lo}}+\psi q_{\mathrm{hi}}`$, $`\ell=\ell_{\mathrm{lo}}+\psi\ell_{\mathrm{hi}}`$ and

```math
v=\sum_s\alpha_s(\tau_0)\,(H_{\mathrm{lo},s}+\psi H_{\mathrm{hi},s})(r_0).
```

**Step 4 (fold $c_2$ and $c_3$).** For each $s$ and $c_1$, let $\hat{d}$ be the sum of the data vectors with weights $`\alpha_j(r_0)\alpha_{c_2}(Y_2)\alpha_{c_3}(Y_3)`$. The prover sends the 24 non-constant coefficients $`h_{il}`$ of

```math
\sum_{s,c_1}\alpha_s(\tau_0)\alpha_{c_1}(\tau_1)\,\big[q(\hat{d})+\sigma(r_0)\sigma(Y_2)\sigma(Y_3)\,\ell(\hat{d})\big].
```

The constant coefficient is implied by $v$. On the challenge $r_2,r_3$, add $`\sum(r_2^ir_3^l+\lambda_i(\tau_2)\lambda_l(\tau_3))h_{il}`$ to $v$.

**Step 5 (fold $c_1$).** In the same way, the prover sends 4 coefficients $h_i$. On the challenge $r_1$, add $\sum(r_1^i+\lambda_i(\tau_1))h_i$ to $v$. The linear form has by now collected the factor $`e=\prod_{i=0}^3\sigma(r_i)`$.

**Step 6 (fold $s$).** The last two copies are joined with the weights $(1+Y,Y)$, and the prover sends the coefficients $h_1,h_2$ of the resulting quadratic $H$. The challenge is $r_4$, with values for the 86 variables of $\Gamma$. Add $(r_4+\tau_0)h_1+(r_4^2+\tau_0)h_2$ to $v$. Since $\Gamma$ should be zero, it joins the claim without changing $v$:

```math
v=q(\hat{d})+e\,\ell(\hat{d})+e\,\Gamma,\qquad\hat{d}=\sum_{c,k}\epsilon(c,k)\,d_{c,k},\qquad\epsilon(c,k)=\alpha_j(r_0)\,\alpha_s(r_4)\prod_{i=1}^3\alpha_{c_i}(r_i).
```

Write the right side as $`\langle A,B\rangle+e\,m`$, where $m$ is affine and the inner product has 3,072 pairs of affine forms. Each of the 320 Keccak rows supplies seven pairs. Four cover the products in $u$, by the last claim of Lemma 1. The other three cover the forward $\chi$: if $n_0,\ldots,n_4$ is a row of the folded $LS_k$, and $W_i$ are the weights pulled back through $L$, then

```math
\sum_iW_in_{i+1}n_{i+2}=n_1(W_0n_2+W_4n_0)+n_3(W_1n_2+W_2n_4)+n_0W_3n_4.
```

The constraints add the 640 pairs $`(A_n,e\,\omega_nB_n)`$. The pair $(P,0)$ goes at index $376=15\cdot 24+16$, and the remaining pairs are zero.

**Steps 7, 8 and 9.** Apply radix steps with $N=8$, 16 and 24, starting from the top digit of the index, with challenges $r_7$, $r_8$ and $r_9$. One product is left. The claim is $`v=a^{*}b^{*}+\Sigma m`$, where $`\Sigma=e\,r_7^7r_8^{15}r_9^{23}`$.

**Step 10.** The prover reveals the first factor, $`a'=a^{*}`$. It can afford to, since $P$ masks that factor and added nothing to the inner product. The challenge is $\varrho$. The verifier rejects if $\Sigma=0$, and otherwise replaces $v$ by $v/\Sigma+\varrho a'$. The claim becomes

```math
v=(a'/\Sigma)\,b^{*}+\varrho\,a^{*}+m.
```

This is affine, but it reads single bits of cells, and the commitment can open only $K$-linear claims about whole cells. Pulling the weights back through $L$ writes the right side as a constant plus

```math
\sum_{i<48}\langle Z_i,g_i\rangle+\langle w,\text{cells}\rangle,
```

with public $g_i\in K^{128}$ and $w$. Each *group* $Z_i\in K^{128}$ has an entry for every bit position $\beta$. For each of the 13 cell positions of $S_k$ and the 18 of $u$, there is a group $`Z_{i,\beta}=\sum_{c,k}\epsilon(c,k)\,\mathrm{bit}_{\beta}(\text{that cell of copy }(c,k))`$. Unused half cells are included, with weight 0. Another 16 groups are the bits of the auxiliary cells. The remaining group is a mask, $`Z_{0,\beta}=\sum_uX^u\,\mathrm{bit}_{\beta}(\mu_u)`$, with $g_0=0$.

**Steps 11 and 12.** Apply radix steps with $N=3$ and 16 to the groups. The claim is now $v=\langle Z,g\rangle+\langle w',\text{cells}\rangle$, up to a public constant, where

```math
Z_{\beta}=Z_{0,\beta}+\sum_{\text{cell}}\omega(\text{cell})\,\mathrm{bit}_{\beta}(\text{cell}).
```

The weights $\omega$ are public, and the sum includes the constant cells.

**Step 13.** View $Z$ as a $128\times 128$ matrix of bits. Transposing it exchanges the roles of weights and cells, which is the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504). The prover sends the transpose,

```math
s_u=\sum_{\beta}X^{\beta}\,\mathrm{bit}_u(Z_{\beta})=\mu_u+\sum_{\text{cell}}\mathrm{bit}_u(\omega(\text{cell}))\,\text{cell},\qquad u<128.
```

Each $s_u$ is linear in whole cells, and the verifier recovers $Z$ as $s^{\mathsf{T}}$. The challenge is $\vartheta\in K^{128}$ and $\delta$. Add $\langle s^{\mathsf{T}},g\rangle+\langle\vartheta,s\rangle$ and the constants to $v$. A cell now has the weight $`w'+\sum_u\vartheta_u\,\mathrm{bit}_u(\omega)`$, the mask $\mu_u$ has the weight $\vartheta_u$, and every diagonal cell has the weight $\delta$. With the pads included, the claim is $v=\sum_i\langle T_i,B_i\rangle$, for public weight rows $B_i$ with $`B_0=B_1=B_{31}=0`$.

**Steps 14 and 15.** Write the index of a matrix row as $i=8j+p$. Apply a radix-4 step on $j$, with challenge $r$, and a radix-8 step on $p$, with challenge $r'$. Their 6 and 14 elements are not padded. Let $B$ be the folded weight row.

**Step 16.** The prover sends all coefficients of the folded row $`y=\sum_{j,p}r^jr^{\prime p}f_{8j+p}`$. The challenge is a uniform set $\Omega$ of $t_s$ seeded points and $t_p=64-t_s$ plain points. The verifier accepts if $\langle\mathrm{top}(y),B\rangle=v$, and both $U$ and $y$ match the columns on $\Omega$.

### The non-interactive proof

One seed expands to a 32-byte salt, the 64 column seeds, the masks, the pads and the leaf salts. A seeded column and its leaf salt come from that column's own seed. Every column is hashed whole by $h$, with its 16-byte salt first and with its index. Trees of $h$ with a fixed shape lead to some top nodes, and the root is $h(\text{salt}\Vert\text{top nodes})$.

The first query is $G(\text{code id},\text{parameters},x,\text{root})$. The *code id* in it is a consensus constant that names the protocol. Every answer is a 32-byte state along with a challenge. The query after each answer consists of that state and the $h$-digest of the next message. Being no longer than a digest, the messages of steps 6 and 10 are *kept*: each enters the query unchanged.

The final query additionally includes a 4-byte *grinding nonce*. The prover picks the smallest nonce for which $\gamma$ bits of the answer are zero, its other bits yield the 64 points, and the Merkle paths fit a fixed length. In the main set, [a share of 0.61](../../code/short-proofs/keccak-payment-proof/counts.py) of the point sets fit, so the search takes about 210 tries. If $G$ is a random oracle the tries are independent, and all $2^{32}$ nonces fail with probability below $2^{-10^7}$ in either set. Zeros fill the spare positions and unused half cells. The honest prover is then a deterministic function of $(\text{seed},x,\mathsf{Tab},w)$.

The proof carries only the tops of $U$ and $y$, and opens $\Omega$ with $t_s$ seeds and $t_p$ columns. The verifier rebuilds the other 64 coefficients of $U$ and $y$ by interpolation, and compares digests. It rejects unless the $\gamma$ bits of the last answer are zero and the opened columns lead to the root. It takes the code id, the parameters, the table and the table's digest from its own state.

| | Points $n$ | Seeded openings $t_s$ | Mask bytes $\kappa$ | Grinding bits $\gamma$ |
| --- | --- | --- | --- | --- |
| Main set | 640 | 19 | 84 | 7 |
| Faster set | 576 | 13 | 80 | 5 |

The stub is what a validator needs, beside $x$, to recompute the challenges. It has 14 digests, the two kept messages (32 and 16 bytes) and the nonce, for 500 bytes in all.

## E. Knowledge soundness

Most steps are sound because a nonzero polynomial has few roots. The first works differently. The combination $U$ is so wide, $\kappa$ bytes to a coefficient, that we can afford a union bound over every set of 177 columns. In the main set there are about $2^{540}$ such sets, and one that is off the code escapes with probability $2^{-672}$. If none escapes, a prover whose claim is still false at the end can match at most 175 of the 640 columns, and needs all 64 openings to fall among them.

**Theorem 4 (round-by-round knowledge).** Let the constraints be correct. The interactive proof is complete unless $\Sigma=0$, which has probability at most $11/|K|$. The errors of its first and last steps are

```math
\varepsilon_1=\binom{n}{177}2^{-8\kappa},\qquad\varepsilon_{16}=\max_{0\le i\le 64}\frac{\binom{64-i}{t_s}\binom{111+i}{t_p}}{\binom{64}{t_s}\binom{n-64}{t_p}},
```

and those of the steps between are as follows.

| Step $i$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $`\varepsilon_i\,\vert K\vert`$ | 7 | 6 | 8 | 4 | 8 | 14 | 30 | 46 | 1 | 4 | 30 | 1 | 6 | 14 |

*Proof.* Completeness follows from the identities below, with all errors zero. For $\Sigma$ to vanish, one of four challenges must be among the two roots of $\sigma$, or one of three others must be zero.

*Step 1.* For 177 columns that are not erased, their *syndrome* is the $F$-linear combination that kills all polynomials of degree at most 175. Suppose that its part $\Delta\in K^{32}$ on the rows $`f_0,\ldots,f_{31}`$ is nonzero, with last nonzero index $i$. The sum $`\sum_{i'}\rho_{l+i'}\Delta_{i'}`$ contains $`\rho_{l+i}`$, which occurs for no smaller $l$. So the six sums are jointly uniform, and their image under $\pi$ equals the mask row's syndrome with probability $2^{-8\kappa}$. The prefix is alive if this happens for some set.

Otherwise, let $\mathcal{A}$ be the set of unerased columns that match $U$. If $|\mathcal{A}|\le 175$, then $E$ outputs nothing and the prefix stays doomed until step 16. If $\mathcal{A}$ is larger, each of its subsets of size 177 has $\Delta=0$, so the rows on $\mathcal{A}$ are the values of unique polynomials $`f_i^{*}`$. The extractor interpolates them and outputs the input and auxiliary cells. From here on, a *true* value is one computed from the $`f_i^{*}`$, and is marked with a star.

*What failure means.* Suppose that the equations of Lemma 1 hold on every row that is not free. Then $`S_{k+1}=\chi(a)+\mathrm{rc}_{2k+1}`$ on those rows. Consecutive copies read the same cells, so by induction over rounds and calls the output cells are right. Hence, if $E$ outputs no witness, one of these equations fails or $\Gamma\ne 0$.

After steps 2–5, call a prefix doomed if the current claim is false or $\Gamma\ne 0$. From step 6 on, call it doomed if the claim is false. It is also doomed once a factor of $\Sigma$ is zero, since the verifier will reject. In steps 2–5 we may assume $\Gamma=0$, as otherwise there is nothing to show.

*Step 2.* The claim is that

```math
D(\mathrm{part},s,j)=\sum_c\alpha(\tau;c)\,(q_{\mathrm{part}}+\ell_{\mathrm{part}})(d_{c,s+2j})
```

is zero for every triple but $(\mathrm{hi},1,2)$. This sum equals $`\sum_c\alpha(\tau;c)\sum_i\theta_i\,\mathrm{word}_i(c)`$, where each word packs the values of up to 128 equations. Those values are *bits*, and they sit on distinct powers of $X$, so a word is zero only if all of them are. The two parts use separate weights, $\theta_0,\ldots,\theta_6$ and $`\theta_7,\ldots,\theta_{17}`$, and the polynomials $\alpha(\tau;c)$ are linearly independent. So some $D$ in the claim is a nonzero polynomial of degree at most $1+6$.

*Step 3.* By Lemma 2, the true $`H_{\mathrm{part},s}`$ has $t_j=D(\mathrm{part},s,j)$. The verifier's has 0 in some coordinate where $D\ne 0$, so one of the four differences is nonzero. The multipliers $\alpha_s(\tau_0)$ and $\psi\alpha_s(\tau_0)$ are linearly independent, so the error is nonzero, of degree at most $1+1+4$. The new claim is that $v$ is the sum of $q+\sigma(r_0)\ell$ over the folded copies, with weights $\alpha_s(\tau_0)\alpha(\tau;c)$.

*Steps 4 and 5.* Apply Lemma 2 in $Y_2$ over the ring $K[Y_3]$, and then in $Y_3$. It shows that the true value of the claim is $`\sum\lambda_i(\tau_2)\lambda_l(\tau_3)h_{il}^{*}`$. The verifier's update evaluates the polynomial whose constant term makes this sum equal to $v$. If $v$ is false, that polynomial differs from the true one, and both have degree at most 8. Step 5 is the same in one variable, with degree 4.

*Step 6.* The old true value is $(1+\tau_0)H(0)+\tau_0H(1)=h_0+\tau_0h_1+\tau_0h_2$. The new error is $`\Delta'(r_4)+e\,\Gamma`$, where $e\ne 0$ and $\Delta'$ is the difference between the verifier's quadratic and the true one. If $\Gamma\ne 0$, its monomials are not constant and do not involve $r_4$, so $\Delta'$ cannot cancel them. If $\Gamma=0$, the old claim was false, and $\Delta'\ne 0$. The degree is at most 8.

*Steps 7–9, 11, 12, 14 and 15.* These are Lemma 3.

*Step 10.* The new error is $`(\mathrm{err}+(a'+a^{*})b^{*})/\Sigma+\varrho(a'+a^{*})`$. This is $\mathrm{err}/\Sigma$ if $`a'=a^{*}`$, and has degree 1 in $\varrho$ otherwise. The groups $Z_i$ are defined from the bits of the true cells, so no constraint has to force anything to be a bit.

*Step 13.* The new error is $`\mathrm{err}+\langle(s+s^{*})^{\mathsf{T}},g\rangle+\langle\vartheta,s+s^{*}\rangle+\delta\sum_iz_i`$, where the $z_i$ are the diagonal cells. It has degree at most 1. It is nonzero by its terms in $\vartheta$ if $`s\ne s^{*}`$, and by its constant term otherwise.

*Step 16.* If $v$ is false and the equation on $\mathrm{top}(y)$ holds, then $`y\ne y^{*}`$. The verifier accepts only if $\Omega$ lies inside $\mathcal{A}$ and among the zeros of $`y+y^{*}`$, a set of at most 175 points. When $|\mathcal{A}|\le 175$, the set is $\mathcal{A}$ itself. If it has $64-i$ seeded points, it has at most $111+i$ plain ones. ∎

We [compute](../../code/short-proofs/keccak-payment-proof/counts.py) $\varepsilon_1=2^{-132.4}$ and $`\varepsilon_{16}=2^{-117.9}`$ for the main set, and $2^{-132.1}$ and $2^{-119.9}$ for the faster set. In both, grinding brings the last step to $`2^{-\gamma}\varepsilon_{16}=2^{-124.9}`$. The weakest step is then the one of radix 24:

```math
\varepsilon=\max(\varepsilon_1,\ldots,\varepsilon_{15},2^{-\gamma}\varepsilon_{16})=46/|K|=2^{-122.5}.
```

The next theorem has the form of the standard bound for the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116).

**Theorem 5 (extraction).** Let the constraints be correct, let $h$ and $G$ be random oracles that $R$ does not call, and suppose the following.

- The string $x$ fixes $\mathsf{Tab}$, with one table for each digest. If the digest is the root of an $h$-tree that the verifier has hashed, treat $\mathsf{Tab}$ as a message under it.
- Inputs are parsed injectively. First, middle and last queries to $G$ can be told apart, and so can the leaves, nodes, roots and messages of $h$. Digests and states sit at fixed offsets.
- The $\gamma$ grinding bits are disjoint from the bits that draw $\Omega$.

Let $Q$ count the 160-byte blocks of all queries, the verifier's included. Then there is an extractor that sees the queries and does not rewind, and the probability that the verifier accepts while it finds no witness is at most $Q\varepsilon+3(Q+1)^2/2^{256}$.

*Proof.* Call it *bad* if two answers (digests or states) are equal, or if an answer equals a 32-byte digest or state field of its own query or an earlier one. A block has at most five such fields, so the bad event has probability at most

```math
\frac{Q(Q-1)+5Q(Q+1)}{2^{257}}\le\frac{3(Q+1)^2}{2^{256}}.
```

At each new query to $G$, follow states back to a first query, and follow digests down to messages, using only queries made before the one that holds the digest. Erase the columns that are not reached. Outside the bad event, injective parsing makes this prefix unique. Moreover, the accepted proof's queries were made in order, and every message and opened column is reached.

The accepted transcript is alive, so some query turned a doomed prefix alive. Each prefix is fixed before its answer is drawn. If $E$ fails on it, it turns alive with probability at most $\varepsilon_i$, or $`2^{-\gamma}\varepsilon_{16}`$ in the last step, where rejection sampling gives a uniform $\Omega$ and the limit on path length can only reject. Sum over the queries. ∎

The prototype falls outside this theorem, because its relation contains the permutation of $h$. It does satisfy the theorem's other conditions. Lemma 10 establishes that the constraints are correct. The queries to $G$ have different lengths: 480 bytes for the first, 64 or 48 for those in the middle, 68 for the last. Uses of $h$ are distinguished by TurboSHAKE's domain byte, which is 64, 65 and 66 for leaves, nodes and the root and 4 for the table; messages take other values, and each message's length is determined by its step.

### What a batch would leave on chain

The short stub is meant for [a batch](../recursion/light-wallet-batch-absorber.md), in which one *block proof* shows that many wallet proofs pass their checks. Validators derive the challenges from the stubs, so $G$ stays outside the circuit. The rest of the check must consist of calls of $h$ and of linear equations on the bits that those calls hash. This section sketches how our proof would fit, and estimates the cost.

Our verifier has the right shape. Its weights depend only on $x$, $\mathsf{Tab}$, the challenges and the kept messages. The other elements enter $v$ linearly, $\langle s^{\mathsf{T}},g\rangle$ is linear in the bits of $s$, and the column tests are linear in hashed bits. The block prover first expands the seeds and rebuilds $U$ and $y$, outside the circuit. That is safe because the expanded columns and the rebuilt messages are what the digests bind.

Our proof would need four adjustments. The block proof requires $s$ to lie in the first blocks of hash inputs, and every hashed word to use a single basis of $K$. It further requires whole 16-byte words, which would raise the main set's mask row to $\kappa=96$. This adds 1,884 bytes, for a proof of 51.7 kB whose verifier makes [16 more hash calls](../../code/short-proofs/keccak-payment-proof/run.out) on average. The fourth adjustment concerns the extractor below, which wants each query to $G$ to contain the code id, the parameters, $x$ and the entire stub up to that point instead of a 32-byte state. The longest query is then 948 bytes long. A validator that retains the hash state of the common prefix absorbs at most 31 BLAKE3 blocks in total. Lemma 8 is not affected, because every later query includes the kept message of step 6.

A 1.50 MB block proof accommodates $2^{18}$ hash calls. The more a verifier hashes, the fewer payments share it. The estimates in the table come from [scaling](../../code/short-proofs/keccak-payment-proof/counts.py) by the largest number of calls in our runs.

| Wallet proof | Hash calls | Proofs in a batch | Stub | Stub and share of the block proof |
| --- | --- | --- | --- | --- |
| Light proof | 325, padded to 328 | 799 | 1,412 bytes | 3.3 kB |
| Faster set | 508 | 516 | 500 bytes | 3.4 kB |
| Main set, with $\kappa=96$ | 608 | 431 | 500 bytes | 4.0 kB |

So the shorter stub pays only with larger batches or a shorter block proof. Adding our 384-byte statement gives the totals of 3.8 and 4.4 kB. Stubs can be shorter still: [a proof with three challenges](three-coin-bit-iop.md) leaves 63 to 96 bytes.

The totals are for full batches. A block of 75 payments needs more than $2^{15}$ calls, and the block proof for $2^{15}$ [already takes 1.01 MB](../recursion/light-wallet-batch-absorber.md). Each payment would then cost over 14 kB, against [0.99 kB](../../conventions.md#tachyons-sizes) in Tachyon.

Validators also have work for every stub. They make 16 queries to $G$, and apply the verifier's tests that read only $x$ and the answers: the $\gamma$ zero bits, $\Sigma\ne 0$ and the tests of $x$ in Section H. They compute the 3,144 weights, which takes a pass of 16,384 products over the table, and they hold each 262 kB table that is in use. The whole scalar verifier, which does this and more, takes 11 ms.

Within a circuit, $h$ is no longer an oracle, and Theorem 5 therefore does not apply. Lemma 1 of [the page on batching fast wallet proofs](../recursion/light-wallet-batch-absorber.md) instead extracts by rewinding, and assumes nothing of $h$ beyond collision resistance. Theorem 4 is in the form that the lemma requires, and once the fourth adjustment is made, the queries are too. The lemma's collision term, $(J+9)Q^2/2^{127}$ for time $Q$ and $J=4(n+2)$, guarantees 57 bits against attackers who make their queries in the protocol's order, not counting decoding time. The version of the term for queries in any order guarantees 55. Both figures are bounds for 256-bit digests; neither is an attack. The lemma supposes that the wallets' proofs are handed over in full. Theorem 4 of that page obtains them from a block proof whose layout is correct, and adds that block proof's own error.

## F. Zero knowledge

Most messages are hidden in the simplest way. Each padded element has its pad, $P$ hides $a'$, the $\mu_u$ hide $s$, and the mask row hides $U$. The difficulty lies in steps 14 to 16. By then the weights on the cells are fixed, so no more pads can be used, and three uniform rows have to hide 20 elements and the top of $y$ together.

A uniform row is seen in these elements through its inner products with the weight rows of the data, $`B_2,\ldots,B_{30}`$. If these 29 rows are linearly independent, those products are independent and uniform. This is the purpose of the diagonal cells: they hold zeros, so their weight $\delta$ changes no true claim, but it makes the 29 rows independent almost always.

**Lemma 6 (row opening).** The rows $`B_2,\ldots,B_{30}`$ are linearly independent except with probability $29/|K|$. Suppose that they are, that $r,r'\ne 0$, and that the data rows are fixed and satisfy the claim of step 13. Then the top of $y$ and the 20 elements of steps 14 and 15 are uniform among the values that satisfy the verifier's equation.

*Proof.* The leading minor of these rows is $\det(B'+\delta I)$, where $B'$ does not depend on $\delta$. It is monic of degree 29 in $\delta$, which gives the first claim.

The view is affine in $`(T_0,T_1,T_{31})`$. It has 132 coordinates and satisfies one nontrivial equation, so it suffices to show that its linear part has rank 131. We find this rank in three stages, each on the kernel of the ones before.

*The top of $y$.* The masks add $`T_0+r'T_1+cT_{31}`$, where $c=r^3r^{\prime 7}$. This has rank 112, with kernel $`T_1=(T_0+cT_{31})/r'`$. On that kernel, $a_i=\langle T_0,B_i\rangle$ and $`b_i=\langle T_{31},B_i\rangle`$ are free for $2\le i\le 30$ and zero otherwise, and $n_i=\langle T_1,B_i\rangle=(a_i+cb_i)/r'$.

*Step 14.* The six elements receive $`a_{8j}+n_{8j+1}`$ for $j=1,2,3$, and $`b_7,b_{15},b_{23}`$. This has rank 6. On its kernel put $`a'_p=\sum_jr^{3-j}a_{8j+p}`$, and define $`b'_p`$ and $`n'_p`$ alike. Then $`b'_7=0`$ and $`a'_0=n'_1`$. The values $`a'_1,\ldots,a'_7,b'_0,\ldots,b'_6`$ are still free, since each contains a free term with coefficient 1, or with coefficient $r$ in the case of $`a'_7`$.

*Step 15.* With $`a'(Y)=\sum_pa'_pY^{7-p}`$ and $b'(Y)$ alike, the elements receive the coefficients of

```math
\Phi=(1+Y/r')\,a'(Y)+r^3(Y^7+r^{\prime 6}Y)\,b'(Y).
```

Let $`a'_0`$ be free for a moment. Divided by $Y+r'$, the terms from $a'$ have degrees $0,\ldots,7$, and those from $b'$ have degrees $7,\ldots,13$. So $\Phi$ ranges over all multiples of $Y+r'$ of degree at most 14, a space of dimension 14. Its coefficient of $Y^7$, the one that is not sent, is $`a'_0+n'_1`$. The relation $`a'_0=n'_1`$ therefore selects exactly the multiples in which that coefficient vanishes, a space of dimension 13.

The rank is $112+6+13=131$. ∎

**Theorem 7 (honest-verifier zero knowledge).** Let the constraints be correct, the witness true, and the masks and pads uniform. Outside a public event of probability at most $42/|K|$, the verifier's view can be simulated perfectly from $(x,\mathsf{Tab})$, for any given values of the opened seeded columns.

*Proof.* The event is that $\Sigma=0$, the minor of Lemma 6 is zero, or $rr'=0$. These contribute 11, 29 and 2.

Fix the challenges. Then $a'$ is $r_8^{15}r_9^{16}P$ plus a function of the witness, and $s$ is $\mu$ plus such a function. Each padded element is its pad plus a function of the witness, $P$ and $\mu$. So the map $(P,\mu,\text{pads})\mapsto(a',s,\text{elements})$ is a bijection, and these values are uniform and independent of $\delta$. They fix the data rows, the weights and a true $v$. Lemma 6 then gives the distribution of steps 14 and 15 and of the top of $y$. The top of $U$ is uniform because the top of $`f_{\mathrm{m}}`$ is.

The columns remain. Fix all the tops and the $t_s$ opened seeded columns. Since 64 values determine a polynomial of degree below 64, a row's other $t_p$ seeded values map bijectively to its values at the $t_p$ opened plain points. So the opened plain columns are uniform, and they fix the rest of $U$ and $y$. ∎

The non-interactive proof needs more care, because $h$ is a concrete hash. The digest of $U$ is sent early, and the simulated $U$ depends on which columns will be opened. So the simulator must know $\Omega$ from the start. That is the only challenge it needs to control.

**Lemma 8 (hiding).** Let the constraints be correct, and let $G$ be a programmable random oracle that $R$ does not call. A non-interactive proof of a true statement, made from a fresh seed and refused if $\Sigma=0$, can be simulated with advantage at most

```math
21Q/2^{256}+2\big((n-64)\,\delta_h+\varepsilon_{\mathrm{prg}}\big)+42/|K|.
```

*Proof.* Only the last query is programmed. The simulator first draws its answers for all the nonces tried, and so learns $\Omega$. It then draws the salt, the opened seeds, uniform opened plain columns and dummy leaves, and computes the root. In steps 1–15 it queries $G$, using a uniform top for $U$ and uniform $a'$, $s$ and elements. Finally it picks the top of $y$ uniformly among the solutions of the verifier's equation. Outside the event of Theorem 7 we have $B\ne 0$, so for fixed challenges this is the distribution of that theorem.

Game 1 is the real prover, with the last answers drawn first. It equals the real game unless the last state was queried before, which we call a *hit*. Game 2 replaces the main seed's expansion, and then the unopened seeds' expansions, by uniform strings. It also replaces the $n-64$ unopened leaves by hashes of zero under their hidden salts. A hit can be detected efficiently, so we may bound it in game 2, at the price of counting these replacements twice.

In game 2 and in the simulation, the kept message of step 6 is 256 uniform bits given all that precedes it, and the later queries hold fresh states. So queries 6–15 are new except with probability $10Q/2^{256}$, and a hit has probability at most $11Q/2^{256}$.

To compare game 2 with the simulation, fix $G$. Each message depends only on $\Omega$ and on earlier challenges. So a transcript that is consistent with $G$ has the same probability as it would with its challenges fixed in advance, and outside the event of Theorem 7 both sides give it equal probability. Up to step 5 the two sides agree for all challenges, so $e=0$ is equally likely in both, and both then refuse. The rest of the event depends on challenges after step 6, and has probability at most $42/|K|+10Q/2^{256}$. ∎

Suppose that AES and $h$ have their generic strength. The main seed is expanded to 1,922 blocks, and the birthday term of counter mode is then $2^{-107.2}$. The term $`576\,\delta_h`$ is $`Q\,2^{-118.8}`$, if $Q$ also bounds the calls of $h$. Each counts twice, which gives about $`2^{-106}+Q\,2^{-117.8}`$ per proof. The second term reaches 1 at $Q=2^{117.8}$, 10 bits short of the $2^{128}$ classical queries that profile P1 aims at.

A year of [full blocks](../../conventions.md#working-values) has $2^{28.5}$ proofs, for which the bound is about $`2^{-77.5}+Q\,2^{-89.3}`$, with the provers' own calls counted in $Q$. Wider salts would shrink the second term but not the first.

## G. When the wallet's inputs are replayed

The masking has no slack. A row has 64 random coefficients and the proof opens 64 columns, so any further column of the same matrix gives a linear equation on the top of every row. With 176 columns, an observer interpolates the whole witness. A wallet must never open one commitment in two ways.

That is hard for a wallet that keeps only a long-term seed and relies on a *host*, an untrusted computer, for its storage and its requests. A *request* names a payment and carries a nonce of its own, unrelated to the grinding nonce. The wallet works out the statement and the secret witness, and derives the proof's seed from these, the request's nonce and its long-term seed. The host can replay a request, nonce and all, or send it to a clone. Two attacks show what can go wrong. [The prototype's tests](../../code/short-proofs/keccak-payment-proof/run.out) run both, with and without the defenses below.

**A parameter left out of the seed.** Suppose that a proof's seed depends on the request and some of the parameters, but not on $\gamma$. The same request under another $\gamma$ gives the same matrix and new challenges. Four such proofs open enough columns to recover every cell, and with them the keys.

**A refusal that depends on the witness.** Suppose that the seed depends on the two table columns that hold the inputs' roots, and that the wallet tests only one linear combination of the rows of the table that the host stores, whose coefficients $c$ are public once the proof is out. The host replays the request, after changing half of the columns by vectors orthogonal to $c$. If the wallet's own columns are untouched, the challenges repeat and the check passes. Otherwise $c$ changes, and the wallet refuses. Eight replays locate an input's column among the 256.

### A sketch of the rules

The remedy for the first attack is to make everything that can affect the proof also affect its seed. We sketch rules for that. The wallet derives

```math
\mathsf{ak}=\mathrm{PRF}\big(\text{long-term seed};\ h(\text{code id},\text{all parameters},\text{build hash})\big),
```

and takes $\mathrm{PRF}(\mathsf{ak};\text{request's nonce},x,w)$ as the seed of a proof. The parameters include $\gamma$, $t_s$, $\kappa$, the path length and the table's layout. The *build hash* identifies the prover's program and is never sent, and each build must be deterministic however it is parallelized. The code id alone would not do. Two builds that merely tried grinding nonces in different orders would, on a replayed request, open the same matrix at about 55 new points.

The wallet reads $w$ once, and treats whatever the host stores as a message, not as part of $w$. It checks the ranges and context of $x$, and takes the era, the table's digest and the tree nodes from authenticated data. The nodes must come from its own scan, or from a fetch that hides positions and dummy inputs. It makes up a dummy input's nodes itself, or else a proof that succeeded despite bad nodes would expose the dummy. Finally it checks $R$, and it refuses at a single point, in a time that is independent of the reason.

With an ideal PRF, equal builds, parameters and inputs give the same proof, and any difference gives an independent seed. The bound of Lemma 8 then adds over distinct proofs, and replays and clones show only that a request was repeated. All this supposes that the prover uses the true table, which brings us to the second attack.

### Checking the table

Verifying and tagging the whole table takes the prototype 0.9 ms, nearly three times as long as a warm proof. So the wallet verifies it once and leaves linear authentication tags with the host, as [Shacham and Waters](https://eprint.iacr.org/2008/073) do for remote storage. To stop the host from hiding changes orthogonal to $c$, the wallet blinds $c$ with a secret vector $z$.

View $\mathsf{Tab}$ as a matrix $T\in K^{64\times 256}$. After step 10, the prover needs $c^{\mathsf{T}}T$ for a public $c\in K^{64}$. From $\mathsf{ak}$ the wallet derives $z\in K^{64}$, a vector $\xi=\xi_1\otimes\xi_2$ with $\xi_i\in K^{16}$, and pads $o_1,o_2$ for each table digest. Having verified $T$ against its digest, it stores at the host the tags

```math
\tau=T\xi+o_1,\qquad\eta=z^{\mathsf{T}}T+o_2.
```

An update adds the differences of these expressions, computed from authenticated old and new entries. In a session, the wallet copies the host's $T',\tau',\eta'$ once into private memory, and reads everything from that copy. It computes $u=(c+z)^{\mathsf{T}}T'+\eta'+o_2$, and refuses unless $\langle u,\xi\rangle=\langle c,\tau'+o_1\rangle$.

**Lemma 9 (table check).** Take the sessions under one $\mathsf{ak}$ and an ideal PRF, so that $z$, $\xi_1$, $\xi_2$ and the pads are uniform, and let each digest have one matrix $T$. Over $S$ sessions with any replays, the following hold except with probability $3S/|K|$. Whenever the test passes, $T'=T$ and $u=c^{\mathsf{T}}T$. The outcome of the test is a function of the host's messages, $c$ and the true $T$, $\tau$ and $\eta$.

*Proof.* Give the host all the true tags, the witnesses and the prover's randomness. The pads make these independent of $(z,\xi)$, and the updates are functions of them. Put $D=T'+T$ and $D'=\eta'+\eta$. Then $u=c^{\mathsf{T}}T+(c+z)^{\mathsf{T}}D+D'$, and the test reads

```math
\langle(c+z)^{\mathsf{T}}D+D',\ \xi\rangle=\langle c,\ \tau'+\tau\rangle.
```

View the left side as a polynomial in $(z,\xi_1,\xi_2)$. If $D\ne 0$, its cubic part has the entries of $D$ as coefficients, so it is nonzero for every $c$. If $D=0$ and $D'\ne 0$, its quadratic part is nonzero.

Consider an ideal wallet that refuses in both cases, and tests $\langle c,\tau'+\tau\rangle=0$ when $D=D'=0$. Against it, the host's view and every $c$ are independent of $(z,\xi)$. So in each session, the real test departs from the ideal one with probability at most $3/|K|$. ∎

So a simulator that holds the wallet's tags can predict this test's refusals without the witness, by reading $c$ off its simulated proof and reusing that proof on repeats. The tags do identify the wallet, so its host can link its sessions. They must also be computed afresh for each build and parameter set.

The prototype derives $\mathsf{ak}$ as described earlier and performs this check within every proof. To compute $(c+z)^{\mathsf{T}}T'$ it uses [Winograd](https://doi.org/10.1109/tc.1968.227420)'s inner-product method, which halves the number of multiplications, and the stored $\eta$ has that method's correction term, computed from $T$ only, added to it. As a result, $D'$ additionally absorbs the difference between the correction terms for $T'$ and for $T$. Because this difference is independent of $(z,\xi)$ and vanishes when $D=0$, the lemma remains valid.

[Its seed](../../code/short-proofs/keccak-payment-proof/proof/glue.h) shortens the PRF's input in two steps. First, it stands for $w$ by the digests of all 27 calls, the three secret words with their words $\beta$, and every cell outside the calls, the auxiliary cells included. The rest of $w$ consists of the calls' inputs and of values computed from them, so two witnesses with the same list differ only through a collision of TurboSHAKE128 on 256 bits. Second, it writes the code id, $x$, this list and the two columns that are read as a matrix $M\in K^{16\times 16}$, and computes $`\mathsf{u}=(\mathsf{p}_1^{\mathsf{T}}M\mathsf{q}_1,\ \mathsf{p}_2^{\mathsf{T}}M\mathsf{q}_2)`$. The vectors $`\mathsf{p}_i,\mathsf{q}_i\in K^{16}`$ are derived from $\mathsf{ak}$, apart from $z$ and $\xi$, and are used nowhere else. The seed is $\mathrm{PRF}(\mathsf{ak};\text{request's nonce},\mathsf{u})$. For $M\ne M'$, each half of $\mathsf{u}+\mathsf{u}'$ is a nonzero polynomial of degree 2, so $\mathsf{u}=\mathsf{u}'$ with probability at most $(2/|K|)^2=2^{-254}$. With an ideal PRF, the host's view is independent of these vectors until the first such equality. So over $S$ sessions, however adaptive, two different matrices share a seed with probability at most $S^22^{-255}$, beyond the chance $S^22^{-257}$ that two independent seeds are equal.

## H. The payment's constraints

We state the prototype's predicate $R_0$ below and show that [its 640 constraints](../../code/short-proofs/keccak-payment-proof/proof/relation.h) are correct. A *word* consists of two cells (32 bytes), and the *digest* of a call means its first two output cells. Amounts are 51 bits long.

**Hash calls.** Each input $`l\in\{0,1\}`$ has a *key call*, which takes a secret key $k_l$ and a word $\beta_l$. The input's *note call* hashes the key call's digest, an asset word, a random word $\rho_l$, a value cell and two free cells. Its two *nullifier calls* take as input the note's digest, a *filed word* $\phi_l$, $k_l$, $\rho_l$ and a tag. In the second of them, the tag specifies the era $j-1$. The *leaf call* hashes two entries together with the two words beside them, while each of the seven *node calls* hashes five words. The two *output calls* are laid out like a note call, except that free cells occupy the slot of the key's digest. The *binding call* hashes a secret word and a word $\beta$. The key, note, leaf and binding calls each also hash a fixed tag that names their kind, and output 0 has the note's tag. A nullifier call's output cells 2 and 3 form its *second digest*.

**Remaining cells.** The statement $x$ contains the era $j$, a signed public value $\mathsf{v}$, a cap, a bit $\mathsf{s}$, the native asset's word and the public words that appear below. A value or cap longer than 51 bits is rejected by the verifier, and so is a public cell of condition 5 whose low 32 bits are not zero. It also rejects unless the era, the cap, $\mathsf{s}$, the native asset's word, the trapdoor's fixed digest and the public word that condition 5 names for $l=0$ are those of its own state. Outside the calls there are five witness words: for each input an entry $y_l$ and a word $m_l$, plus a second asset. The auxiliary cells contain *flags*, *selectors*, amounts and carries. The flags of each input are *spent*, *issued*, *side*, *resumed*, *current* and *native*, those of each output are *native* and *copy*, and the payment as a whole has *trapdoor* and *checkpoint*. An input is *read* when it is spent, or when it is input 1 and checkpoint is set. The notes that are *active* are the spent inputs, output 0, and also output 1 when checkpoint is not set. All four notes carry a native amount $N_i$ and a second amount $M_i$, each input carries a filed amount $a_l$ as well, and there is one additional amount $\mathsf{F}$.

**The predicate.** $R_0$ holds if every condition below holds.

1. *Flags.* If checkpoint is set, trapdoor is not, and input 1 is not spent. Output 0 is native, and every native note is active. When $\mathsf{s}=1$, input 0 is spent or trapdoor is set. Each input has three additional bits, holding the products read and not current, resumed and current, and spent and issued.
2. *Leaf.* The leaf holds $y_l$ and $m_l$ on the flagged side. For an input that is not resumed, $y_l$ is the note's digest and $m_l=\phi_l$. For a resumed input, the low 64 bits of $m_l$ are zero, and $y_l$ is the second digest of the first nullifier call when current is set and of the second nullifier call when it is not.
3. *Path.* Each node carries selectors on its first four words. Every selected word equals the digest of the call below it, as does the fifth word when an even number of them are selected.
4. *Root.* Of the 256 column selectors, exactly one is set, and it lies in the half of the table indicated by current. Of 32 rows, an odd number are selected if and only if the input is read. At every selected row, the table's entry in that column equals the last node's digest.
5. *Nullifiers.* For a read input, the tag of the first nullifier call specifies the era $j$, and the low 64 bits of $\phi_l$ consist of $a_l$, twelve zeros and the issued flag. For a read input that is not current, the second output cell of the second nullifier call agrees with a public cell in every bit except its low 32. For an input that is not read, the tag is a dummy tag, and $\phi_l$ equals a public word when $l=0$ and the first public nullifier when $l=1$.
6. *Ownership.* For a spent input, $\beta_l=\beta$. Output $l$'s two free cells contain $\beta$ when copy is set and zero when it is not.
7. *Amounts.* A native active note has the native asset and $M_i=0$, and an active note that is not native has the second asset and $N_i=0$. For an inactive note, $N_i=M_i=0$. An active output's value cell is $N_i+M_i$. An issued input carries the native asset, and its value cell is zero. For a spent input, $N_l+M_l=a_l$ if it is issued. If it is not issued, its value cell equals $N_l+M_l+a_l$.
8. *Balance.* Over the integers, $N_0+N_1=N_2+N_3\pm\mathsf{F}$, where the sign comes from $x$, and $M_0+M_1=M_2+M_3$.
9. *Public words.* When trapdoor is not set, the binding call, input 0's first nullifier call and output 0 have digests equal to their public words, $\mathsf{F}=\mathsf{v}$, and $N_2$ is no less than the cap. When trapdoor is set, the digest of the binding call is the fixed digest of Section A. If neither trapdoor nor checkpoint is set, input 1's first nullifier call and output 1 have digests equal to their public words. If checkpoint is set, those two public words are instead, in order, the digest of output 1 and the second digest of input 1's first nullifier call, and the asset word of output 1 is the first public nullifier. Output 1 carries the dummy tag when checkpoint is set, and a note's tag when it is not.
10. *Bookkeeping.* The carry bits hold the carries of $N_0+N_1$, $N_2+N_3$, $M_0+M_1$, $(N_l\oplus M_l)+a_l$ and $\mathrm{cap}+B$, where $B=N_2-\mathrm{cap}$ modulo $2^{51}$. Auxiliary cells hold copies of the bits that conditions 2 and 5 leave unconstrained.

The selectors, carries and copies do not change the meaning. Conditions 3 and 4 are satisfiable if and only if each digest is one of the five words above it and, for a read input, the last one lies in the indicated half of the table. Condition 10 is always satisfiable.

**What a ledger checks.** Besides refusing a nullifier that it has already recorded, a ledger has these duties.

- $R_0$ lets both inputs be the same note, so the ledger must refuse two equal nullifiers in one payment.
- It must refuse a payment if the top 96 bits of a public cell of condition 5 match those of the second cell of a nullifier recorded in the era before.
- It must itself set the amount and the issued flag in the word that is filed beside each note. An issued note takes its value from there, and any other note has that amount deducted. Beside a payment's first output the amount must be at most the cap. Beside the second, amount and flag must be zero, as condition 2 needs after a checkpoint.
- It must not file the same note twice beside the same word. The two copies would share their nullifiers, so spending one could block the other.
- The public value has either sign and $R_0$ leaves it free, so the ledger must take it from the transaction and check that it is funded.

**Lemma 10 (the constraints are correct).** $\Gamma$ has degree at most 8, its weights are distinct, and $R_0$ holds exactly when all 640 constraints are zero polynomials in the inner variables.

*Proof.* One inner variable $Y$ joins the halves of a word, and the other 32 are the $\xi,\zeta$ of Section A. Four constraints are empty, and the others have four shapes.

*Gated equations* (87, and 70 for the nodes). Here $A$ is a sum of flags or selectors and perhaps 1, so its value is a bit, or the constraint is linear. Once these bits are fixed, the constraint is either void or a linear equation $u_0+u_1Y=0$, which says that $u_0=u_1=0$. An amount enters as $\sum_iX^i\,\mathrm{bit}_i$, which determines its bits and has zeros above them. Reading off the equations for each setting of the flags gives conditions 1 to 3, 5 to 7 and 9, and the three parities of condition 4. In condition 7, a note's second gate is native plus active, which by condition 1 is 1 exactly for an active note that is not native. One of $N_l$ and $M_l$ is always zero, so their sum is $N_l\oplus M_l$. For a spent input that is not issued, the equation sets the value cell to $N_l\oplus M_l\oplus a_l$ plus the word of carries, which is the integer sum.

*One column* (2). By the identity of Section A, at most one column selector is set. The parities of the two halves then say that one is set, and in which half.

*Roots* (64). The gate is a row selector, and the equation compares the last digest with $\sum_iv_i\mathsf{Tab}_{p,i}$, which is the entry in the selected column.

*Carries* (409 links and 4 starts). For bits, $(a+c)(b+c)+c+c'=0$ says that $c'$ is the majority of $a,b,c$, since the left side is $ab+ac+bc+c'$. So a chain of links that starts from $c=0$ fixes the carries of an addition, by induction, and $a+b+c$ is the bit of the sum. Five chains of 51 links do this for the first sums in condition 10. The two balances check an equation $A+B=S$ between numbers whose bits are known forms. Their chains take $c_i=A_i+B_i+S_i$ as the carry, and require $c_0=0$ and $`c_{i+1}=\mathrm{maj}(A_i,B_i,c_i)`$, which makes $S_i$ the bits of the sum. For the native balance, 52 links end in $`c_{52}=0`$. For the second asset, 51 links end in the top bit of $M_0+M_1$. The chain of 51 links for the cap stores its carries, and takes $B_i$ to be the form that makes the bits of the sum those of $N_2$. Its last carry is zero exactly if the cap plus $B$ does not overflow, that is, if $N_2$ is at least the cap.

*Weights and degree.* Call the 53 variables $`\mathsf{a}_0,\ldots,\mathsf{a}_{31},\mathsf{b}_0,\ldots,\mathsf{b}_{19},\mathsf{c}`$. Constraint $n$ has the weight $`\mathsf{a}_{n\bmod 32}\,\mathsf{b}_{\lfloor n/32\rfloor}`$, except that in the block of roots with $\lfloor n/32\rfloor=12$ the second factor is $`\mathsf{b}_{13}\,\mathsf{c}`$. These monomials are distinct. The two tests of one column have degree $6+2$, and every other term has degree at most $1+3$. ∎

The reading-off is checked against the verifier's own list of constraints by [a script](../../code/short-proofs/keccak-payment-proof/predicate.py), which states the wiring and the conditions independently. For all $2^{24}$ settings of the flags and all settings of each node's selectors, it [obtains the same equations](../../code/short-proofs/keccak-payment-proof/predicate.out). It also tests the chains exhaustively on 3-bit amounts, and confirms that each link at 51 bits is a shifted link of the short chain.

## I. Sizes and measurements

A proof in the main set is mostly opened columns.

| Part | Count | Bytes |
| --- | --- | --- |
| Plain columns, with their salts | $45\times 612$ | 27,540 |
| Top of $U$ | $112\times 84$ | 9,408 |
| Merkle paths | $168\times 32$ | 5,376 |
| Padded elements, $a'$ and $s$ | $(163+129)\times 16$ | 4,672 |
| Steps 14 and 15, and the top of $y$ | $(20+112)\times 16$ | 2,112 |
| Column seeds | $19\times 32$ | 608 |
| Salt, root, digests of $U$ and $y$, and nonce | | 132 |
| **Total** | | **49,848** |

A proof in the faster set is 54,724 bytes long. [Proving times](../../code/short-proofs/keccak-payment-proof/times.out) for the [prototype](../../code/short-proofs/keccak-payment-proof/) are given below, in milliseconds on one core of an Intel Xeon 8488C. The figures include the blinded table check. They are for the proof of Section D, before the adjustments that a batch needs (Section E). For the third column, 8 MB of other memory is written before each proof.

| | Warm, best | Warm, median | Caches flushed, median | First proof of a process, median |
| --- | --- | --- | --- | --- |
| Main set | 0.32 | 0.34 | 0.37 | 1.1 |
| Faster set | 0.30 | 0.31 | 0.35 | 1.0 |

Because a wallet proves payments singly, the cold figures are the relevant ones. A first proof needs 1.1 ms, or 0.6 ms if its memory has already been touched. A new process also needs an extra 5.6 ms to initialize, for a total of 6.7 ms, plus another 0.9 ms when it has to verify and tag the table. At that scale network time is equally significant: the upload lasts 4 ms at 100 Mbit per second and 40 ms at 10. The proving times start with the table and its tags already in the wallet's memory. Copying those 267 kB from the host in each session, as Section G asks, takes another 21 ms at 100 Mbit per second.

Two of the prototype's tests bear on the theorems. For soundness, it weakens each of steps 2 to 16 in turn, by drawing the challenge from a small set or opening only three columns, and lets a cheater aim at the weakness. The rates of success are consistent with the counts in Theorem 4. For zero knowledge, it fixes the challenges, $a'$ and $s$ in the faster set, and finds that the rest of the view has rank 3,222 in 3,223 coordinates. The one missing dimension is the verifier's equation. As a control, setting one pad to zero lowers the rank to 3,221.

## Lean

[The Lean development](../../lean/short-proofs/keccak-payment-proof/) proves Lemmas 1 and 3, the two identities of Lemma 2, and that a single hint reaches at most three bits (`chi_hint_equations`, `laurent_sound`, `polar`, `copies_claim`, `one_hint`). Over any finite field, of characteristic 2 where that is needed, it proves the root counts in steps 2–5, 10 and 13 of Theorem 4. For step 1 it has the probability for one set of columns (`syndrome_uniform`), and it evaluates $\varepsilon_1$ and $`\varepsilon_{16}`$ for both parameter sets, to whole bits. It proves Lemma 6 for the layout of Section D (`two_round_rank_layout`, `two_round_view`, `two_round_uniform`), and the abstract steps behind Theorem 7 and Lemma 8.

Lemma 9 is proved as a game, with uniform keys and pads in place of the PRF, against a host that holds all the tags and adapts to each outcome (`table_check_game`). The check without its blinding vector loses the same game (`unblinded_check_fails`).

These statements are separate, and are not composed into the protocol. The rest of steps 1 and 16, step 6, the hashing and the payment's constraints are not modeled. Theorems 4, 5 and 7 and Lemmas 8 and 10 rest on the paper proofs above.
