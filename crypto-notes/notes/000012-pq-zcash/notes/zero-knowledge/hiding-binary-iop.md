# A binary-field proof for BLAKE3 circuits that hides its witness with any hash

A Pedersen commitment hides its contents even from a reader with unlimited computation. That suits a private currency, where anyone can record a proof and study it decades later. Hash-based proofs are usually shown to hide by treating the hash as a random oracle, and programming it. But [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, verifies proofs inside other proofs, and a circuit has to compute a concrete hash. Can a hash-based proof hide its witness with no assumption about the hash at all?

It can, at the price of a good deal of randomness. We start from an *interactive oracle proof* (IOP): the prover encodes its witness as the values of polynomials, commits to them in a Merkle tree, exchanges some algebraic messages with the verifier, and opens a few leaves. The openings, the messages and the digests could each leak.

For the openings and messages, we commit to some random words along with the witness. Suppose that $w_1,w_2$ are secret and the prover encodes $r+w_1Z+w_2Z^2$, with $r$ uniform. Its value at any one point is then uniform, and with 64 random low coefficients the same goes for any 64 points together. Other committed random values serve as one-time pads for the messages. The verifier never needs to learn a pad, since the commitment lets it check a linear claim about all of them at the end.

For the digests, an ordinary salt is not enough, since an arbitrary hash might ignore it. So we mix the salt into the data. A leaf with data $u$ holds $`(s,\,u+Ts)`$, where $s$ is a 512-bit salt and $T$ is a random matrix, sent with the proof. Anyone who sees the leaf can recover $u$. But a digest is only half as long as the salt, and for uniform data it turns out to be almost independent of $u$, whichever fixed function computes it. We call this *coset coding*.

## 0. Results

We build a non-interactive argument for circuits made of BLAKE3 compressions, or *hash calls*, connected by field arithmetic. A *shape* is a choice of its size parameters. Our running example, the *main shape*, proves up to 1,983 calls.

**Hiding.** If the prover's randomness is truly uniform and used once, proofs from two witnesses of one statement are statistically close, for every hash function with 256-bit outputs (Theorem 4). At the main shape, an unbounded distinguisher has advantage at most $2^{-118.7}$ against one attempt at a proof, and $2^{-98.7}$ against $2^{40}$ attempts, counting every retry that the prover is allowed. This remains true when the proof is verified inside another circuit. Each attempt draws 13 MB of this *true randomness*, or 382 kB if the salts are expanded from shorter random strings, which adds $2^{-127}$ per attempt to the advantage (variant (e) of Section 4.5). Our prototype can take the 13 MB, but by default it expands a 256-bit seed, and hiding then rests on a pseudorandom function (Section 4.5). What the statement itself conceals, in nullifiers and note commitments, is still hidden only computationally.

**Zero knowledge.** Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), we let the circuit also accept a hash preimage of a fixed string. Nobody generates this *simulation trapdoor*, since the string is a public constant, but whoever found a preimage could forge proofs. Checking a preimage takes one more call, and if a preimage exists, this gives statistical zero knowledge with a simulator that holds it as advice. Asking instead for two to four distinct inputs with the same hash takes that many calls, and such inputs are sure to exist (Theorem 5). With a preimage of a uniformly random string, we can also extract from a classical attacker who sees simulated proofs, with a random oracle that is never programmed (Theorem 6).

**Soundness.** At the main shape each round has knowledge error at most $2^{-128}$ (Theorem 1). In the random-oracle model, the bound for the whole argument reaches 1 at $2^{127.5}$ classical queries or $2^{62.3}$ quantum queries (Theorem 2). Replacing the oracle by keyed BLAKE3 is an assumption (Section 4.7), and so is extraction through recursion (Theorem 7).

**Cost.** With seeded randomness, the [prototype](../../code/shared/blake3-proof) proves the main shape in 0.18 s on one core. The proof has 89 kB and takes 1,466 calls to verify. A *merge proof*, which does not hide, verifies two proofs of its own shape in a circuit of 2,945 calls. The *final proof*, which is not merged again, can be brought down to 52 kB, against 17.7 kB for Tachyon's (Section 6.1).

A wallet would make one hiding proof for each payment. [The page on this *wallet proof*](../short-proofs/blake3-leaf-proof.md) treats the same IOP with the emphasis on its prototype.

## 1. The primitive

The public parameters are a *registry* of circuits and their shapes. Given a circuit $\mathsf{id}$, a statement $\mathsf x$ and a witness $W$, the prover $\mathsf P$ outputs a proof or aborts. The verifier $\mathsf V$ evaluates the circuit's public matrices at points that the transcript determines, and passes the two results $v_1,v_2$ to a succinct verifier $\mathsf V'$. Only $\mathsf V'$ runs inside a circuit. We consider four properties.

- *Knowledge soundness.* If an attacker outputs $(\mathsf{id},\mathsf x)$ with an accepted proof, an extractor $\mathsf E$ finds a witness from the log of its oracle queries, without rewinding.
- *Witness indistinguishability.* An unbounded attacker repeatedly and adaptively picks a statement with two valid witnesses $W_0,W_1$, receives a proof from $W_b$, and cannot guess $b$.
- *Zero knowledge.* An efficient simulator $\mathsf{Sim}$, given the statement, produces nearly the prover's distribution. It may hold advice that is the same for all statements.
- *Simulation extractability.* Knowledge soundness holds even if the attacker can call $\mathsf{Sim}$, for pairs $(\mathsf{id},\mathsf x)$ that were never simulated. The extractor also reads the simulator's public log.

Among Tachyon's goals, we aim at [unlinkable proofs](../../goals.md#r18), [privacy against later readers](../../goals.md#r19), [no trusted setup](../../goals.md#r10) and [proving on a phone](../../goals.md#r29). Of [aggregation by anyone](../../goals.md#r26) we cover merging, but not moving a proof to a newer ledger state, taking a merge apart or attaching it to another transaction.

We state the theorems for [profile P1](../../conventions.md#security-bounds), with round error $2^{-128}$ and 256-bit digests. Profile P2 aims at about $2^{128}$ quantum queries, with round error $2^{-256}$ and 384-bit digests. It needs a wider hash, a larger field and larger blocks, and Section 3.5 carries the theorems over to these.

## 2. What it builds on

The skeleton is that of Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329), and of [Setty](https://eprint.iacr.org/2026/1656)'s BinarySpartan. Sumchecks reduce the circuit to a linear claim about the witness's bits, here starting with [Gruen](https://eprint.iacr.org/2024/108)'s univariate skip. The *ring switch* of [Diamond and Posen](https://eprint.iacr.org/2024/504) turns that into a claim about whole words; we use the Frobenius form, which they credit to Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster). Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), then proves the claim, here with the out-of-domain samples of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Our masking is of the kind that [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) develop in VEIL. A coset-coded leaf is a [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment, as in Definition 18 of [Unruh](https://eprint.iacr.org/2015/361), who notes that Damgård, Pedersen and Pfitzmann found nearly the same one earlier. Here one matrix serves all the leaves. Section 8 of [unlinkable re-proofs](unlinkable-reproofs.md) compares the lengths of the salts, and gives the other sources of the hiding argument.

Besides hiding, we care about the verifier's hash calls, since recursion has to prove each of them. Putting data in BLAKE3's key input gives a Merkle node three children, and lowers the count at the main shape from 1,818 to 1,466.

## 3. Specification

### 3.1 Fields and code

A 64-bit word is an element of $K=\mathbb F_2[X]/(X^{64}+X^4+X^3+X+1)$, read in a basis $`\beta_0,\dots,\beta_{63}`$, by default $\beta_i=X^i$. Challenges come from $F=K[y]/(y^3+y+1)$, which has degree $e=3$ over $K$ and size $q=2^{192}$. (P2 uses $y^5+y^2+1$ and $q=2^{320}$.) We write $\mathrm{eq}(r,x)=\prod_b(1+r_b+x_b)$, where an integer stands for its bits, and $\widetilde f(r)=\sum_x\mathrm{eq}(r,x)f[x]$ for the multilinear extension of a table $f$.

The code is Reed–Solomon, in the polynomial basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458) (FOCS 2014). Its evaluation points are $w_x=\sum_ix_ib_i$, for a Cantor basis of $K$: $b_0=1$ and $`b_i^2+b_i=b_{i-1}`$. Let $s_0(Z)=Z$ and $`s_{i+1}=s_i^2+s_i`$, so that $s_i$ has degree $2^i$ and $`s_i(w_x)=w_{\lfloor x/2^i\rfloor}`$. For $f\in F^{2^m}$, put

```math
\mathrm{ten}(Z)[p]=\prod_bs_b(Z)^{p_b},\qquad\hat f(Z)=\langle f,\mathrm{ten}(Z)\rangle,\qquad\mathrm{Enc}_n(f)=(\hat f(w_x))_{x<n}.
```

Basis polynomial $p$ has degree exactly $p$ and coefficients in $\mathbb F_2$, so $f\mapsto\hat f$ is a bijection onto the polynomials of degree at most $D=2^m-1$.

### 3.2 Hash, trees and transcript

Let $h_t(k,m)$ be the first 32 bytes of output block $t$ of keyed BLAKE3, with key $k$ and a 64-byte input $m$. This is one call, from 96 bytes to 32, and the three thirds of $(k,m)$ are its *slots*. The *tweak* $`t<2^{58}`$ says where the call belongs. It injectively encodes a shape identifier, the kind of call, a level, a step or height, an index and a squeeze counter. The identifier is an 8-bit hash, checked for clashes within a registry. Applications use kinds of their own.

**Rule T.** For a fixed shape, every tweak with squeeze counter 0 feeds its output into at most one slot of one *parent* tweak, and every slot has at most one child tweak. The parent relation is acyclic, and the shape fixes all lengths.

**Leaves.** A leaf is hashed by a chain. The first call takes 96 bytes, and each later call takes the previous output and 64 more. The verifier fixes the padding to zero.

**Trees.** The protocol commits to one codeword at each *level* $l=0,\dots,J$. Its $n_l=t_l2^{d_l}$ leaves are cut into $t_l$ *strata* of $2^{d_l}$ consecutive leaves. Each stratum has its own tree, and the verifier opens one leaf in each. So a verifying circuit knows in advance at which root each path ends, and $n_l$ need not be a power of two.

Two layers of three-child nodes have nine positions, enough to resolve three index bits $(c_0,c_1,c_2)$ in two calls. The upper and lower child positions are $(c_1,c_0)$ if $c_2=0$; $(c_0,2)$ if $c_2=1$ and $c_1=0$; and $(2,c_0)$ if $c_2=c_1=1$. Position $(2,2)$ has no child tweak: an honest prover puts zero there, and the verifier may leave it unchecked. Leftover index bits take one call each, with one slot unused.

**Transcript.** The state absorbs 64 bytes at a time, as $\mathrm{st}\gets h_t(\mathrm{st},\cdot)$. The stratum roots are a prover message, absorbed two to a call. The proof carries only the resulting state (or a separate chain value that is then absorbed), which the verifier rederives from the opened paths. A round's challenge is $`h_{t,0}(k,m)\,\|\,h_{t,1}(k,m)\,\|\cdots`$, over squeeze counters, all on the same input as the round's last call. Block 0 is also the next state.

The first call absorbs $\mathsf x$ under a key that names the circuit. For a wallet proof, the key is a digest $\mathsf{vk}$ of the expanded circuit and its shape, and $\mathsf{vk}$ takes the place of $\mathsf{id}$ in Section 1. Such a proof is bound only to $(\mathsf{vk},\mathsf x)$, so the network or registry belongs in $\mathsf x$. For a merge proof, the key is a digest of the registry, and $\mathsf{id}$ is the public word $\mathsf x_5$.

### 3.3 The relation

The witness $W$ has $2^{\mathrm{nb}}$ *blocks* of 256 words, and a block holds the trace of one hash call. To commit to it, we arrange it as a matrix. The top $k_0$ bits of a word's index within its block give its row. The block number, followed by the other bits, gives its *position* $`p<2^{m_0}`$, where $m_0=\mathrm{nb}+8-k_0$. Rows from $R$ on are zero.

A shape is *hiding* or *plain*. In a hiding shape, the positions $`p<256`$ are the *zone*, which holds the random words. In a plain shape the zone is empty. The main shape has $\mathrm{nb}=11$, $k_0=6$ and $R=49$, so the zone takes 64 of its 2,048 blocks.

Let $`\mathbf z_{\mathrm{blk}}`$ be the $2^{14}$ bits of a block, or zero for a block in the zone, and let $\circ$ be the entrywise product. Then $W$ is *valid* for $(\mathsf{id},\mathsf x)$ if:

- **(bits)** $`\mathsf A\mathbf z_{\mathrm{blk}}\circ\mathsf B\mathbf z_{\mathrm{blk}}=\mathsf C\mathbf z_{\mathrm{blk}}`$ for every block, where $\mathsf A,\mathsf B,\mathsf C$ are fixed square matrices over $\mathbb F_2$, not all zero;
- **(mul)** $a_l\circ b_l=c_l$ in each *lane* $l=1,\dots,\mathrm{Ln}$, where the tables $a_l,b_l,c_l\in F^{2^{\mathrm{nb}+2}}$ are fixed matrices times $W$;
- **(lin)** $\mathsf L_lW=0$ in $F^{2^{\mathrm{nb}+2}}$, for fixed matrices $`\mathsf L_1,\dots,\mathsf L_{\mathrm{Ln}}`$;
- **(pub)** eight designated words $`W^{\mathrm{pub}}_j`$ equal $\mathsf x_0=1,\mathsf x_1,\dots,\mathsf x_7$.

The (mul) and (lin) constraints are the *glue* between blocks. They and the designated words avoid the zone and the rows from $R$ on. Since (bits) is homogeneous, a block is sure to compute a compression only if glue ties its constant bit to the public 1 (duty B1 of Section 4.9).

A hiding prover also commits to a uniform vector $G\in F^{2^{m_0}}$, as one more row. Each part of the zone has its own job:

| Positions | What the random words of $W$ there hide |
|-|-|
| $\mathcal Q=[0,64)$ | The opened leaves |
| The *mask*, $[64,96)$ | The message of the ring switch (step 7) |
| $`p^*=96`$ | The inner product to which everything is reduced (step 9) |
| $\mathcal P=[97,256)$ | The pads, once $G$ is added to the other rows (step 9) |

A *pad* is an entry $G[p]$ with $p\in\mathcal P$, and each is used once. A hiding shape needs $R\ge16$, salts of $\mathrm{sg}\ge7$ words, $t_0\le64$ openings, and enough pads:

```math
63+2(\mathrm{nb}+8)+(4+2\,\mathrm{Ln})+28+1+2k_0\le159.
```

### 3.4 The protocol

We describe the IOP, writing $\to r$ for a challenge, which is uniform in $F$ unless we say otherwise. A *padded* value is sent as the true value plus a fresh pad. The verifier takes the message to be the sent value plus the pad, and carries the pad as an unknown. So its running claim is a formal expression

```math
c=T+\langle G,\mathbf B\rangle+\langle W,\mathbf A_{\mathrm g}\rangle,
```

whose constant $T$ and weights $`\mathbf B,\mathbf A_{\mathrm g}`$ it computes from the transcript. Plain shapes omit $G$, the pads and everything marked (Z), and take $\lambda_1=\lambda_2=0$.

**Step 0 (commitment).** The prover draws $G$ and the zone of $W$, in rows below $R$, uniformly. It encodes each of those rows and $G$ at length $n_0$, and the *symbol* $u[x]\in K^{R+e}$ lists entry $x$ of all these codewords. (Z) It draws $a\in K^{R+e+\mathrm{sg}-1}$, which defines the matrix $`T_a[i,k]=a_{i+k}`$, and a salt $s_x\in K^{\mathrm{sg}}$ for each $x$. It sends $a$, and replaces each symbol by $`\omega_x=(s_x,\,u[x]+T_as_x)`$, from which the verifier reads $u[x]$.

The prover sends the symbols as an oracle. $\to\rho$. Set $r_b=X^{2^b}/(1+X^{2^b})$ for $`b<6`$, $`r_{6+b}=\rho^{2^b}`$ for $`b<\mathrm{nb}+2`$, and $\mu=\rho^{2^{\mathrm{nb}+2}}$.

#### From all the constraints to one linear claim

The verifier now checks that one combination of the constraints' errors, weighted by $r$ and $\mu$, is zero. Step 1 disposes of six variables at once, and a sumcheck takes the rest.

**Step 1.** Let $`\mathcal D=\{w_0,\dots,w_{63}\}`$, the roots of $s_6$. Index the bit constraints by $`(i,x)\in\mathcal D\times\{0,1\}^{\mathrm{nb}+8}`$, where $i$ and the first eight bits of $x$ name a constraint, and the other bits a block. Let $a_0(Z,x)$ interpolate $\mathsf A\mathbf z$ over $\mathcal D$ with degree at most 63, and likewise $b_0$ and $c_0$. Put

```math
P(Z)=\sum_x\mathrm{eq}(r,x)(a_0b_0+c_0)(Z,x),\qquad\Gamma=\sum_{l\ge1}\mu^l\sum_{x'}\mathrm{eq}(r_{\ge6},x')(a_lb_l+c_l)(x').
```

For a valid witness, $\Gamma=0$ and $P$ vanishes on $\mathcal D$. The prover sends, padded, the 63 coefficients of $\mathsf R=P/s_6$. $\to z$. Set $c=s_6(z)\mathsf R(z)$.

**Step 2.** Let $`\Phi=\sum_{l\ge0}\mu^l(\widetilde a_l\widetilde b_l+\widetilde c_l)`$, where the bit tables are taken at $Z=z$ and the lanes read only $`x_{\ge6}`$. For $b=0,\dots,\mathrm{nb}+7$, the round polynomial is $`h_0+h_1Y+h_2Y^2=\sum_{x''}\mathrm{eq}(r_{>b},x'')\Phi(x_{<b},Y,x'')`$. The prover sends $(h_1,h_2)$, padded. $\to x_b$. Add $(r_b+x_b)h_1+(r_b+x_b^2)h_2$ to $c$. From now on $a_l,b_l,c_l$ are the values of the extensions at $x$, and the claim is $c=\Phi(x)$.

**Step 3 (Z).** The verifier must multiply $a_l$ by $b_l$, and a product of padded values would not be linear in $G$. So the prover takes pads $\dot a_l,\dot b_l$ for $l=0,\dots,\mathrm{Ln}$, and first sends the cross terms $\mathsf m_1=\sum_l\mu^l(a_l\dot b_l+b_l\dot a_l)$ and $\mathsf m_2=\sum_l\mu^l\dot a_l\dot b_l$, padded. $\to\lambda_1$.

**Step 4.** The prover sends $\hat a_l=a_l+\lambda_1\dot a_l$ and $\hat b_l=b_l+\lambda_1\dot b_l$. $\to\alpha$. Add up these equations, with the distinct coefficients $1,\alpha,\dots,\alpha^{3\mathrm{Ln}+3}$. The first three take $1,\alpha,\alpha^2$, and the order of the rest is free:

- (E0) $c+\sum_l\mu^lc_l+\lambda_1\mathsf m_1+\lambda_1^2\mathsf m_2=\sum_l\mu^l\hat a_l\hat b_l$;
- the definitions of $\hat a_0$ and $\hat b_0$, and then of the other $\hat a_l,\hat b_l$;
- $`\widetilde{\mathsf L_lW}(x_{\ge6})=0`$ for each $l$, and $`\sum_j\mathrm{eq}(x_{<3},j)(W^{\mathrm{pub}}_j+\mathsf x_j)=0`$.

Keep the bit terms $c_0+\alpha a_0+\alpha^2b_0$ on the left, and call the other side $c$. The result is $\langle\mathbf M,\bar{\mathbf z}\rangle=c$. Here $`\bar{\mathbf z}=\sum_{\mathrm{blk}}\mathrm{eq}(x_{\ge8},\mathrm{blk})\,\mathbf z_{\mathrm{blk}}`$, and $\mathbf M$ combines the rows of $\alpha\mathsf A+\alpha^2\mathsf B+\mathsf C$, weighted by the Lagrange coefficients of $\mathcal D$ at $z$ times $`\mathrm{eq}(x_{<8},\cdot)`$.

#### From bits to words

That claim is about bits, while the commitment is to words. We split it into 64 *slices*, one for each bit of a word, and tie those to the words by the ring switch.

**Step 5.** Run 14 sumcheck rounds, over the eight variables that name a word and then the six that name a bit. In each, the prover sends the coefficients $(h_0,h_2)$ of the round polynomial, padded. $`\to r'_b`$. Set $c$ to $`h_0+r'_b(c+h_2)+(r'_b)^2h_2`$. The final claim is $v_1\langle\mathbf e,\mathbf s\rangle=c$, where $v_1=\widetilde{\mathbf M}(r')$ and $`\mathbf e_i=\mathrm{eq}(r'_{\ge8},i)`$. With $`\mathbf u=(r'_{<8},x_{\ge8})`$, slice $i$ is a weighted sum of bit $i$ of the words off the zone:

```math
\mathbf s_i=\sum\mathrm{eq}(\mathbf u,(\mathrm{row},p))\,W[\mathrm{row},p]_i.
```

**Step 6 (Z).** Pads cannot hide the slices, because the verifier is about to square them, which is not linear over $F$. We hide them with slices of the mask instead. The *mask weight* of a word in the mask is $`\mathrm{eq}(\mathbf u_{\mathrm{row}},\mathrm{row})\,\mathrm{eq}(\mathbf u_{\mathrm{low}},p-64)`$, where $`\mathbf u_{\mathrm{row}}`$ holds the row coordinates of $\mathbf u$ and $`\mathbf u_{\mathrm{low}}`$ its five lowest position coordinates. Let $\pi_i$ be the sum of bit $i$ of the mask words, under these weights. The prover sends $`\mathsf m_3=\langle\mathbf e,\pi\rangle+W[0,p^*]`$, padded. $\to\lambda_2$. (Any fixed row below $R$ can serve as row 0.)

**Step 7.** The prover sends $\mathbf s'=\mathbf s+\lambda_2\pi$. $\to(\sigma,\sigma')$. Let $\sigma_j=\sigma$ for $`j<32`$ and $\sigma_j=\sigma'$ for $`32\le j<64`$, and let $`y_j=\sum_i\beta_i^{2^{-j}}\mathbf s'_i`$. Let $\mathrm{wt}$ be $\mathrm{eq}(\mathbf u,\cdot)$ off the zone, $\lambda_2$ times the mask weight on the mask, and 0 elsewhere. With $`\mathbf A_{\mathrm{rs}}=\sum_j(\sigma_j\mathrm{wt})^{2^j}`$, entry by entry, add the two equations

```math
v_1\big(\langle\mathbf e,\mathbf s'\rangle+\lambda_2(\mathsf m_3+W[0,p^*])\big)=c,\qquad\sum_j(\sigma_jy_j)^{2^j}=\langle W,\mathbf A_{\mathrm{rs}}\rangle.
```

Collecting terms gives $\langle W,\mathbf A\rangle=T+\langle G,\mathbf B\rangle$. Hiding will depend on where these weights vanish: $\mathbf A$ is zero on $\mathcal Q$ and $\mathcal P$; at $`p^*`$ it is $v_1\lambda_2$ in row 0 and zero in the others; and $\mathbf B$ is zero off $\mathcal P$.

#### From a matrix to one masked vector

**Step 8.** Run $k_0$ padded rounds, as in step 5, over the row variables. Each round *folds* the matrix: under challenge $r$, a pair of rows $u',u''$ becomes $(1+r)u'+ru''$. This leaves single rows $f_W$ and $\mathbf A'$, with $\langle f_W,\mathbf A'\rangle=T+\langle G,\mathbf B\rangle$ for the updated $T$ and $\mathbf B$. The *row weights* are the coefficients of the rows of $W$ in $f_W$.

**Step 9 (Z).** The prover sends $e_0=\langle f_W,\mathbf B\rangle$ and $e_2=\langle G,\mathbf A'\rangle$. $\to\lambda_3$. The claim becomes $\langle f_1,\mathbf A_1\rangle=c$, where

```math
f_1=f_W+\lambda_3G,\qquad\mathbf A_1=\lambda_3\mathbf A'+\mathbf B,\qquad c=e_0+\lambda_3T+\lambda_3^2e_2.
```

In a plain shape these are just $f_W$, $\mathbf A'$ and $T$. The folded symbol $\bar u_0[x]$ is the same combination of the entries of $u[x]$, so for an honest prover $\bar u_0=\mathrm{Enc}(f_1)$.

#### Proving the inner product

The vector $f_1$ is safe to reveal (Theorem 3), so nothing from here on is padded. But it is too long to send, so the prover commits to it as a smaller matrix and folds again, until the vector is short. Each comparison with the previous codeword is one more linear claim, which joins the running one.

**Step 10.** For $l=1,\dots,J$, the prover splits $f_l$ by its low $k_l$ index bits into $2^{k_l}$ rows of length $2^{m_l}$, where $`m_l=m_{l-1}-k_l`$. It sends the oracle $u_l$, whose symbol $u_l[x]$ lists entry $x$ of the rows' encodings at length $n_l$. $\to\zeta$. It sends $y_o=\hat f_l(\zeta)$ and a nonce. The *query round* on level $l-1$ then draws $`g_{l-1}`$ check bits, which must all be zero, a uniform index $x_j$ in each stratum $j=0,1,\dots$ of that level, and $\gamma\in F$. Update

```math
\mathbf A_l\gets\mathbf A_l+\gamma\,\mathrm{ten}(\zeta)+\sum_j\gamma^{j+2}\mathrm{ten}(w_{x_j}),\qquad c\gets c+\gamma y_o+\sum_j\gamma^{j+2}\bar u_{l-1}[x_j].
```

Then $k_l$ unpadded rounds over the low bits fold the rows, giving $`f_{l+1}`$, $`\mathbf A_{l+1}`$ and $\bar u_l$.

**Step 11.** The prover sends $`f_{J+1}`$ and a nonce. A query round on level $J$ updates the claim as in step 10, without the terms for $\zeta$ and with the powers $\gamma^{j+1}$. After $m_J$ more rounds, with challenges $r''$, the verifier accepts if $`\widetilde f_{J+1}(r'')\,\widetilde{\mathbf A}_{J+1}(r'')=c`$ and no sumcheck challenge of steps 10 and 11 is zero. (The last condition lets a verifying circuit divide by them.)

After Fiat–Shamir, the prover finds zero check bits by trying nonces, which is called *grinding*. For $g$ bits it takes the least nonce below $2^{g+8}$ that works.

**The final weight.** The verifier evaluates $`\widetilde{\mathbf A}_{J+1}(r'')`$ term by term, at the point $`r^*`$ made of the sumcheck challenges of steps 8, 10 and 11. The extension of $\mathrm{ten}(Z)$ is $\prod_b(1+r_b+r_bs_b(Z))$ at any point $r$. That of $`\mathbf A_{\mathrm{rs}}`$ is $`\sum_j\sigma_j^{2^j}\prod_b(1+\mathbf u_b^{2^j}+r^*_b)`$, with two corrections for the zone and the mask (Lemma 4c). The pads, the public words and $`p^*`$ give short sums. What remains is a multiple of $v_2$, a linear combination of the glue matrices' extensions at $`(x_{\ge6},r^*)`$.

**The abort rule (Z).** A vector of challenges is *good* if:

- $z\notin\mathcal D$, no sumcheck challenge of steps 10 and 11 is zero, and $\rho,\lambda_1,\lambda_2,\lambda_3,v_1$ are nonzero;
- the mask weights in rows below $R$ span $F$ over $\mathbb F_2$;
- the row weights of the rows below $R$ span $F$ over $K$, and that of row 0 is nonzero.

These tests read only the challenges. An *attempt* aborts if its challenges are not good, or if no nonce works. The prover retries with fresh randomness a fixed number of times and then gives up. It also refuses an invalid $W$ and verifies its own output before release, because a proof of an invalid witness exposes the violated constraint.

### 3.5 Extensions

All the theorems below cover four extensions.

**Partial cube.** The number of blocks in use need not be a power of two. Fix $`n_{\mathrm{fin}}\le2^{m_J}`$, and require the rows at level $l$, including $G$, to vanish from position $`n_{\mathrm{fin}}2^{m_l-m_J}`$ on. Splitting by low bits maps such prefixes to prefixes, so $`f_{J+1}`$ has $`n_{\mathrm{fin}}`$ entries. Blocks past the prefix are zero and satisfy (bits). The prefix must contain the zone and every word that glue reads. Section 4.1 then applies with degree $`D_l=n_{\mathrm{fin}}2^{m_l-m_J}-1`$, and in Theorem 3, $f_1$ is uniform on the prefix.

**Dot-product lane.** A lane may constrain sums of $2^s$ products, for $s\le6$. Its tables are indexed by $(i,x')$ with $`i\in\{0,1\}^s`$, and for each $x'$ it requires the single equation $\sum_io_i(a_lb_l+c_l)(i,x')=0$. The weights $`o_i=\mathrm{eq}((r_{6-s},\dots,r_5),i)`$ are nonzero constants in $K$. These sums replace the lane's errors in $\Gamma$ and in the analysis of $\rho$ in Theorem 1, and in $\Phi$ the lane reads $`x_{\ge6-s}`$. Later steps are unchanged. Likewise, the tables $\mathsf L_lW$ may be indexed by any of the variables $x_b$.

The prototype has one such lane, with $s=3$, besides its $\mathrm{Ln}$ ordinary ones. That takes two more pads, and in Theorem 1 it raises $\mathrm{Ln}+1$ to $\mathrm{Ln}+2$ and $3\mathrm{Ln}+3$ to $3\mathrm{Ln}+5$. In step 4, lane $l$ takes $\alpha^{3l}$, $\alpha^{3l+1}$ and $\alpha^{3l+2}$, the dot-product lane comes last and takes two powers, and the public words take $\alpha^{3\mathrm{Ln}+5}$.

**Structured matrices.** A circuit that repeats one subcircuit has glue matrices $`M_{\mathrm{child}}\otimes I+M_{\mathrm{top}}`$. This changes only how $v_2$ is evaluated: it is $`v_{\mathrm{child}}\,\mathrm{eq}(x_{\mathrm{lo}},r^*_{\mathrm{lo}})+v_{\mathrm{top}}`$, where "lo" marks the coordinates that index the copy. If a verifying circuit takes both values as hints, it accumulates both (Section 4.8).

**Wider formats.** A wider hash needs larger blocks, and a smaller round error needs a larger field. Let a block have $2^w$ words, let $F$ have degree $e$ over $K$, let the zone have $256c$ positions, and let digests have $n$ bits, for $w\in\{8,9,10\}$, $e\in\{3,4,5\}$ and $c\in\{1,2\}$. A call has a tweak, two or more slots of $n$ bits, and possibly further input bits that no digest feeds. Chains and trees may use any fixed layout that obeys Rule T and gives each leaf index a path of its own. The protocol changes only in its counts.

- In Sections 3.3 and 3.4, replace 8 by $w$ and $\mathrm{nb}+2$ by $\mathrm{nb}+w-6$. A block has $2^{w+6}$ bits, and step 5 has $w+6$ rounds. There may be 16 public words, read by $x_{<4}$. A digest takes $n/64$ of them, so Section 4.8 needs the 16 when $n>256$.
- The parts of the zone are $[0,64c)$, $[64c,96c)$, $96c$ and $[96c+1,256c)$, and the mask weight reads the lowest $4+c$ position coordinates.
- A hiding shape needs $t_0\le64c$, salts of $\mathrm{sg}\ge n/64+3$ words, and $63+2(\mathrm{nb}+w)+(4+2\,\mathrm{Ln})+2(w+6)+1+2k_0\le160c-1$. It also needs $R\ge16$ (or $R\ge32$ if $e=5$), and $c=2$ if $e>3$.
- The other strings that are sized against a digest grow with it. The seeds of variants (c) and (c') and the ordinary salts of variants (b) and (d) have $n$ bits, and the salts of Rule Z have $n/64+4$ words. In Section 4.6 the string $s$ has $3n$ bits and the inputs of $C_k$ have $2n$, hashed by a short chain if one call cannot hold them.

The results of Section 4 then hold with $q=2^{64e}$, with $2^n$ for $2^{256}$ wherever that counts digests, with $2^{\mathrm{nb}+w-6}$ in the error at $\rho$, and with $`p_{\mathrm{ab}}<2^9/q`$. The exception is Section 4.7, which is about BLAKE3. In Theorem 1, the block size enters only at $\rho$, and the degrees 126 and $2^{31}$ come from the 64-bit word. Lemma 6 and Theorem 2 use only Rule T, the length of a digest and the fact that a challenge's blocks share one input. Theorem 3 needs a pad for each padded value, $t_0$ random low coefficients in each row and the spans of Lemma 7, whose proof treats each case. Theorem 4 then has $\kappa=n_0\,2^{n-64\,\mathrm{sg}}$. P2 is the case $e=5$, $c=2$ and $n=384$. [The registry design](../systems/registry-specification.md) takes $n=392$ in proofs, with $n/64$ rounded up wherever it counts words, and the depth-bounded profile PD has $e=4$.

## 4. Theorems

Lean checks much of this section, in four parts that are not joined into one statement. The [first](../../lean/short-proofs/johnson-correlated-agreement) has Lemmas 1, 3 and 5, the count in Lemma 2, and Lemma 4 up to the first identity of (c). It also models the verifier, with partial cubes and the dot-product lane. The [second](../../lean/short-proofs/blake3-leaf-proof) proves Theorem 1 in that model at $q=2^{192}$, for relations of the prototype's sizes, with one ordinary lane and the dot-product lane, and each shape with a certificate that the kernel checks in place of Fact MCA. The main shape and the merge shapes of Section 6.1 have one. The theorem concludes that a valid witness exists, and leaves the efficient extractor and the formulas for the final weight to the paper proof. This part also has Lemmas 6 and 10, and the classical probability bound and deterministic core of Theorem 2. The [third](../../lean/zero-knowledge/statistical-unlinkability) has Lemmas 8 and 9, and Theorems 3 and 4 in an abstract model of the view. It assumes completeness, the vanishing stated in step 7, and a prover whose messages encode that view. There Theorem 4 is the bound on the advantage over many attempts, for a deterministic classical attacker. The [fourth](../../lean/zero-knowledge/unlinkable-reproofs) defines steps 0 to 9 and the openings, for $e=3$ and blocks of 256 words, in the notation of Appendix F of [unlinkable re-proofs](unlinkable-reproofs.md). It proves completeness, that vanishing, the first claim of Theorem 3 and the bound on the advantage in Theorem 4.

### 4.1 Coding lemmas

A cheating prover's oracle need not be a codeword, so we reason about all the codewords that are close to it. If "close" means agreeing on a fraction of positions just above the square root of the rate, there are few of them. This is the *Johnson regime*.

Fix a level, with length $n$ and degree $1\le D\le n-2$, and put $\bar\rho=D/n$. Choose an integer $M\ge3$ for which the *threshold* $`A=\lceil n\sqrt{\bar\rho}\,(1+1/(2M))\rceil`$ is at most $n$. Then $A>D$. For $u\in(F^s)^n$, the *list* $\Lambda(u)$ is the set of $s$-tuples of messages whose encodings all agree with $u$ on a common set of at least $A$ positions.

**Lemma 1 (Johnson bound).** $|\Lambda(u)|\le L:=\lfloor n(A-D)/(A^2-nD)\rfloor$.

*Proof.* Distinct tuples differ in some row, so their agreement sets share at most $D$ points. Shrink each of the $N$ sets to size $A$, and let $d_x$ count those that contain $x$. Then $\sum d_x=NA$ and $(NA)^2/n\le\sum d_x^2\le NA+N(N-1)D$, so $N(A^2-nD)\le n(A-D)$. ∎

We also need that folding rarely brings a new codeword close: wherever a random combination of two rows matches a codeword, each row should match one. This is *mutual correlated agreement*.

**Fact MCA.** For $f,g\in F^n$, fewer than $B:=\frac83n(M+\frac12)^3/\bar\rho$ values $z$ are exceptions to the following. If a polynomial of degree at most $D$ agrees with $f+zg$ on a set $S$ of size at least $A$, then $f$ and $g$ each agree with such a polynomial on all of $S$.

This is Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), with $\eta_0=\sqrt{\bar\rho}/(2M)$, and holds for any field and evaluation set. It is also part 2 of the theorem in our [short proof of mutual correlated agreement](../short-proofs/johnson-correlated-agreement.md). Folding many rows at once costs almost nothing more, as [Jo](https://eprint.iacr.org/2026/891) shows in greater generality.

**Lemma 2 (interleaving).** For $u,v\in(F^s)^n$, call $z$ *bad* if, on some set $S$ of size at least $A$, every row of $u+zv$ agrees with a codeword but some row of $u$ or $v$ does not. At most $B'=Bq/(q-1)$ values are bad.

*Proof.* For each bad $z$ fix such a set $S_z$. The vectors $a\in F^s$ for which $a\cdot u$ and $a\cdot v$ both agree with codewords on $S_z$ form a proper subspace $V_z$. A uniform $a$ misses $V_z$ with probability at least $1-1/q$, so some $a$ misses it for that fraction of the bad $z$. For those $z$, the row $`a\cdot u+z\,a\cdot v`$ agrees with a codeword on $S_z$, though $a\notin V_z$. So they are all exceptions in Fact MCA for the one pair $(a\cdot u,a\cdot v)$. ∎

Thus if $z$ is not bad, each element of $\Lambda(u+zv)$ is $f+zg$ for a pair $(f,g)\in\Lambda(u,v)$, its *parent*, which we find by interpolating the rows of $u$ and $v$ on its agreement set. A fold is the case $u=u'$, $v=u'+u''$, and a row carried along unchanged has $v=0$.

**Lemma 3 (stratified queries).** Cut the domain into $t$ equal strata, and draw $x_j$ uniformly from stratum $j$. If $|S|\le A-1$, then all the $x_j$ lie in $S$ with probability at most $((A-1)/n)^t$.

*Proof.* The probability is the product of the densities of $S$ in the strata, which is at most the $t$-th power of their mean. ∎

At level 0 of the main shape, $n=48\cdot2^{12}$, $D=2^{13}-1$ and $A=40{,}135$, so $L=15{,}619$. Each of the 48 queries is worth 2.29 bits, and 18 bits of grinding bring the total to 128.

The ring switch rests on the fact that squaring is additive and fixes bits. Squaring a slice therefore squares its weights and leaves the witness alone, and each power $2^j$ gives a new linear claim about the words. Together the 64 claims determine the 64 slices.

**Lemma 4 (Frobenius ring switch).** For $\mathbf s\in F^{64}$, let $y_j=\sum_i\beta_i^{2^{-j}}\mathbf s_i$.

- (a) If $`\mathbf s_i=\sum_x\mathrm{wt}(x)W(x)_i`$ for all $i$, then $`(\sigma y_j)^{2^j}=\sum_x(\sigma\,\mathrm{wt}(x))^{2^j}W(x)`$.
- (b) The map $`\mathbf s\mapsto(y_j)_{j<64}`$ is injective.
- (c) For a bit string $x$, $\mathrm{eq}(\mathbf u,x)^{2^j}=\mathrm{eq}(\mathbf u^{2^j},x)$. So this table's extension at $`r^*`$ is $`\prod_b(1+\mathbf u_b^{2^j}+r^*_b)`$, and restricting the table to a subcube changes only the factors of the fixed coordinates.

*Proof.* (a) The left side is $`\sum_x(\sigma\,\mathrm{wt}(x))^{2^j}\sum_i\beta_iW(x)_i`$. (b) On $K$, the power $2^{-j}$ is the power $2^{64-j}$, so the map's matrix is the Moore matrix $(\beta_i^{2^j})$ with its rows permuted. A left kernel vector would give a nonzero additive polynomial of degree at most $2^{63}$ that vanishes on the $\beta_i$, and so on all $2^{64}$ elements of $K$. (c) Check each factor. ∎

**Lemma 5 (round identities).** Let $g=g_0+g_1Y+g_2Y^2$ be the true round polynomial, and $h=h_0+h_1Y+h_2Y^2$ the one that the verifier completes from two sent coefficients and its claim $c$.

- (a) We have $(1+r)g(0)+rg(1)=g_0+r(g_1+g_2)$. If $h_0=c+r(h_1+h_2)$, then $h(x)=c+(r+x)h_1+(r+x^2)h_2$, and $c\ne(1+r)g(0)+rg(1)$ implies $h\ne g$.
- (b) We have $g(0)+g(1)=g_1+g_2$. If $h_1=c+h_2$, then $h(r)=h_0+r(c+h_2)+r^2h_2$, and $c\ne g(0)+g(1)$ implies $h\ne g$.
- (c) $\langle f+\lambda G,\lambda\mathbf A+\mathbf B\rangle=\langle f,\mathbf B\rangle+\lambda(\langle f,\mathbf A\rangle+\langle G,\mathbf B\rangle)+\lambda^2\langle G,\mathbf A\rangle$.

*Proof.* Expand. ∎

### 4.2 Round-by-round knowledge soundness

Under Fiat–Shamir, a prover can retry any one round as often as it likes, so we need a bound for each round. An IOP has *round-by-round knowledge errors* $(\varepsilon_i)$ if, for each transcript prefix $\mathrm{tr}$ that ends in the $i$-th prover message, there is a set $`\mathrm{Bad}_i(\mathrm{tr})`$ of challenges of density at most $\varepsilon_i$, with this property: a deterministic extractor $\mathsf E$ finds a valid witness from every accepted transcript, with its oracles, whose challenges avoid these sets. The extractor sees the whole transcript, so it can correct erasures instead of decoding lists, as in [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753).

**Theorem 1 (round errors).** Choose a threshold $A_l$ for each level as in Section 4.1, giving $L_l$ and $`B'_l`$, and put $`L_{J+1}=1`$. The IOP has the following round-by-round knowledge errors, with an extractor that runs in quasi-linear time.

| Challenge | Error |
|-|-|
| $\rho$ | $(\mathrm{Ln}+1)2^{\mathrm{nb}+2}L_0/q$ |
| $z$ | $126L_0/q$ |
| Each round of steps 2, 3 and 5 | $2L_0/q$ |
| $\alpha$ | $(3\mathrm{Ln}+3)L_0/q$ |
| $\lambda_2$ | $L_0/q$ |
| $(\sigma,\sigma')$ | $2^{31}L_0/q$ |
| Each fold at level $l$, and $\lambda_3$ with $l=0$ | $`(B'_l+2L_l)/q`$ |
| $\zeta$ at level $l$ | $`\binom{L_l}{2}2^{m_{l-1}}/q`$ |
| The query round on level $l$ | $`2^{-g_l}\big[((A_l-1)/n_l)^{t_l}+(t_l+1)L_{l+1}/q\big]`$ |
| Each of the last $m_J$ rounds | $2/q$ |

*Proof.* After each challenge we name a set of *candidates*, the messages that the prover might have in mind, and say which of them are *live*: roughly, those for which the running claim is true. A challenge is bad if some candidate is live after it without having a live parent before it. Acceptance means that $`f_{J+1}`$ is live at the end. So if no challenge is bad, a chain of live parents leads back to the start, where live means valid. The extractor follows this chain, since a parent is either the candidate itself or is found by interpolation (Lemma 2).

*Steps 0 to 7.* The candidates are the pairs $(W,G)\in\Lambda(u)$, with $u$ read as $R$ rows over $K$, $2^{k_0}-R$ zero rows and one row over $F$. This list is fixed before $\rho$. Each row of $W$ interpolates more than $D$ values in $K$ at points in $K$, so its entries are words, and the zero rows are zero. Each candidate is its own parent, and it determines the pads, and hence the messages. So it suffices to count the challenges that revive one dead candidate, and multiply by $L_0$. Each item below begins with what live means.

- *After $\rho$:* $P(i)+\Gamma=0$ for all $i\in\mathcal D$, and (lin) and (pub) hold. Suppose that (bits) or (mul) fails. The six fixed values give $`\mathrm{eq}(r_{<6},k)=X^k\prod_{b<6}(1+r_b)`$ for $`k<64`$, so they pack 64 one-bit errors into a nonzero multiple of one word, which is zero only if all 64 are. (Errors in $F$ could cancel here, which is why ordinary lanes skip these six variables.) Thus $P(i)$ is the extension at $`r_{\ge6}`$ of a table of packed errors. A nonzero table has a nonzero extension, and $`r_{6+b}=\rho^{2^b}`$ sends its monomials to distinct powers of $\rho$ below $2^{\mathrm{nb}+2}$. The factors $\mu^l$ put the lanes in disjoint ranges above that. So for some $i$, $P(i)+\Gamma$ is a nonzero polynomial in $\rho$ of degree below $(\mathrm{Ln}+1)2^{\mathrm{nb}+2}$.
- *After $z$:* $c=P(z)+\Gamma$, and (lin) and (pub) hold. The polynomial $s_6\mathsf R+P+\Gamma$ has degree at most 126. It equals $P(i)+\Gamma$ on $\mathcal D$, so it is nonzero if the previous equation failed.
- *After $x_b$:* $`c=\sum_{x''}\mathrm{eq}(r_{>b},x'')\Phi(x_{\le b},x'')`$, and the tables $\mathsf L_lW$ and $W^{\mathrm{pub}}+\mathsf x$, partially evaluated at the challenges so far, are zero. Before $x_0$ this sum is $P(z)+\Gamma$, because the weights sum to 1 over the variables that a lane ignores. If the equation failed, Lemma 5a leaves at most two challenges. If a partial table was nonzero, some entry of the next is a nonzero polynomial in $x_b$ of degree at most 1.
- *After $\lambda_1$:* $\delta_0+\lambda_1\delta_1+\lambda_1^2\delta_2=0$, and those tables' extensions vanish at $x$. Here $\delta_0=c+\Phi(x)$, and $\delta_1,\delta_2$ are the errors in $\mathsf m_1,\mathsf m_2$. If $\delta_0\ne0$, there are at most two roots.
- *After $\alpha$:* the sum of the equations holds. Its error is a polynomial in $\alpha$ whose coefficients are their errors. If every $\hat a_l,\hat b_l$ is true, expanding the products shows that (E0) has error $\delta_0+\lambda_1\delta_1+\lambda_1^2\delta_2$. So some coefficient is nonzero.
- *After $`r'_b`$:* $c$ is the remaining sum. Lemma 5b leaves at most two challenges.
- *After $\lambda_2$:* the first equation of step 7 holds for the true $\mathbf s'$. Its error is affine in $\lambda_2$, with the previous error as its constant term.
- *After $(\sigma,\sigma')$:* the sum of the two equations holds. Let $\delta$ be the error of the first, $\Delta_j$ the error in $y_j^{2^j}$, and $\tau=(\sigma')^{2^{32}}$, which is uniform. By Lemma 4a, the sum has error $`\delta+\sum_{j<32}(\sigma^{2^j}\Delta_j+\tau^{2^j}\Delta_{32+j})`$. If $\mathbf s'$ is true, this is the nonzero constant $\delta$. Otherwise some $\Delta_j\ne0$ by Lemma 4b, and fixing the other variable leaves a nonconstant polynomial of degree at most $2^{31}$. (A single challenge would have degree $2^{63}$, and give 115 bits at the main shape instead of 147.)

*Folds.* The candidates are the list of the folded oracle, with $G$ carried along in step 8, and live means that the current inner-product claim holds. A parent and its child share $G$, and so the pads. The bad challenges are those of Lemma 2, and at most two roots for each dead candidate, of which there are at most $L_l$. The roots come from Lemma 5b or, for $\lambda_3$, from Lemma 5c, where the middle coefficient is wrong.

*Changing level.* Before $u_l$ is sent, the candidates are $`\Lambda(\bar u_{l-1})`$. After $\zeta$, they are the elements $f$ of $\Lambda(u_l)$, read as vectors of length $`2^{m_{l-1}}`$. Such an $f$ is live if $`f\in\Lambda(\bar u_{l-1})`$ and $\langle f,\mathbf A_l\rangle=c$, and it is then its own parent. We also call $\zeta$ bad if two candidates have the same $\hat f(\zeta)$, which happens at fewer than $`2^{m_{l-1}}`$ points for each pair.

After the query round, live means that the updated claim holds. If $\zeta$ was bad, we leave this round's set empty, and we never include challenges with nonzero check bits, which are rejected anyway. So at most one candidate $`f^*`$ has the claimed value $y_o$ at $\zeta$. If $`f^*\notin\Lambda(\bar u_{l-1})`$, we call an index vector bad if $`\mathrm{Enc}(f^*)`$ matches $`\bar u_{l-1}`$ at all its indices, and Lemma 3 bounds these. For any other index vector, each dead candidate violates the old claim, the equation at $\zeta$ or a query's equation. Its error is then a nonzero polynomial in $\gamma$ of degree at most $`t_{l-1}+1`$. Step 11 is the same with the single candidate $`f_{J+1}`$, followed by Lemma 5b. ∎

Completeness follows from Lemmas 4a and 5, apart from the aborts, which Lemma 7 bounds.

### 4.3 Compilation with a random oracle

We now model the calls of Section 3.2 as a random oracle. The extractor reads IOP transcripts out of the attacker's queries, by following digests backwards. It fails only if the queries contain a collision or a bad challenge, and we show that one more query rarely changes whether they do. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) showed that such a statement also bounds quantum attackers, through [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle*, which keeps a superposition of query logs.

We bundle the squeeze blocks into one oracle $`H(t,k,m)=(h_{t,0}(k,m),h_{t,1}(k,m),\dots)`$ with a fixed output length, and call block 0 the *digest*. A query to one block costs one query to $H$; for a quantum query, put the other output registers in uniform superposition. Bundling is possible because a challenge's blocks share one input. If each were squeezed from the one before, Lemma 6 below would not apply, since for some values of the earlier blocks the last query completes a bad challenge with large probability.

A *database* $D$ is a finite set of inputs $\xi$, each with an output $D(\xi)$. It is in $\mathrm{Col}$ if two entries have the same tweak and digest. Otherwise, for an input $\xi$ whose tweak is the last call of round $i$, we read the prefix $`\mathrm{tr}_D(\xi)`$ backwards: by Rule T each slot has at most one child tweak, and at most one entry there has the right digest. A leaf with an incomplete chain or path, or with nonzero padding, is read as the zero symbol. If the transcript's chain is incomplete, $`\mathrm{tr}_D(\xi)`$ is undefined. Let $\mathrm{Rb}$ be the set of databases that are in $\mathrm{Col}$ or have an entry with $`\mathrm{tr}_D(\xi)`$ defined and $`D(\xi)\in\mathrm{Bad}_i(\mathrm{tr}_D(\xi))`$, and let $\varepsilon$ be the largest round error of any shape in the registry.

**Lemma 6 (one query).** Adding a new input $\xi$ with a uniform value moves $D$ into $\mathrm{Rb}$ with probability at most $\varepsilon+|D|/2^{256}$, and out of $\mathrm{Rb}$ with probability at most $|D|/2^{256}$.

*Proof.* The new digest can disturb old entries in two ways: it can equal the digest of an entry with the same tweak, or the contents of the parent slot in an entry with the parent tweak. These tweaks differ, so at most $|D|$ digests do either. For any other digest, no collision appears and no old $`\mathrm{tr}_D`$ changes, so each old entry is bad exactly if it was before. Collisions never disappear. Since the parent relation is acyclic, $`\mathrm{tr}_D(\xi)`$ does not depend on the new value, which is therefore bad with probability at most $\varepsilon$. ∎

**Theorem 2 (knowledge soundness).** Before the oracle is drawn, fix a registry whose shapes have disjoint tweaks, and in which the first key and $\mathsf x$ determine the circuit. Let the attacker make $`q_{\mathcal A}`$ queries and the verifier $k_V$ calls. Against classical queries, with $`Q=q_{\mathcal A}+k_V`$, extraction fails with probability at most

```math
Q\varepsilon+Q^2/2^{257}.
```

Against quantum queries, with $`Q=q_{\mathcal A}+2k_V`$, it fails with probability at most

```math
10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256},
```

for an extractor that simulates the compressed oracle and measures its database once, at the end.

*Proof.* Run the attacker and then $\mathsf V$. Suppose that $\mathsf V$ accepts, and that the final database contains its calls and is outside $\mathrm{Rb}$. The verifier's transcript calls form a complete chain, so the prefixes $`\mathrm{tr}_D`$ are defined, and extend one another to a single IOP transcript with the verifier's challenges. Each opened leaf has a complete chain and path at exactly the tweaks of its index, so, there being no collisions, it is the symbol that we read there. The IOP verifier therefore accepts with no bad challenge, and Theorem 1 gives a witness. The key and $\mathsf x$ are read from the chain, so the attacker may choose them adaptively. Grinding is already counted in $\varepsilon$.

Classically, the database is the log of queries, and we sum Lemma 6 over them. For quantum queries we use two results of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). If we repeat the verifier's calls once, the database contains them except with probability $2k_V/2^{256}$ (their Lemma 2.6). And each query adds at most $\sqrt{10p}$ to $\sqrt{\Pr[D\in\mathrm{Rb}]}$, where $p$ bounds both probabilities of Lemma 6 for $`|D|<Q`$ (their Theorem 2.4). ∎

At $\varepsilon=2^{-128}$, the classical bound reaches 1 at $Q=2^{127.5}$, and the quantum bound at $2^{62.3}$. The latter is limited by $\varepsilon$, since its collision term alone would allow $2^{84}$. Reaching $2^{64}$ takes 3.3 more bits in every round. At the main shape, two more queries at level 0 and one more at level 1 give them, for 45 more of the verifier's calls: with $M=1024$ in Section 4.1, every round then has at least 132.9 bits. At P2 the quantum bound reaches 1 a little above $2^{126}$. [The parameter script](../../code/zero-knowledge/hiding-binary-iop/parameters.py) computes these figures.

In Theorem 2 the attacker sees no honest proofs. We can count their provers as part of it, but the extractor then reads their queries, so the witness that it returns may be built from their secrets. Each attempt at the main shape, with true randomness, also adds about [3.0 million calls](../../code/short-proofs/blake3-leaf-proof/bounds.out) to $Q$. With $2^{40}$ attempts the classical figure is unchanged, but the quantum bound [stands at about 1/3](../../code/zero-knowledge/hiding-binary-iop/parameters.out) before the attacker makes a query. For statements that no honest prover was asked to prove, Theorem 5 of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md) keeps the provers' secrets from the extractor, against classical queries. Theorem T1 of [the page on simulating while extracting](../quantum-proofs/closing-atomic-runs.md) does so against quantum queries, and does not count the provers' calls among them.

The theorem idealizes only the proof's own tweaks, while the relation calls the concrete BLAKE3 on other tweaks. That separation is lost when a circuit verifies a proof (Section 4.8). Simulating the compressed oracle makes no calls on the other tweaks, but with plain gates it takes time of order $Q^2$. An assumption on those tweaks that counts time must hold at that time (Section E of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md)).

### 4.4 Perfect zero knowledge for fixed challenges

The zone's randomness consists of bits and words, but it has to hide elements of the larger field $F$. That works when the weights that multiply it span $F$, which is what the abort rule tests. The test almost never fails.

**Lemma 7 (spanning).** Let $V$ be an $\mathbb F_2$-subspace of $F$, let $U=V^\perp$ be its annihilator under the trace form, and let $r$ be uniform. On average, $V\cap rV$ has at most $|V|^2/q$ nonzero elements. So does $(V+rV)^\perp=U\cap r^{-1}U$, with $U$ for $V$, if we count none at $r=0$. For uniform challenges, an attempt in a hiding shape aborts with probability $`p_{\mathrm{ab}}<2^{-184}`$.

*Proof.* For $v'\ne0$, the equation $v=rv'$ holds for one $r$, which gives both averages.

If the weights $`\mathrm{eq}(r_{<b},\cdot)`$ span $V$, then one more variable makes the span $V+r_bV$. By Markov's inequality, each variable is therefore likely to double the dimension, or nearly, until it reaches 192. The value $r_b=0$ leaves $V$ as it is, and we charge it separately, at $1/q$. [Computing this recurrence](../../code/short-proofs/blake3-leaf-proof/span.py), we find that 8, 9 or 10 variables fail to span $F$ with probability below $2^{-63}$, $2^{-188}$ or $2^{-284}$. The mask contains a subcube with $5+\lfloor\log_2R\rfloor\ge9$ variables.

For a proper nonzero $K$-subspace $V$, since $e=3$, the equality $V+rV=V$ forces $r\in K$, which has probability $2^{-128}$. So four row variables fail to span $F$ over $K$ with probability below $2^{-380}$. The row variables outside the two subcubes contribute factors that vanish with probability at most $2k_0/q$. The other tests ask that polynomials in the challenges be nonzero; the largest is $v_1$, a nonzero polynomial of degree below 100. A level has no nonce with probability at most $\exp(-256)$. Since the supply of pads limits the number of rounds, the total is below $2^8/q$.

In the wider formats with $c=2$, the subcube has at least 10 variables, which fail to span a field of 192, 256 or 320 bits with probability [below $2^4/q$](../../code/zero-knowledge/hiding-binary-iop/parameters.py). If $rV\subseteq V$ then $V$ is a vector space over $K(r)$, so a row variable raises the dimension over $K$ unless it lies in a proper subfield of $F$, and $e-1$ such steps suffice. For $e=4$, four variables fail only if two of them lie in the subfield of size $2^{128}$, which has probability at most $6/q$. For $e=5$, five variables fail only if two lie in $K$. The degree of $v_1$ stays below 100, and the larger supply of pads keeps the total below $2^9/q$. ∎

The next theorem is perfect *special honest-verifier zero knowledge*: it treats challenges that are fixed in advance. It lets the verifier see all of $f_1$, which saves us from analyzing steps 10 and 11.

**Theorem 3 (the view for fixed challenges).** In a hiding shape, fix any good vector of challenges, including the $t_0$ indices $x_j$ at level 0. For valid $W$, consider the messages of steps 1 to 9, the whole vector $f_1$ and the opened symbols $u[x_j]$. Their distribution depends only on $\mathsf{id}$, $\mathsf x$ and the challenges. Namely, the messages other than $e_0$, the vector $f_1$ and the first $R$ entries of each $u[x_j]$ are jointly uniform, and they determine $e_0$ and the entries that encode $G$. All later messages and oracles are functions of $f_1$ and the challenges.

*Proof.* We split the randomness and the outputs into stages, so that each stage's output ignores all later randomness, and is a surjective affine function of its own once the earlier randomness is fixed. The outputs are then jointly uniform. In place of $e_2$ we first consider $\varphi=\langle f_W,\mathbf A'\rangle$.

1. *The mask gives $\mathbf s'$.* Entry $i$ is affine in bit $i$ of the mask words, with weights that span $F$ over $\mathbb F_2$.
2. *Column $`p^*`$ of $W$ gives $\varphi$.* Since $\mathbf A'$ vanishes on $\mathcal Q$ and $\mathcal P$, we have $`\varphi=\mathbf A'[p^*]f_W[p^*]`$ plus terms in the witness and the mask. Now $`\mathbf A'[p^*]`$ is $v_1\lambda_2$ times the weight of row 0, so it is nonzero, and $`f_W[p^*]`$ is uniform because the row weights span $F$ over $K$.
3. *The pads give the other messages of steps 1 to 8.* First $\dot a_l,\dot b_l$ give $\hat a_l,\hat b_l$, since $\lambda_1\ne0$. Then each padded value has a pad of its own. The true values depend only on the witness, the mask, column $`p^*`$ and $\dot a_l,\dot b_l$. This holds even in step 8, whose messages sum over all positions, because $\mathbf A$ vanishes on $\mathcal Q$ and $\mathcal P$ in every row.
4. *The columns of $W$ in $\mathcal P$ give $f_1$ on $\mathcal P$,* again because the row weights span $F$ over $K$.
5. *The columns of $W$ in $\mathcal Q$ give the first $R$ entries of the opened symbols.* Positions 0 to 63 are a basis of the polynomials over $K$ of degree below 64, and the $t_0\le64$ points lie in different strata, so they are distinct.
6. *The entries of $G$ off $\mathcal P$ give $f_1$ off $\mathcal P$,* since $\lambda_3\ne0$.

Next, $e_2=(\langle f_1,\mathbf A'\rangle+\varphi)/\lambda_3$, and $\mathbf A'$ depends only on the challenges, so exchanging $\varphi$ for $e_2$ is a bijection. By completeness, $e_0=\langle f_1,\mathbf A_1\rangle+\lambda_3T+\lambda_3^2e_2$, where $T$ is a function of $\mathsf x$, the challenges and the messages. Finally, $\lambda_3\mathrm{Enc}(G)[x_j]$ is $\mathrm{Enc}(f_1)[x_j]$ plus the first $R$ entries of $u[x_j]$ under the row weights. ∎

Stages 2 and 4 show why the zone has its two less obvious parts. The message $e_2$ and the vector $f_1$ reveal $\langle f_W,\mathbf A'\rangle$, and column $`p^*`$ makes that value uniform with no further test on the mask weights. And if $W$ were fixed on $\mathcal P$, then $f_1$ would reveal the pads.

So $f_1$ may be published, as long as level 0 is opened at no more than 64 points in all. That is the hiding half of a *split accumulator* ([Bünz et al.](https://eprint.iacr.org/2020/1618)), in which a prover hands on a long vector instead of finishing its proof. It does not supply a way to merge such vectors.

We will also need a fact about the symbols that are never opened. The basis polynomial at position 0 is the constant 1, so:

```math
(*)\qquad\text{for each single }x\text{, the symbol }u[x]\text{ is uniform on }K^{R+e}.
```

### 4.5 Statistical hiding with any hash

Theorem 3 leaves two things undone. It fixes the challenges in advance, whereas Fiat–Shamir derives them from the prover's own messages and digests. And it says nothing about those digests, which depend on all the unopened symbols, and so on the witness.

The first gap closes because Theorem 3 is exact, and holds for every good vector of challenges.

**Lemma 8 (adaptive challenges).** Let each message $m_i$ be a function of the witness, the prover's randomness and the challenges $`c_1,\dots,c_{i-1}`$, and let $c_i$ be any function of $m_1,\dots,m_i$. Write $c(m)$ for the challenges that a vector $m$ of messages induces. The interaction produces $m$ with the same probability as a prover that is given the fixed challenges $c(m)$. If that probability is independent of the witness whenever $c(m)$ is good, then so is the distribution of the outcome, which is $m$ for good $c(m)$ and an abort otherwise.

*Proof.* For each value of the randomness the two events coincide, by induction on $i$. The abort takes the remaining probability. ∎

The second gap is the reason for coset coding. Take a malicious hash that outputs the first four words after the salt. With an ordinary salted leaf $(s,u)$, the digest is four words of the symbol. With the leaf $`(s,\,u+T_as)`$, it is those words plus four random linear combinations of the salt's eight words, and for almost every $a$ these are jointly uniform. A hash that knew $a$ could subtract $T_as$ again. But the hash is fixed first, and $a$ is drawn afterwards.

For a general hash, picture all possible leaves, colored by their digests in at most $2^{256}$ colors. The leaves that encode $u$ form a coset of the subspace $`\{(s,T_as)\}`$. The data picks the coset and the salt picks a point in it, so the color hides the data if the cosets have nearly the same mix of colors. When $a$ and $u$ are uniform, the coset is a sample of $2^{512}$ leaves, one for each salt, and any two of them are independent. It is an opinion poll with $2^{256}$ times as many respondents as possible answers, and it almost always finds the colors in nearly their true proportions.

**Lemma 9 (coset coding).** Let $\mathcal S=K^{\mathrm{sg}}$ and $\mathcal U=K^{R+e}$, and let $H$ be any function from $\mathcal S\times\mathcal U$ to a finite set $\mathcal Y$. Let $p(d)$ be the probability that $H$ maps a uniform input to $d$, and let $`p(d\mid u,a)=\Pr_s[H(s,\,u+T_as)=d]`$. For uniform $a$ and $u$,

```math
\mathbb E_{a,u}\sum_{d\,:\,p(d)>0}\frac{\big(p(d\mid u,a)-p(d)\big)^2}{p(d)}\le\frac{|\mathcal Y|}{|\mathcal S|}.
```

*Proof.* If $s_k$ is the last nonzero entry of $s$, then entry $i$ of $T_as$ is $`a_{i+k}s_k`$ plus terms in earlier entries of $a$. So $T_as$ is uniform for each $s\ne0$, and two distinct leaves encode the same data with probability at most $1/|\mathcal U|$ over $a$.

The mean of $p(d\mid u,a)$ over $u$ is $p(d)$. The mean of its square is the number of ordered pairs in $H^{-1}(d)$ that encode the same data, divided by $|\mathcal U||\mathcal S|^2$. With $n_d=|H^{-1}(d)|$, averaging over $a$ as well gives at most

```math
\frac{n_d+n_d^2/|\mathcal U|}{|\mathcal U||\mathcal S|^2}=\frac{p(d)}{|\mathcal S|}+p(d)^2.
```

So each $d$ contributes at most $1/|\mathcal S|$. ∎

The proof's first step shows that $(s,v)\mapsto v+T_as$ is a universal hash, which is its part in the Halevi–Micali commitment (Section 2). It adds no random offset, so the lemma also needs uniform data, which is what $`(*)`$ supplies. It does no harm that the symbols depend heavily on one another, because each has its own salt.

The sum in the lemma is the $\chi^2$ divergence, which bounds the Kullback–Leibler divergence $\mathrm{KL}$. We add up $\mathrm{KL}$ over all leaves and attempts, and only then turn it into a statistical distance, which is at most $\sqrt{\mathrm{KL}/2}$ by Pinsker's inequality. So the bound grows with the square root of their number.

**Theorem 4 (witness indistinguishability).** Fix a hiding shape and any function $h$ with 256-bit output blocks. Let each attempt use fresh true randomness, and put

```math
\kappa=n_0\,2^{256-64\,\mathrm{sg}}.
```

For each $(\mathsf{id},\mathsf x)$ there is a distribution $`\mathsf{Sim}_{\mathsf{id},\mathsf x}`$ on proofs and aborts such that, for every valid $W$, one attempt has $`\mathrm{KL}\big(\mathsf P(\mathsf x,W)\,\|\,\mathsf{Sim}_{\mathsf{id},\mathsf x}\big)\le\kappa`$. Let an unbounded attacker, classical or quantum, choose statements and witnesses adaptively for $N$ attempts in all, counting every retry that the prover is allowed. Its advantage against witness indistinguishability is at most $\sqrt{2N\kappa}$. Both bounds hold even if each proof comes with $f_1$ and all the leaf digests of level 0.

*Proof.* Let $H_x$ be the chain that hashes leaf $x$, let $d_x=H_x(\omega_x)$, and let $p_x$ be as in Lemma 9 for $H_x$. We may sample an attempt in an unusual order. First draw $a$, $G$ and the zone, which fix the symbols. Then, independently for each $x$, draw the digest $d_x$ from $p_x(\cdot\mid u[x],a)$. Finally draw the leaf $\omega_x$ from its conditional distribution given $(a,u[x],d_x)$.

The *ideal* attempt differs only in drawing $d_x$ from $p_x$. (Where the leaf's conditional distribution is undefined, fix any.) The chain rule gives

```math
\mathrm{KL}(\text{real}\,\|\,\text{ideal})=\sum_x\mathbb E\,\mathrm{KL}\big(p_x(\cdot\mid u[x],a)\,\|\,p_x\big).
```

Each $u[x]$ is uniform and independent of $a$, so Lemma 9 bounds this by $\kappa$. In both attempts, the output is the same function of $a$, the digests, the messages, $f_1$ and the opened leaves.

In the ideal attempt, $a$ and the digests are independent of $G$ and the zone, so we can fix them. Treat $f_1$ as the message after $\lambda_3$, the indices at level 0 as the next challenge, and the opened symbols as the last message. The nonces and later levels are functions of these, so each challenge is now a fixed function of earlier messages. By Theorem 3 and Lemma 8, the outcome's distribution does not depend on $W$. The opened leaves are then drawn using only $`(a,u[x_j],d_{x_j})`$. This defines $`\mathsf{Sim}_{\mathsf{id},\mathsf x}`$.

The divergence adds over adaptive attempts. So with either choice of witnesses, the attacker's view is within $\sqrt{N\kappa/2}$ of the same ideal view. ∎

At the main shape, $n_0=48\cdot2^{12}$ and $\mathrm{sg}=8$, so the advantage is at most $2^{-118.7}$ for one attempt. With $\mathrm{sg}=7$ it would be $2^{-86.7}$. P2 takes $\mathrm{sg}=10$ for its longer digests. If a hardware source (Section 6.1) gives each attempt an output within statistical distance $\delta$ of uniform, given all that came before, the advantage grows by at most $2N\delta$.

We used no property of $h$ and programmed nothing. A bad hash may ruin soundness, or make every attempt abort, but the bound still holds. It also holds for anything that is later computed from the proofs, such as a merge proof that verifies them.

#### Variants

Theorem 4 asks for a salt at every leaf, opened or not. That makes $64n_0$ bytes, with $24\cdot2^{m_0}$ more for $G$ and about 100 kB for the zone: 13 MB at the main shape. There are several ways to save on this randomness, or on the coding.

**(a) A fixed matrix.** One public $a$, drawn uniformly and independently of $h$, can serve all proofs of a shape. At the main shape this saves the 59 words of $a$, which are 472 bytes and seven of the verifier's calls. By Markov's inequality, $\kappa$ grows by a factor of at most $2^{40}$ for all but a $2^{-40}$ fraction of the choices, which gives $2^{-98.7}$ for one attempt and $2^{-78.7}$ for $2^{40}$ attempts. A party who picks among $2^j$ draws multiplies that fraction by at most $2^j$. If $h$ expands $a$ from a constant, the two are not independent, and hiding becomes an assumption on $h$.

**(b) Ordinary salts.** The same proof works without $T_a$, with $`\kappa=c\,n_02^{-256}`$, if the salted digest of a symbol has $\chi^2$ divergence at most $`c\,2^{-256}`$ from uniform, on average over symbols. For a small constant $c$ this is true of almost all functions, and for BLAKE3 it is an assumption. A 256-bit chain value cannot carry enough randomness by itself, so we need one 32-byte salt in the first key slot and another in the last call.

**(c) Seeded randomness.** If each attempt expands a fresh 256-bit seed with a pseudorandom generator, the advantage grows by at most $`2N\,\mathrm{Adv}_{\mathrm{PRG}}`$. The reduction just runs the prover, so it needs no oracle, and covers quantum attackers if the generator resists them. This is the guarantee on any machine that offers only a generator's output.

The prototype's default is **variant (c')**. It derives the generator's key by a chain of calls to $h$ over the seed, the circuit's key, the statement and the witness's inputs, and expands it in whole 64-byte output blocks. Hiding then rests on this cascade being a pseudorandom function (PRF) for $N$ keys at once. At $N=2^{40}$, a generic quantum search for any one of the keys takes about $2^{108}$ queries.

**(d) A programmed oracle.** [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) get zero knowledge from salted leaves by programming a random oracle, and the same holds here. Let the proof's calls be a random oracle, and let each leaf of level 0 be $(s_x,u[x])$, with a uniform 32-byte salt in the key slot of its first call. Let a classical attacker see $N$ attempts, and let $Q_t$ count the calls of all parties. Then an efficient simulator, with no trapdoor, is within $NQ_t/2^{256}$ of a prover that holds valid witnesses.

*Proof.* The simulator draws every leaf digest $d_x$ uniformly, and hashes the trees and the transcript as the prover does. It sends uniform messages in steps 1 to 9, draws $f_1$ uniformly subject to $\langle f_1,\mathbf A_1\rangle=c$, and runs steps 10 and 11 on it. For each opened leaf, it completes the symbol as in Theorem 3, draws a salt, and programs the last call of the chain to output $d_x$. It aborts when the prover's tests fail.

For good challenges, $\mathbf A_1$ is nonzero at $`p^*`$. So in Theorem 3 the message $e_0$ is uniform too, and $f_1$ is uniform subject to that one equation. Each message then has the same distribution, given the earlier ones, whatever the later challenges are, and by Lemma 8 the simulator's messages have the distribution of a prover whose digests are uniform and independent of its symbols. Call it a *hit* if the input of a call in an attempt's leaf chains is also queried outside that chain, before the attempt or, for an unopened leaf, after it. Until there is a hit, the real digests are fresh outputs of the oracle, and the two games agree. A query's tweak names one call in the leaf chains of each attempt. The key of that call is a salt or an earlier output of the chain, which is uniform and is used nowhere else. So each query hits each attempt with probability at most $2^{-256}$. ∎

At the main shape this takes 6.6 MB of randomness, and [saves](../../code/zero-knowledge/hiding-binary-iop/wallet.out) 7 of the verifier's calls and a sixth of the proving time. But the circuit of a merge proof computes the calls that the simulator programs.

**(e) Recycled randomness.** A proof is much shorter than the randomness behind it, so it cannot reveal much of that randomness. Let $V$ be any function of the randomness with at most $2^\ell$ values. Replace the randomness by $T'r+b$, where $r$ is a fresh string of $|r|$ bits, $b$ is uniform, and $T'$ is a random matrix of the same form as $T_a$. The results for different $r$ are pairwise independent. So if a value of $V$ had probability $p$, its new probability has mean $p$ and variance at most $p/2^{|r|}$. By Cauchy–Schwarz, the two distributions are within $2^{(\ell-|r|)/2-1}$, on average over $(T',b)$. This needs $V$ to be fixed independently of $(T',b)$.

Taking $V$ to be the whole proof and $|r|=\ell+256$, we need only 91 kB of fresh randomness per attempt, or more if $f_1$ is published. The pair $(T',b)$ is a secret of 26 MB, which can be reused until it leaks. To see this, change the attempts to true randomness in order. When we change one, the earlier ones no longer depend on the pair, and so neither does the attacker's choice of statement and witness. The later ones are computed from the pair and the view so far. So each attempt adds $2^{-129}$ to the distance, and a leak does not hurt earlier proofs.

We can also do without a long-term secret, by recycling the salts within one attempt. Fix $a$, $G$ and the zone, and so the symbols. Cut the leaves into subtrees, and expand the salts of each subtree from its own $r$, with one pair $(T',b)$ for the attempt. Let $V_x$ be what the subtree of leaf $x$ shows when $x$ is opened: its salt and the siblings on its path, which determine the subtree's root. The rest of the attempt sees that root, and then opens at most one leaf of the subtree, since a stratum is opened once. So changing one subtree moves the proof by at most the sum of the distances of its $V_x$. Given the pair, the subtrees are independent, and we change them one at a time. With $|r|=\ell+256+2\log_2n_0$, the sum over all $n_0$ leaves is at most $2^{-129}$, on average over the pair.

Apply this first to subtrees of 64 leaves, where $\ell=512+8\cdot256$. Then apply it to strata, where $\ell=512+16\cdot256$ at the main shape, with a second pair that expands the 64 strings $r$ of the first stage. The hybrids go the other way: with the first pair fixed, the strata's step makes those strings independent, and then the subtrees' step does so for the salts. An attempt then [draws 382 kB](../../code/zero-knowledge/hiding-binary-iop/parameters.py) of true randomness, of which $G$ and the zone take 297 kB, and it is within $2^{-128}$ of an attempt with independent salts. This covers the proof and $f_1$, but not the full list of leaf digests.

Computed directly, these two expansions take $8\cdot10^7$ products in $K$, as many as the coset coding itself. Expanding all the randomness from a secret pair takes $1.8\cdot10^{10}$, and so calls for fast polynomial multiplication.

### 4.6 Zero knowledge and simulation extractability without programming

Witness indistinguishability says nothing about a statement that has only one witness. The simulation trapdoor gives every statement another.

We wrap the application's relation in a relation $\mathcal R'$. Its circuit computes an *inner statement* $\mathsf x'$ from the application's *inner witness*. It also takes a bit $\beta$ and a 768-bit string $s$, and requires

```math
(1+\beta)(\mathsf x+\mathsf x')=0,\qquad\beta\,(h_{t^*}(s)+\tau)=0.
```

So either $\mathsf x$ is the inner statement, or $s$ is a preimage of $\tau$. Here $`t^*`$ is a reserved application tweak, and we take $\tau=0$. Neither constant may be derived through $h$, since nobody must know a preimage. The circuit must use $\mathsf x$ only in this comparison, and we need some inner witness $W^\circ$ to exist, such as a dummy transaction on an invented tree.

We cannot prove that 0 has a preimage, but collisions are sure to exist. In *variant* $C_k$, setting $\beta=1$ requires $k$ distinct 64-byte inputs with the same hash under $`t^*`$ and a constant key, which takes $k$ calls. For each pair $s,s'$ of them, the prover shows that $s\ne s'$ by a vector $v$ with $\beta(\langle s+s',v\rangle+1)=0$. [Barak and Pass](https://doi.org/10.1007/978-3-540-24638-1_7) (TCC 2004) use collisions of a keyless hash as a trapdoor in this way.

Whoever found a trapdoor could prove every statement, so we compare the generic cost of finding one with what P1 aims at. The quantum costs of collisions are those of [Liu and Zhandry](https://eprint.iacr.org/2018/1096).

| | Classical queries | Quantum queries |
|-|-|-|
| P1's target | $2^{128}$ | About $2^{64}$ |
| $C_2$ | $2^{128}$ | $2^{85}$ |
| $C_4$ | $2^{192}$ | $2^{119.5}$ |
| A preimage | $2^{256}$ | $2^{128}$ |

**Theorem 5 (zero knowledge).** In the setting of Theorem 4, suppose that $\tau$ has a preimage $s$. Let $\mathsf{Sim}(\mathsf x)$ run the prover for $\mathcal R'$ with $\beta=1$, $s$ and $W^\circ$. This is a non-uniform simulator of polynomial size, and over $N$ attempts it is within statistical distance $\sqrt{2N\kappa}$ of a prover that holds valid witnesses. For $C_k$ the same holds for every $h$, with colliding inputs in place of $s$. An extractor for $\mathcal R'$ returns an inner witness for $\mathsf x$ or a trapdoor.

*Proof.* Prover and simulator both hold valid witnesses for $\mathcal R'$, so Theorem 4 applies. Colliding inputs exist by the pigeonhole principle. The last claim is the two cases of $\beta$. ∎

The simulator holds the trapdoor as advice, while soundness is against attackers who do not. A larger security proof has to keep the two apart. It may use the advice in hybrids whose other steps hold against non-uniform attackers, as we can assume for a PRF or a KEM. But a step that extracts from an attacker who has seen simulated proofs must know that they did not give the trapdoor away.

For that we change the model, and let $\tau$ be a uniform reference string, for which a constant is a heuristic substitute. The simulator's setup draws a uniform $s$ and sets $`\tau=h_{t^*}(s)`$, which is indistinguishable from uniform if $h$ is a PRF. Now $\tau$ has a great many preimages, and by Theorem 4 the proofs do not show which one the simulator holds. So an attacker who uses a preimage has almost surely found a second one.

**Theorem 6 (simulation extractability).** With this setup, let $`h_{t^*}`$ be a concrete function, and let the proof's own tweaks be a random oracle as in Theorem 2, observed and never programmed. Let the simulator use true randomness, with each salt inside the first call of its leaf. Let a time-bounded classical attacker cause $N$ attempts by the simulator, and let $Q_t$ count the calls of all parties. The probability that it outputs an accepted proof for a pair $(\mathsf{id},\mathsf x)$ that was never simulated, and the extractor finds no inner witness, is at most

```math
Q_t\varepsilon+\frac{Q_t^2}{2^{256}}+Np_{\mathrm{ab}}+\mathrm{Adv}_{\mathrm{SPR}}+\sqrt{N\kappa/2}+2^{-255}.
```

Here $`\mathrm{Adv}_{\mathrm{SPR}}`$ is the probability that a reduction, given $s$ and running this game, finds $`s^*\ne s`$ with $`h_{t^*}(s^*)=h_{t^*}(s)`$. Variant (c) adds $`N\,\mathrm{Adv}_{\mathrm{PRG}}`$, and variant (e) is not covered.

*Proof.* No attempt aborts, except with probability $`Np_{\mathrm{ab}}`$. Give the attacker $f_1$ and all the digests $d_x$ of each simulated proof. Call the chains of the simulator's unopened level-0 leaves *hidden*, and let the *public log* $`D_{\mathrm p}`$ hold all other calls. It can be computed from the attacker's view and the oracle, and the extractor is that of Theorem 2, run on $`D_{\mathrm p}`$.

We exclude two kinds of event. One is that a new digest disturbs an old entry, as in Lemma 6. The other is a *hit*, in which a call repeats a hidden input, or one of the simulator's level-0 leaf calls repeats an earlier input. Until there is a hit, each of those leaf calls contains a fresh salt or a fresh oracle output, and in a hidden chain these are used nowhere else. So each unordered pair of calls causes each kind of event with probability at most $2^{-256}$, for a total of $Q_t^2/2^{256}$.

Without these events, whatever the attacker adds to $`D_{\mathrm p}`$ has a fresh output. A prefix $`\mathrm{tr}_{D_{\mathrm p}}`$ never changes once it is defined, since a simulated proof enters the log all at once, children before parents. And a chain that ends in one of the simulator's transcript calls starts with a simulated statement. So every transcript call of a proof for a new statement was a fresh call by the attacker or the verifier, and was bad with probability at most $\varepsilon$. If none was bad, the argument of Theorem 2 extracts a witness for $\mathcal R'$.

Suppose that this witness uses a trapdoor $`s^*`$. If $`s^*\ne s`$, we have a second preimage. To bound the case $`s^*=s`$, fix the oracle. The attacker and extractor then compute $`s^*`$ from $\tau$ and the augmented proofs, and by Theorem 4 these proofs are within $\sqrt{N\kappa/2}$ of ones that are independent of $s$, given $\tau$. The probability that $\tau$ has fewer than $2^{256}$ preimages is at most $2^{-256}$, and otherwise a guess at $s$ succeeds with probability at most $2^{-256}$. ∎

The theorem speaks only of new statements, and the proofs themselves are malleable: anyone who is given $f_1$ can choose another nonce after level 0 has been opened, and redo the rest. So a transaction's identifier must not depend on the bytes of its proof. And since the extractor observes the oracle, the theorem does not extend to merge proofs, where extraction is an assumption (Section 4.8).

**A sketch for quantum attackers.** A reduction may program the oracle in its hybrids, even though $\mathsf{Sim}$ does not. We expect three steps to give a quantum form of Theorem 6.

1. Reprogram the simulator's level-0 leaf calls, in chain order. Each input has at least 256 fresh bits, so with $c$ calls per leaf, Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) charges about $Nn_0c\sqrt{Q_t/2^{256}}$. That is about $N2^{-75}$ at $Q_t=2^{64}$.
2. Undo the programming on unopened leaves, at a cost of $O(Q_t\sqrt{N/2^{256}})$ by the one-way-to-hiding lemma of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). The digests are now uniform, and Theorem 3 simulates without $s$.
3. Run the compressed oracle, with the opened chains in a classical table beside it, and count challenges as bad only for statements not yet simulated. This should give the bound of Theorem 2 at $Q_t$ queries, and an extracted trapdoor inverts $`h_{t^*}`$.

Theorem T1 of [the page on simulating while extracting](../quantum-proofs/closing-atomic-runs.md) proves a result of this kind for the same IOP, under its own layout of tweaks and hypotheses. Its Corollary (i) extracts from a quantum attacker beside the simulator of Theorem 5, with no reference string, by a reduction that programs.

### 4.7 What we assume of BLAKE3

BLAKE3's compression function is built from a block cipher $E$, and $h_t(k,m)$ is the XOR of the two halves of $`E_m(k\,\|\,\mathrm{IV}\,\|\,t\,\|\,\text{length}\,\|\,\text{flags})`$. For soundness we assume that these calls act as a random oracle, although their keys are public and may be chosen by the attacker. [The page on hash modes](../systems/hash-modes.md) relates this assumption to the published analyses of BLAKE2 and BLAKE3.

In particular, a child or data in the key slot lets the attacker choose the chaining value. So the binding of our trees needs *free-start* collision resistance of the compression function, with its counter, length and flags fixed. That does not follow from the collision resistance of standard BLAKE3.

**With an ideal cipher.** Against classical attackers, Theorem 2 also holds if $E$ is an ideal cipher and the circuits' matrices are fixed before it. The main new term is $Q/2^{197}$, for backward queries that return a well-formed state, since the format fixes 198 bits. This is Lemma (ideal cipher) of [the pinned last level](../recursion/pinned-folding-level.md), whose 64-byte blocks include ours.

**The fixed-key variant** uses binary nodes, with the key slot wired to a constant. Its chains start from a constant key and keep a tweak for each call, so Rule T still holds. It takes 24% more calls to verify, and its proofs are 8% smaller (Section 6.1). This weakens the assumption, but does not reduce it to the collision resistance of standard BLAKE3: chains are still keyed by earlier outputs, and the registry's digest and the trapdoor still use the key slot.

### 4.8 Recursion

A merge circuit runs $\mathsf V'$ on each of its children. It cannot afford the rest of $\mathsf V$, because evaluating $v_1$ and $v_2$ means reading the child's whole circuit. So it takes these values as hints, and passes on the duty to check them. To keep such duties from piling up, it combines them into a single claim, its *accumulator*.

We stack the matrices of all circuits into one public matrix $M$, padded with zeros. A *claim* says that $\mathbf u^\top M\mathbf v=y$, for vectors $\mathbf u$ and $\mathbf v$ whose multilinear extensions are cheap to evaluate. Each child contributes its hints, and also its accumulator if it is a merge proof. The circuit absorbs these $N_c$ claims $(\mathbf u_j,\mathbf v_j,y_j)$, by way of each child's hints and last transcript state, and then:

1. It draws $\nu$, and verifies a sumcheck for $`\sum_x\sum_j\nu^j\mathbf u_j[x]\,(M\mathbf v_j)[x]=\sum_j\nu^jy_j`$, with $`0\le j<N_c`$. This ends at a point $r$.
2. With $`\mathbf v=\sum_j\nu^j\widetilde{\mathbf u}_j(r)\mathbf v_j`$, it verifies a sumcheck for $`\sum_{x'}\widetilde M(r,x')\,\mathbf v[x']`$, which ends at a point $r'$ with a claimed value $c$.
3. It takes $`y^*`$ from the prover, and checks that $`y^*\,\widetilde{\mathbf v}(r')=c`$. The new accumulator $`(r,r',y^*)`$ claims that $`\widetilde M(r,r')=y^*`$.

**Lemma 10 (accumulation).** If some input claim is false and the last check passes, then the output claim is false, except with round-by-round errors $(N_c-1)/q$ for $\nu$ and $2/q$ for each sumcheck round.

*Proof.* The error in the combined claim is a nonzero polynomial in $\nu$ of degree below $N_c$. The round polynomials have degree 2, so Lemma 5b keeps the claim false, and at the end $`c\ne\widetilde M(r,r')\,\widetilde{\mathbf v}(r')`$. The check then forces $`y^*\ne\widetilde M(r,r')`$. ∎

The two phases are a single sumcheck, of $M$ against $\sum_j\nu^j\mathbf u_j\otimes\mathbf v_j$, so any order of the variables has the same bound.

**What a merge proof states.** A merge circuit allows its children to come from one or two circuits, and a *kind bit* for each child says which. The digest $\mathsf{stmt}$ is a hash chain over the children's own $\mathsf{stmt}$ and their kind bits, starting from the zero key, under tweaks that name the circuit. For a wallet proof, $\mathsf{stmt}$ is $(\mathsf x_1,\dots,\mathsf x_4)$. Spare places are filled by repeating a child, which is verified like the others, and consensus reads the list of statements as a set.

The public words are $(X,\mathsf{id},\text{height},0)$. The *header* $X$ is another chain from the zero key, over the registry's digest, $\mathsf{stmt}$ and the accumulator, under tweaks that name the accumulator's length. Either the children are wallet proofs and the height is 1, or they are merge proofs and the height exceeds each of theirs. The registry's digest is an input, the same in parent and child, so no circuit has to contain its own digest. Outside the circuit, a validator runs $\mathsf V$, checks that digest, and *decides* the accumulator by evaluating $\widetilde M$.

**Extraction.** A merge circuit computes the very calls that Theorem 2 treats as an oracle, and so leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that a succinct argument cannot prove general statements about its own oracle). As is usual, we assume extraction from each proof that $\mathsf V$ accepts. The next theorem adds that this carries down the whole tree, although the circuits run only $\mathsf V'$, on hints.

**Theorem 7 (extraction through merges).** Let the merge circuits be correct, meaning that their constraints express the checks above, and let each take at most 16 wallet proofs or 8 merge proofs. Suppose that a classical attacker's evaluations of $h$ can be observed, as a log $D$ of size $Q$, although circuits compute $h$ too. Call a wallet proof *old* if its $(\mathsf{vk},\mathsf x)$ was proved honestly or simulated. Assume:

- **H1.** Take any proof, other than an old one, that the attacker outputs or an earlier extraction yields, and that $\mathsf V$ accepts with the unused slots unchecked. The extractor of Theorem 2, run on $D$ in time quasi-linear in $Q$, returns a valid witness except with probability $`\kappa_{\mathrm{ext}}`$.
- **H2.** An accumulation so extracted has a false input claim and a true output claim with probability at most $`\kappa_{\mathrm{acc}}`$.
- **H3.** The attacker and extractor together find a collision of $h$ with probability at most $`\mathrm{Adv}_{\mathrm{CR}}`$, and a simulation trapdoor with probability at most $`\mathrm{Adv}_{\mathrm{td}}`$.

From a merge proof of height at most $d$ that a validator accepts, we extract a tree of depth at most $d$, with at most $N=16\cdot8^{d-1}(1+1/14)$ proofs. Its statements hash to $\mathsf{stmt}$, and each of its wallet proofs is old or has an inner witness. This fails with probability at most

```math
N(\kappa_{\mathrm{ext}}+\kappa_{\mathrm{acc}})+\mathrm{Adv}_{\mathrm{CR}}+\mathrm{Adv}_{\mathrm{td}}.
```

If the validator recomputes $\mathsf{stmt}$ from the root's $\mathsf{id}$, the kind bits and a list of wallet statements, then these are the extracted statements.

*Proof.* We descend the tree with this invariant: $\mathsf V$ accepts the proof, and its accumulator is true. The validator checks both at the root. At a merge proof, H1 gives a witness. Unless there is a collision, the witness opens the header to the expected digest, $\mathsf{stmt}$ and accumulator. So the circuit ran $\mathsf V'$ on each child under the right key and $\mathsf{id}$, and its output claim is true. By H2, all the hints and the children's accumulators are true, which is the invariant for each child. Heights fall strictly, so we reach wallet proofs, where H1 and H3 give the inner witnesses. Two different trees with one root $\mathsf{id}$ and $\mathsf{stmt}$ would give a collision. ∎

One sorted copy of $D$ serves all the extractions, each of which reads at most one entry for each tweak of its shape. So together they take time quasi-linear in $Q+Nn$, where $n$ is the largest size of a proof's oracles, and H3 adds that, rather than $NQ$, to the attacker's own time.

If the accumulation is checked outside the circuit with a random oracle, H2 follows from Lemma 10 by the argument of Theorem 2. That is Lemma 9(b) of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md).

The factor $N$ is a union bound, with one extraction for each proof. If we assume that $`\kappa_{\mathrm{ext}}`$ is the classical bound of Theorem 2, then $`N\kappa_{\mathrm{ext}}=NQ\varepsilon+NQ^2/2^{257}`$. Here $N$ counts the largest tree that a validator accepts, since the attacker chooses the tree. A validator that accepts only the final wrap of a wrap (Section 6.1), at height at most 5, admits 1,024 payments and about 1,100 proofs, and with $\varepsilon=2^{-128}$ the sum reaches 1 at about $Q=2^{118}$. If heights 4 and 5 may take eight children too, $N$ is about 70,000 and [the figure](../../code/zero-knowledge/hiding-binary-iop/parameters.out) is $2^{112}$.

Shapes with $\varepsilon=2^{-148}$ take 12% more calls, and pay for $N=2^{20}$ in the first term. The second counts collisions once for each proof, and for that $N$ it still reaches 1 at $2^{118.5}$. Section F of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md) adds up each proof's own round error, which lets the two wraps keep a larger one, and gives the quantum form.

Other models do better. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially nothing when circuits may call the oracle and extraction is straight-line. Under their own hypotheses, Theorem 1 of [soundness through recursion](../recursion/soundness-through-recursion.md) counts collisions once, with an oracle that signs its answers, while Theorem 1 of [twins of a proof cycle](../recursion/proof-cycle-twins.md) and Theorem 4 of [recursion with a low-degree oracle](../recursion/low-degree-oracle-pcd.md) have no factor $N$.

#### Hiding a child

The point $(r,r')$ is a function of the children's transcripts, so anyone who holds the children can recognize it. That is harmless when they are public. But if a wallet's circuit verifies a proof from a *sync service*, which follows the chain for it, the service could use the point to pick out the wallet's payment.

**Rule Z.** A wallet proof that verifies a service's proof must make its accumulator hide that proof. It must use one fixed height and number of children, since its shape is public. And the wallet must first decide the child's claims outside the circuit, since a false claim planted by the service would show in $`y^*`$.

Coset coding meets the first requirement for any hash. Compress the children's data to one digest $m_0$, and let $m_1,m_2,\dots$ be the accumulation's messages. For each $m_i$ the prover draws fresh $a_i$, $b_i$ and an eight-word salt $s_i$. It absorbs $(d_i,a_i,b_i)$ in place of $m_i$, where

```math
d_i=H_i(s_i,\;m_i+b_i+T_{a_i}s_i)
```

and $H_i$ is a leaf chain. This still fixes $m_i$ before its challenge, since the preimage of $d_i$ and $(a_i,b_i)$ determine it. But $m_i+b_i$ is uniform, so Lemma 9 puts $(d_i,a_i,b_i)$ within $2^{-128}$ of a distribution that is independent of $m_i$ and the past. The prototype's accumulators hold [40 to 49 elements](../../code/short-proofs/blake3-leaf-proof/counts.out), one for each round and $`y^*`$. So there are at most 49 messages, and $(r,r')$ is within $2^{-122}$ of being independent of the children. The value $`y^*=\widetilde M(r,r')`$ adds nothing, and Theorem 5 simulates the rest.

A round's message has six words. So $H_i$ hashes 14 words in two calls, and absorbing the $4+13+6$ words of $(d_i,a_i,b_i)$ takes three. That is five calls per round in place of one, or about 180 more in all. Theorem D.2 of [unlinkable re-proofs](unlinkable-reproofs.md) pads the messages instead, and needs only one coset-coded leaf for the whole accumulation, provided that the circuit accepts every child that passes the checks outside it. The line step in Proposition 1 of [soundness through recursion](../recursion/soundness-through-recursion.md) is a third way. It keeps the accumulator in the witness, and shows $\widetilde M$ only at a point of a random line through it.

### 4.9 Duties of a circuit's builder

The theorems are about the matrices as given. The builder must make them express the intended computation, and run the prover as the theorems require. These duties are for the prototype's block, which has a selector for Merkle paths and a 64-bit adder beside its hash call (Section 8).

- **B1.** Wire the control bits (the constant bit and the selectors), the tweak, the length and the flags of every block in use.
- **B2.** Prove that a node's position bits are bits, and compute the block's six select bits from them, so that every value puts the whole child in at least one of the node's child slots. If no select bit is set, any leaf passes. Where the leaf's index matters, as in every opening of a child proof, tie the position bits to it, and allow at most one of the two position bits of a three-child node to be set. With both set, the node holds the child in all three slots, which shows membership but fixes no position.
- **B3.** Pack three equations between words into one constraint over $F$ only if their coefficients lie in $K$.
- **B4.** When taking bits from a word of a challenge, decompose all 64.
- **B5.** Where an input bit and an output bit share a word, prove that the value extracted from it is a bit.
- **B6.** Keep the sequence of calls independent of the values.
- **B7.** Never release a proof that does not verify.
- **B8.** If the length or flags can vary, prove that the other bits of the supplied word are zero.
- **B9.** If an application's tree has four 128-bit children in a node, give it its own argument from target collision resistance.
- **B10.** To use Theorem 5, publish values only through the wrapper of Section 4.6.
- **B11.** Never reuse a seed or true randomness, apart from the pair $(T',b)$ of variant (e) while it stays secret.
- **B12.** Remember that a division constraint leaves the quotient free when both operands are zero.

## 5. Lower bounds that explain the design

**Calls follow bytes.** Suppose that a verifier hashes every byte of the proof, that each output feeds at most one slot, and that all its calls lead to the last. Then $c$ calls have $3c$ slots, of which outputs take $c-1$. That leaves room for $2c+1$ strings of 32 bytes, so $c\ge\text{bytes}/64-1/2$. For the main shape's largest proof, of 91,376 bytes, this is 1,428 calls, against our 1,466. To save many more calls, we would have to shorten the proof.

[Chakraborty and Nandi](https://eprint.iacr.org/2024/1095) prove the same count for linear modes that preserve collision resistance. The modes of [Dodis, Khovratovich, Mouha and Nandi](https://eprint.iacr.org/2021/373) and [Andreeva, Bhattacharyya and Roy](https://eprint.iacr.org/2021/573) escape such counts, with ideal compression functions, by also XORing data into outputs. [Stam](https://doi.org/10.1007/978-3-540-85174-5_22)'s bound, proved by [Steinberger, Sun and Yang](https://eprint.iacr.org/2012/451), would allow 2.5 strings per call in place of our 2.

**A better analysis could at most halve the queries.** Any $D+1$ entries of an oracle can be interpolated. So a cheating prover can continue with a vector whose encoding matches on about a fraction $\bar\rho$ of each stratum, and pass $t$ queries with probability about $`\bar\rho^{\,t}`$. Theorem 1 charges about $`\bar\rho^{\,t/2}`$.

**The simulator needs help.** With a fixed hash and no setup, a uniform and efficient simulator would decide the language, by running the verifier on its output. So it needs advice, a reference string or superpolynomial time, as [Bitansky and Lin](https://eprint.iacr.org/2018/613) discuss in their Section 1.

## 6. Parameters and costs

A level has parameters $(k,d,g,t)$: it folds $k$ variables, grinds $g$ bits, and has $t$ strata of $2^d$ leaves. We [compute](../../code/zero-knowledge/hiding-binary-iop/parameters.py) the costs of three shapes, each with round error at most $2^{-128}$. "Leaves" is the amount of data that the prover must encode and hash.

| Shape | Levels | Rate at level 0 | Leaves | Verifier's calls | Largest proof |
|-|-|-|-|-|-|
| Main | (6,12,18,48), (4,12,19,28) | 1/24 | 138 MB | 1,466 | 91.4 kB |
| The same circuit, at a lower rate | (6,14,17,36), (4,15,19,21) | 1/72 | 547 MB | 1,291 | 78.2 kB |
| Plain, $\mathrm{nb}=14$, $R=52$ | (6,12,20,88), (4,12,19,41), (4,10,16,32) | 1/5.5 | 227 MB | 2,523 | 156 kB |

Four times as much data saves the verifier only 12% of its calls. A large merge circuit prefers a high rate, as in the last row. At P2, a hiding shape has a zone of 512 positions, $R\ge32$ and $t_0\le128$. With BLAKE2b-384, $w=10$ and $\mathrm{nb}=11$, the levels (7,12,18,102) and (4,11,16,68) [have round error below $2^{-256}$](../../code/zero-knowledge/hiding-binary-iop/hashes.out). So do (7,13,20,87) and (4,14,15,50), which save a tenth of the calls and bytes and take 1.7 times as long to prove.

For the main shape, taking $M=4096$ in Section 4.1 gives $A_0=40{,}135$, $L_0=15{,}619$ and $L_1=34{,}033$. With $\mathrm{Ln}=1$ and the dot-product lane of Section 3.5, Theorem 1 gives these errors, in bits. Where there are two figures, they are for levels 0 and 1.

| $\rho$ | $z$ | Steps 2, 3, 5 | $\alpha$ | $(\sigma,\sigma')$ | Folds | $\zeta$ | Queries |
|-|-|-|-|-|-|-|-|
| 163.5 | 171.1 | 177.1 | 175.1 | 147.1 | 132.4, 130.0 | 149.9 | 128.0, 128.3 |

The integer $M$ belongs only to the analysis: a smaller one loses a little in the query rounds and gains in the others. Section H of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md) bounds the folds by an integer certificate in place of Fact MCA's closed form, which gives 133.8 and 134.6 bits.

### 6.1 Measurements

We [time](../../code/zero-knowledge/hiding-binary-iop/timings.py) the prototype on one core of a Xeon Platinum 8488C, with seeded randomness.

**Wallet proofs.** Our test circuit has Merkle paths with private positions, 256-bit comparisons, 64-bit sums and the trapdoor branch. The main shape has enough glue for 1,983 steps of a path, or for 1,755 calls with every input wired. A payment with two inputs and two outputs takes 681 calls, with the ledger's trees sized for 100 payments per second (Sections B and H of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md)).

[Proving times](../../code/zero-knowledge/hiding-binary-iop/wallet.out) include making the witness, grinding and the self-check. Each is the median of five runs of 20 proofs, and verifying times are the least seen. With three-child nodes a proof's size depends on its challenges, and we give the [mean](../../code/zero-knowledge/hiding-binary-iop/parameters.out). All shapes have round error at most $2^{-128}$.

| Calls proved | Levels | Prove (ms) | Memory (MB) | Bytes | Verify (ms) | Verifier's calls |
|-|-|-|-|-|-|-|
| 703 | (6,11,18,45), (4,12,15,25) | 86 | 35 | 73,176 | 2.0 | 1,251 |
| 831 | (6,13,18,35), (4,12,18,25) | 173 | 47 | 67,984 | 1.9 | 1,143 |
| 831, slower | (6,14,18,31), (4,15,20,19) | 364 | 68 | 62,104 | 1.9 | 1,059 |
| 959, faster | (6,10,19,57), (4,10,16,32) | 69 | 39 | 86,968 | 2.3 | 1,476 |
| **1,983, main** | (6,12,18,48), (4,12,19,28) | **180** | 77 | **88,944** | 2.6 | **1,466** |
| 1,983, slower | (6,15,21,31), (4,12,19,28) | 586 | 118 | 76,344 | 2.4 | 1,263 |
| 1,983, fixed-key | As the main shape | 191 | 79 | 81,648 | 2.9 | 1,818 |
| 1,983, $\varepsilon=2^{-148}$ | (6,12,18,55), (4,12,16,33) | 205 | 80 | 99,984 | 2.8 | 1,646 |
| 4,031 | (6,13,19,48), (4,13,19,28), (3,12,13,24) | 403 | 148 | 98,448 | 3.6 | 1,679 |

Against the same shape without hiding, which proves in 138 ms, the main shape pays 4.8 kB, 58 of the verifier's calls, 64 blocks and 30% more proving time. Half of its time goes to committing level 0: 92 ms, against 59 ms with the ordinary salts of variant (d). Outside the circuit, a hash call takes 90 ns alone, 13 ns in a batch of Merkle leaves and nodes, and 7 ns in grinding. One core of [an Arm server](../systems/arm-wallet-runs.md) [proves the main shape](../../code/systems/arm-wallet-runs/tables.out) in 0.33 s.

True randomness mostly costs the time to draw it. The processor's RDSEED source gives 9 MB per second, so it takes 1.4 s for the main shape's 13 MB, and 2.1 s for the 19 MB of the 831-call shape, whose code is longer. Both can be drawn in advance, and the first proof of a fresh process then takes about 0.2 s. The seeded generator makes 13 MB in 2 ms.

**Merge proofs.** These are plain, and start from wallet proofs of the main shape. A *wrap* has one child, and uses a low rate to make a shorter proof. A *final wrap* is never verified in a circuit, so it uses binary nodes, which take more calls and fewer bytes. [Proving times and sizes](../../code/zero-knowledge/hiding-binary-iop/merge.out) are means over six inputs. Sizes include the accumulator. So do verifying times, which are the least seen. The circuits check the unused slot of Section 3.2, which adds a tenth to the multiplications for each child.

| Children | Calls in the circuit | Prove (ms) | Size (kB) | Verify (ms) |
|-|-|-|-|-|
| 2 wallet proofs | 2,995 | 396 | 85 | 7.6 |
| 2 proofs of its own shape | 2,945 | 420 | 85 | 7.1 |
| 16 wallet proofs | 23,551 | 997 | 182 | 14 |
| 8 proofs of its own shape | 24,801 | 1,190 | 182 | 15 |
| A wrap of that | 3,159 | 873 | 78 | 13 |
| A final wrap of the wrap | 1,350 | 2,380 | **52** | 15 |
| A final wrap of a 2-to-1 merge | 1,502 | 802 | 58 | 6.7 |
| A final wrap of one wallet proof | 1,524 | 305 | 64 | 4.2 |

Merging by sixteens and then by eights costs $997/16+1{,}190/112$, or 73 ms, per payment, with 1.1 GB of memory for each job. At $\varepsilon=2^{-148}$ it costs 84 ms. We add 3 ms to check each wallet proof on arrival, and 3.3 s per Zcash block for the two wraps. So 100 payments per second need 8 or 9 cores, before a slowdown of 1.1 to 1.5 times when [eight jobs run at once](../../code/zero-knowledge/hiding-binary-iop/parallel.out). With a core for each job, 1,024 payments are merged 6.6 s after the last arrives.

The final proof has 51,832 bytes, about three times the 17.7 kB of [Tachyon's block proof](../../code/shared/tachyon-sizes). Our 89 kB wallet proof can be merged as it stands, and so can Tachyon's, which has 6.2 kB. Tachyon's proofs also support more than merging (Section 1). [Another page](../recursion/subset-closed-stamps.md) adds a way to drop transactions from a merge.

**Other hashes, and P2.** A [second prototype](../../code/short-proofs/blake3-leaf-proof/hashes) lets us change the hash, in both the circuit and the proof, in the wider formats of Section 3.5. It serves only to measure costs. It has no dot-product lane, its tweaks do not encode the shape, its trapdoor is a collision and it reports its fastest proofs, so [its figures](../../code/zero-knowledge/hiding-binary-iop/hashes.out) compare only with each other. Each row is a hiding proof of about 1,950 calls. Since a wider call does more, we also give the time per index bit of a Merkle path. The last column is a merge proof that verifies proofs of its own shape.

| Profile and hash | Words per call | Index bits per call | Prove (ms) | Per index bit (µs) | Size (kB) | Verifier's calls | Merge: children, s, kB |
|-|-|-|-|-|-|-|-|
| P1, keyed BLAKE3 | 196 | 1.5 | 171 | 57 | 90 | 1,479 | 2, 0.5, 96 |
| P1, TurboSHAKE256 | 312 | 2 | 275 | 69 | 114 | 1,249 | 3, 0.9, 115 |
| P1, BLAKE2s | 266 | 1 | 243 | 127 | 91 | 2,266 | 3, 1.3, 100 |
| P1, SHAKE256 | 616 | 2 | 569 | 143 | 132 | 1,429 | 2, 1.2, 131 |
| P1, BLAKE2b-256 | 612 | 2 | 575 | 145 | 122 | 1,202 | 3, 1.4, 122 |
| P1, SHA-256's compression | 395 | 1 | 362 | 189 | 103 | 2,327 | 3, 1.9, 101 |
| P2, BLAKE2b-384 | 616 | 1.5 | 840 | 282 | 288 | 3,048 | 2, 4.6, 323 |
| P2, TurboSHAKE256 | 324 | 1 | 410 | 214 | 248 | 3,897 | 3, 5.5, 303 |
| P2, SHAKE256 | 628 | 1 | 824 | 416 | 289 | 4,528 | 2, 6.8, 345 |

TurboSHAKE256, by [Bertoni et al.](https://eprint.iacr.org/2023/342), has 12 rounds of Keccak where SHAKE256 has 24. We use both in the standard way, and at P1 they cost 1.2 and 2.5 times as much per index bit as keyed BLAKE3.

BLAKE2b-384 carries data in its salt and personalization fields too. Against the first row, it takes 4.9 times as long to prove and 3.2 times the bytes. It verifies in 16 ms, where the first row takes 4.5 ms and 10,496 field multiplications. Merging in pairs takes 9.9 times the work per payment, and ends in a final proof of 216 kB.

## 7. Alternatives

The final vector takes 193 of the verifier's 1,466 calls, so it is tempting to hash only its value at an out-of-domain point. That does not bind it. The prover could choose its $2^{m_J}$ entries after seeing the queries, to satisfy only $t_J+2$ equations.

Folded Reed–Solomon codes put several evaluations of one polynomial in a leaf, and get more bits from each query. We fill the leaf with more rows instead, which removes variables from every later level. Folded codes suit [accumulation](../recursion/pinned-accumulation.md), where the message never shrinks.

We commit to the whole trace of each call. Leaving layers uncommitted, as the GKR protocol does, would add a sumcheck to the transcript for each layer. It would also bring in the structure that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) use to attack Fiat–Shamir with a circuit that computes the challenge hash.

## 8. The prototype

In the [prototype](../../code/shared/blake3-proof), one verifier function runs both outside the circuit and as the merge circuit. A block uses 193 of its words: 166 for sums and majorities, one for the tweak, one for the length, flags and control bits, 12 for inputs, four for the selected child, four for outputs and five for the adder. Six select bits, one for each 128 bits of the input, say where that child goes.

One [test](../../code/shared/blake3-proof/prover/tests/basic.rs) checks Theorem 3 constructively. Given a proof and a second witness, it solves for the randomness with which that witness gives the same messages, $f_1$ and opened symbols.

The code's verifier also rejects $z\in\mathcal D$. Its prover makes one attempt, with true randomness or as in variant (c'), whose seed can also give the ordinary salts of variant (d), and its merge circuits are for children that are public. It indexes tables by bits of the witness, so it is not constant-time. Section I of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md) has its other limits.

## 9. Open problems

- Can we do without salts? The zone alone is not enough for every hash. If each call in a leaf or node outputs its first slot, unsalted paths at the main shape show row 0's codeword at 624 positions or more, and that row has only 256 random words. Would the zone suffice with a random oracle, or could some other masking serve for every hash?
- Is some variant simulation extractable with no reference string, and with an oracle that not even the reduction programs? Theorem 5(c) of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md) gives this classically, when only true statements are simulated.
- Can extraction through recursion be proved for a concrete hash? [Soundness through recursion](../recursion/soundness-through-recursion.md) bounds the extraction error in two idealized models, and its Proposition 1 shows that a variant of this IOP, which keeps its accumulator hidden in the witness, meets their hypotheses in a hiding shape whose circuit is correct.
- In characteristic 2, how far below agreement $\sqrt{\bar\rho}$ does mutual correlated agreement hold, if we allow up to $2^{63}$ exceptions? [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) go below it in large characteristic. Over binary fields, [Dao, Kominers, Thaler and Zheng](https://eccc.weizmann.ac.il/report/2026/237/) show that proximity gaps can fail just below it, on additive domains at rates such as 1/4. Up to half the queries are at stake.
- Can the leaves be hashed in one of the denser modes of Section 5, with a proof of soundness?
