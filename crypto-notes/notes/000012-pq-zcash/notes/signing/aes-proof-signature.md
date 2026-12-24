# A stateless signature from AES-256 that verifies in about 200 hash calls

A payment is approved by a small *device*, which holds the seed and signs, and is proved by an untrusted computer, the *host*. One way to [replace the device's curve signature](../../04-signing.md), while still hiding who signed, is to check a post-quantum signature inside the host's proof. There we count the verifier's *hash calls*, single compressions of the hash function, and signatures built from symmetric primitives tend to need many. SLH-DSA-128s evaluates its hash about 2,100 times, by [Saarinen](https://eprint.iacr.org/2024/367)'s count. [FAEST](https://faest.info/faest-spec-v3.0.pdf) proves knowledge of an AES secret in as few as 3,466 bytes, but its verifier recomputes thousands of the signer's seeds. Can a signature that rests only on a hash and a block cipher be short and also take few hash calls to verify?

We too prove knowledge of an AES key, but we commit to the computation with a Reed–Solomon code and a Merkle tree. The verifier then hashes only 15 short leaves, their paths and the transcript. The signature has 7.1 kB, and verifies in about 200 hash calls and 35,000 products of 64-bit words. Signing needs neither state nor randomness. We prove the scheme strongly unforgeable over many keys, even if devices are reset or cloned, with the hash as a random oracle and AES-256 as a pseudorandom permutation (PRP).

## 1. Introduction

### The idea

The public key is the encryption of two distinct fixed blocks under a secret key $z$:

```math
pk=F(z)=\mathrm{AES}_z^{256}(c_0)\,\Vert\,\mathrm{AES}_z^{256}(c_1).
```

A signature is a zero-knowledge proof of knowledge of $z$, tied to the message by Fiat–Shamir. The witness consists mostly of the outputs of 473 S-boxes, since everything else in AES is linear.

That is only about 500 bytes, so the signer can afford a very redundant encoding. It lays the witness out, with some random pads, in a table of 16 rows of eight 64-bit symbols. Each row becomes a polynomial of degree at most 22, whose top eight coefficients are the symbols and whose other 15 are random. The signer evaluates every row at 3,328 points, and puts each *column* of values in one leaf of a Merkle tree. This is the layout of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608).

Suppose that the verifier knows the rows to be such polynomials, and wants the sum of the first two. The signer sends the sum and opens 15 random columns, in which the verifier can add the two values itself. A false sum agrees with the true one at no more than 22 of the 3,328 points, so it survives with probability at most about $2^{-118}$. A short search for a nonce, which a forger must repeat at every attempt, brings that below $2^{-128}$ per hash query. The opened columns by themselves say nothing about the witness, because each row has 15 random coefficients.

So the commitment can check a linear combination of rows. After a test that the rows have low degree, the protocol turns "this is an AES computation" into one such check, in three moves.

1. **From products to a linear claim.** We write each S-box as a single product in $`\mathbb{F}_{2^{128}}`$. A sumcheck shrinks the 473 products to four, and a product check turns those into one claim that is linear in the bits of the table.
2. **From bits to symbols.** A combination of rows multiplies whole symbols, and cannot weigh their bits separately. Six rounds of *Galois descent*, each sending one field element, turn a claim that is linear over $`\mathbb{F}_2`$ into one that is linear over $`\mathbb{F}_4`$, then $`\mathbb{F}_{16}`$, and so on up to $`\mathbb{F}_{2^{64}}`$.
3. **From symbols to rows.** The claim still gives each entry of the table its own weight. A second sumcheck, across the eight entries of a row, leaves one weight per row.

This takes 19 challenges in all, but most rounds send only one or two field elements, and nothing is committed after the first tree.

### What we prove

**Main theorem.** Model the hash as an ideal extendable-output function (XOF), and suppose the following.

- Seeds are independent uniform 256-bit strings, are used for nothing else, and are not stolen.
- Each build of the firmware is a correct signer, suffers no faults, and has a name of its own.
- Messages have 32 bytes. Only the two parameter sets of Section 9, hashed as in suite P of Section 5, are signed and accepted.

Let a classical forger run in time $t$ against $U$ keys. Let it read $Q$ output blocks of 64 bytes, counting the verifier's, and ask for $q$ signatures, counting refused requests. It wins with a valid signature, under one of their public keys, that it was not given for that public key and message. Its probability of winning is at most

```math
2U(1+2^{-125})\,\mathrm{Adv}^{\mathrm{prp}}(t')+\frac{Q}{2^{128}}+\frac{Q^2}{2^{257}}+\frac{(Q+U)U+2^{15}(Q+q)q}{2^{256}}.
```

Here $\mathrm{Adv}^{\mathrm{prp}}$ is the advantage against AES-256 as a PRP with three fixed queries, and $t'=t+O(Q+U)+2^{26}(q+1)$.

This combines Theorem 3 and Lemma 4. We call the first term the *key term* and the rest the *oracle terms*. With $2^{30}$ keys and $2^{64}$ signatures under each, the oracle terms reach 1/2 at $Q=2^{126.7}$, and we say that they give 126.7 bits. Sections 3 to 7 treat classical attackers, apart from two remarks in Section 6. Against quantum queries to the ideal hash, made one after another with little work between them, the oracle terms of Section 8 give 62.2 bits, where Grover's search for a 128-bit secret reaches 1/2 at $2^{62.7}$ queries. With that section's estimate of the key term, the whole bound keeps the 62.2 bits. Each of two costs that the estimate leaves out would take about one bit or less.

### What it costs

We instantiate the hash with unkeyed BLAKE3, as suite P, and give two parameter sets. The *short* set commits to more columns so that it can open fewer. The *fast* set is lighter on the signer.

| | Short set | Fast set |
|-|-|-|
| Columns committed; opened | 3,328; 15 | 1,024; 20 |
| Signature, bytes | 7,146 | 7,775 |
| Hash calls to sign | 19,300 | 5,500 |
| Hash calls to verify | 201 | 222 |
| Hash calls to verify in our circuit | 240 | 271 |
| Mean cycles on an emulated Cortex-M4, signer alone | 88 million | 41 million |
| The same, in a wallet firmware with self-tests | 110 million | 63 million |

Many inputs of the hash share their first block, and these counts cache it. With a standard hash library, verifying takes [about 327 or 359 calls](../../code/signing/aes-proof-signature/counts/calls.out). The device computes the signature twice, in up to 25 kB of RAM. Section 9 gives the source of each figure. For comparison, [our 17 kB SPHINCS+C variant](stateless-hash-signer.md) has a similar level for an ideal hash and takes 1,348 hash calls in a circuit, though it needs none of the field products. The full comparison is there too.

### Where it stops

The theorem does not reach the use that motivates it. A hash that a circuit computes is no longer an oracle, so inside a proof the signature's security is a heuristic. And the verifier in our circuit is a relaxed one, for which the host adds 21 rounds and under which signatures are malleable (Section 9).

Our signer also does not withstand injected faults. It is deterministic, so the same inputs give the same polynomials, and in the short set any 23 of their columns reveal the key. A fault can change the challenges, so that a second run opens other columns of the same polynomials. Our firmware therefore computes everything twice, and refuses to sign if the two results differ. In emulation it still gives up its key to two equal faults, to one lasting fault, or through the pattern of its refusals in 256 faulted runs (Section 7).

### The supplements

Five supplements continue this page in the same notation. Their sections are numbered S0 to S13.

- S0 to S2: [hidden public keys, the byte format and the quantum proofs](aes-proof-signature-hiding.md).
- S3 to S5: [faults, and the verifier in a circuit](aes-proof-signature-faults.md).
- S6 to S8: [signing and proving in either order, quorums and transparent spends](aes-proof-signature-quorums.md).
- S9 to S12: [a ledger without recursion, other signers and the device](aes-proof-signature-flat-design.md).
- S13: [the byte format and proofs for suite P](aes-proof-signature-blake3.md).

[A second form of the signature](aes-signature-residue-tail.md) removes the last sumcheck, and with a different degree test has 6.4 or 6.6 kB.

## 2. The interactive proof

We describe the proof for general fields and sizes. The instance to keep in mind has bytes for wires, 64-bit symbols and 128-bit challenges.

### Fields and circuit

Let $`E=\mathbb{F}_{256}\subseteq\Sigma\subseteq L`$ be finite fields, with $E\ne L$, $`[\Sigma:\mathbb{F}_2]=2^{\nu}`$ and $D=[L:\Sigma]$. The characteristic is 2, so we write $+$ for differences too. Elements of $\Sigma$ are *symbols*, and an element of $L$ is committed as its $D$ coordinates in a $\Sigma$-basis $W_1,\ldots,W_D$. Let $\varphi(x)=x^2$ on $L$, and $\varphi_s=\varphi^{2^s}$. For $s\le\nu$, the map $\varphi_s$ fixes the field $K_s$ of $2^{2^s}$ elements, so $K_3=E$ and $`K_{\nu}=\Sigma`$. As usual $\mathrm{eq}(a,b)=\prod_i(1+a_i+b_i)$, and a tilde marks a multilinear extension.

The witness is a vector of *wires* $\omega\in E^n$. A statement $y$ fixes some $E$-affine maps of the wires: an input $x_u(\omega)\in E$ and an output $s_u(\omega)\in E$ for each S-box $u$, and $`n_{\lambda}\ge 0`$ linear constraints $\lambda_i(\omega)\in L$. We index the S-boxes in groups of four, as $u=(v,h)$ with $`v\in\{0,1\}^{\mu}`$ and $`h\in\mathbb{F}_4`$.

The AES S-box is the map $x\mapsto x^{254}$, which inverts $x$ unless it is zero, followed by an $`\mathbb{F}_2`$-affine bijection $\mathrm{aff}$. Put $`\hat{s}_u=\mathrm{aff}^{-1}(s_u)`$, and give unused indices $`x_u=\hat{s}_u=0`$. The wires *satisfy* $y$ if $`\hat{s}_u=x_u^{254}`$ for every $u$ and every $\lambda_i$ is zero. The circuit *computes* $F$ if satisfying wires yield, by a public affine map, a $z$ with $F(z)=y$, and each such $z$ yields satisfying wires.

The obvious equation $x\hat{s}=1$ fails when an S-box has input zero. [Baum et al.](https://eprint.iacr.org/2024/490) replace it by the pair $x^2\hat{s}=x$ and $x\hat{s}^2=\hat{s}$. If we take the square root of the first, both have the factor $x$, and they fit side by side in one product in the larger field. Fix $w\in L\setminus E$.

**Lemma 1 (gate).** For $x,\hat{s}\in E$, we have $x(\sqrt{\hat{s}}+w\hat{s}^2)=\sqrt{x}+w\hat{s}$ if and only if $\hat{s}=x^{254}$.

*Proof.* Since $1$ and $w$ are independent over $E$, the equation says that $x\sqrt{\hat{s}}=\sqrt{x}$ and $x\hat{s}^2=\hat{s}$. Squaring is injective, so the first is $x^2\hat{s}=x$. If $x\ne 0$, it gives $\hat{s}=1/x$. If $x=0$, the second gives $\hat{s}=0$. The converse is direct. ∎

So S-box $u$ is the *gate* $A_uB_u=C_u$, where $A_u=x_u$, $`B_u=\sqrt{\hat{s}_u}+w\hat{s}_u^2`$ and $`C_u=\sqrt{x_u}+w\hat{s}_u`$.

### Descent

Squares, square roots and $\mathrm{aff}^{-1}$ are affine only over $`\mathbb{F}_2`$, while the commitment can check only claims that are affine over $\Sigma$. The smallest case shows how to cross that gap. An $`\mathbb{F}_2`$-linear claim about $`x\in\mathbb{F}_4`$ has the form $ax+bx^2=y$, which is $`ax+(\sqrt{b}\,x)^2=y`$. Let the prover send $`o=\sqrt{b}\,x`$. The verifier can square $o$ itself, and is left with two claims that are linear over $`\mathbb{F}_4`$, namely $ax=y+o^2$ and $`\sqrt{b}\,x=o`$. A random combination makes them one.

The same split works at every level of the tower of fields, and for any number of symbols at once.

**Lemma 2 (splitting).** For $`s<\nu`$, every $K_s$-affine map $f:\Sigma^{n'}\to L$ is $\mathrm{Ev}+\varphi_s\circ\mathrm{Od}$, where $\mathrm{Ev}$ and $\mathrm{Od}$ are $`K_{s+1}`$-affine. The map $\mathrm{Od}$ can be taken free of every symbol in which $f$ is $\Sigma$-linear.

*Proof.* The $K_s$-linear maps $\Sigma\to L$ form an $L$-space of dimension $[\Sigma:K_s]$. The $\varphi^j$ with $`j<2^{\nu}`$ and $2^s\mid j$ are independent by Dedekind's lemma, so they are a basis. Write $`f=\sum c_{ij}\varphi^j(\mathsf{t}_i)+c`$, where the $`\mathsf{t}_i`$ are the symbols. Put the terms with $2^{s+1}\mid j$ in $\mathrm{Ev}$, and let $`\mathrm{Od}=\sum\varphi_s^{-1}(c_{ij})\varphi^{j-2^s}(\mathsf{t}_i)`$ over the rest. The constant may be shared between the two by any public rule. ∎

### The commitment

| Parameter | Meaning | Short set |
|-|-|-|
| $N$ | Number of *positions* $p$, with distinct evaluation points $\xi_p\in\Sigma$ | 3,328 |
| $k=2^{\kappa}\ge 2$ | Entries in a row of the table | 8 |
| $\ell$, with $`1\le\ell<N`$ | Columns opened | 15 |
| $d=k+\ell-1$ | Bound on the degree | 22 |
| $\eta$ | Combinations sent in the degree test | 5 |
| $\mu=\mu_1+\mu_2$ | The first sumcheck has $\mu_1$ rounds and leaves $2^{\mu_2}$ products | 5 + 2 |
| $n_r$; $`n_{*}`$ | Rows of the table; spare symbols | 16; 4 |

We read an index $`j<k`$ within a row as a point of $`\{0,1\}^{\kappa}`$. The table $\mathsf{t}$ holds the following symbols, at fixed places.

- **The wires,** packed into symbols by an $E$-linear bijection $E^{[\Sigma:E]}\to\Sigma$.
- **Pads** for the messages, uniform in $L$: one $`a_{\tau}`$ for each $`\tau\in\{0,1\}^{\mu_2}`$, then $`\varpi_0,\ldots,\varpi_{\nu-1}`$, and $`\zeta\in L^{n_{\zeta}}`$ with $`n_{\zeta}=3+2\mu_1`$.
- **The pad row,** a uniform $\pi\in L^k$ that will hide the second sumcheck. It has $D$ rows of the table to itself, and entry $j$ of the $`i`$th of them is coordinate $i$ of $\pi_j$.
- **Spares,** $`n_{*}`$ uniform symbols in entry 0 of $`n_{*}`$ different rows. No claim involves them. They make unopened columns hard to guess, so that the Merkle leaves need no salt.

No claim involves the unused places either. We take them to be zero, and if they are uniform we condition on them.

Fix monic polynomials $`\mathsf{X}_i\in\Sigma[X]`$ of degree $i$. Row $r$ is encoded as

```math
P_r=u_r+\sum_j\mathsf{t}_{r,j}\mathsf{X}_{\ell+j},
```

with $u_r$ uniform of degree below $\ell$. The prover also draws masks for the combinations of rows that it will send: $M\in L[X]$, committed as $D$ rows, and $`\Lambda_1,\ldots,\Lambda_{\eta}\in\Sigma[X]`$, all uniform of degree at most $d$. For committed polynomials and their combinations $R$ and $V$ below, $f[i]$ is the coordinate on $`\mathsf{X}_i`$. For other polynomials it is the coefficient of $X^i$.

Column $p$ of the commitment is $`(\mathsf{c}_p,\bar{\mathsf{c}}_p)`$. Here $`\mathsf{c}_p\in\Sigma^{n_c}`$, with $n_c=n_r+D$, holds the values of the $P_r$ and of $M$ at $\xi_p$, and $`\bar{\mathsf{c}}_p\in\Sigma^{\eta}`$ holds those of the $\Lambda_e$.

Some of this randomness must be part of the claim before the rounds that it hides. Fix nonzero $`\gamma_1,\ldots,\gamma_{\kappa}\in L`$, let $\alpha(X)=\sum\gamma_iX_i$, and collect that randomness in

```math
\Pi=\sum_s\varphi_s(\varpi_s)+\sum_j\alpha(j)\pi_j+\sum_jM[\ell+j].
```

### The seven steps

All challenges are uniform and public.

**Step 1: the degree test.** The challenge $G\in\Sigma^{n_c+\eta-1}$ defines a Hankel matrix $`\Gamma_{e,r}=G_{e+r-1}`$ with $\eta$ rows. The prover sends the masked combinations $R=\Lambda+\Gamma\cdot(P,M)$, which are $\eta$ polynomials of degree at most $d$.

**Step 2: the skip.** We take the four gates of each group in one round, by the univariate skip of [Gruen](https://eprint.iacr.org/2024/108). Let $A_v(X)$ be the polynomial of degree at most 3 with $`A_v(h)=A_{(v,h)}`$ on $`\mathbb{F}_4`$, and define $B_v$ and $C_v$ likewise. The challenge is $\beta\in L^{\mu}$. If all gates hold, then

```math
\Phi=\sum_v\mathrm{eq}(\beta,v)(A_vB_v+C_v)
```

vanishes on $`\mathbb{F}_4`$. So $`\Phi=Z\,\Xi_0`$, where $Z=X^4+X$ and $\deg\Xi_0\le 2$. The prover sends the three coefficients of $\Xi_0$, each plus its own coordinate of $\zeta$, and receives $b_0\in L$.

**Step 3: the zerocheck.** This is the first sumcheck, and each round halves the number of products. Let $\tilde{A},\tilde{B},\tilde{C}$ be the extensions in $v$ of $A_v(b_0),B_v(b_0),C_v(b_0)$, and let $\Psi=\tilde{A}\tilde{B}+\tilde{C}$. For $i=1,\ldots,\mu_1$, let

```math
\Xi_i(X)=\sum_{v'}\mathrm{eq}(\beta_{>i},v')\,\Psi(b_1,\ldots,b_{i-1},X,v').
```

The prover sends $\Xi_i[1]$ and $\Xi_i[2]$, each plus its own coordinate of $\zeta$, and receives $b_i\in L$.

**Step 4: the products.** The verifier has seen only padded values, so it cannot follow the sumcheck itself. As in the padded sumcheck of [Frigo and shelat](https://eprint.iacr.org/2024/2010), its checks become an equation on the committed pads. Let $`\bar{m}\in L^{n_{\zeta}}`$ be the messages of steps 2 and 3, and let

```math
\psi=\big(Z(b_0),\ b_0Z(b_0),\ b_0^2Z(b_0),\ \ldots,\ \beta_i+b_i,\ \beta_i+b_i^2,\ \ldots\big).
```

Put $`e_{\tau}=\mathrm{eq}(\beta_{>\mu_1},\tau)`$ and $`A_{\tau}=\tilde{A}(b_1,\ldots,b_{\mu_1},\tau)`$, and define $`B_{\tau}`$ and $`C_{\tau}`$ likewise. What remains to be shown is

```math
\sum_{\tau}e_{\tau}(A_{\tau}B_{\tau}+C_{\tau})=\langle\psi,\bar{m}+\zeta\rangle.
```

A product becomes linear once one factor is public, so the check of [Kales and Zaverucha](https://eprint.iacr.org/2022/588) reveals one factor of each product under a pad. The prover sends $`c'=\sum a_{\tau}B_{\tau}+\Pi`$, receives $\chi\in L$, and sends every $`\hat{a}_{\tau}=\chi e_{\tau}A_{\tau}+a_{\tau}`$. The claim is now $`f_0(\mathsf{t})+\Pi=\bar{y}_0`$, where

```math
f_0=\sum\hat{a}_{\tau}B_{\tau}+\chi\Big(\sum e_{\tau}C_{\tau}+\langle\psi,\zeta\rangle\Big),\qquad\bar{y}_0=c'+\chi\langle\psi,\bar{m}\rangle.
```

**Step 5: the descent.** Claim $s$ is $`f_s+\Pi+\sum_{s'<s}\varphi_{s'}(\varpi_{s'})=\bar{y}_s`$, where $f_s$ is $K_s$-affine. So each round also cancels one term of $\Pi$. For $s=0,\ldots,\nu-1$, Lemma 2 splits $f_s=\mathrm{Ev}+\varphi_s\circ\mathrm{Od}$, with $\mathrm{Od}$ depending on the wires only. The prover sends $o_s=\mathrm{Od}(\mathsf{t})+\varpi_s$ and receives $\delta_s\in L$. The next claim has

```math
f_{s+1}=\mathrm{Ev}+\delta_s(\mathrm{Od}+\varpi_s),\qquad\bar{y}_{s+1}=\bar{y}_s+\varphi_s(o_s)+\delta_so_s.
```

We have yet to check the $`\hat{a}_{\tau}`$ and the constraints $\lambda_i$. Both are $E$-affine, so they join the claim when the descent reaches $E$. With $\delta_2$ come challenges $`\theta_{\tau},\theta'_i\in L`$, and we add $`\sum\theta_{\tau}(\chi e_{\tau}A_{\tau}+a_{\tau}+\hat{a}_{\tau})+\sum\theta'_i\lambda_i`$ to $f_3$.

The last claim reads

```math
\sum_{r,j}\upsilon_{r,j}\mathsf{t}_{r,j}+\sum_jM[\ell+j]=Y_0,
```

with public $`\upsilon_{r,j},Y_0\in L`$. The rows of $\pi$ have the weights $`\upsilon_{i,j}=\alpha(j)W_i`$.

**Step 6: the column sumcheck.** This second sumcheck runs over $j$, which indexes the columns of the table, and the extensions are in $j$. For $i=1,\ldots,\kappa$, let

```math
T_i(X)=\sum_{j'}\Big(\sum_r\tilde{\upsilon}_r\tilde{\mathsf{t}}_r+\tilde{M}\Big)(\rho_{<i},X,j'),
```

where $\tilde{M}$ extends $j\mapsto M[\ell+j]$. The prover sends $T_i[0]$ and $T_i[2]$, and receives $\rho_i\in L$. The claimed value becomes $`Y_i=T_i[0]+\rho_i(Y_{i-1}+T_i[2])+\rho_i^2T_i[2]`$. At the end each row has a single weight, and the prover sends the combination $`V=M+\sum_r\tilde{\upsilon}_r(\rho)P_r`$, in a format that enforces degree at most $d$. The verifier checks that

```math
\sum_j\mathrm{eq}(\rho,j)\,V[\ell+j]=Y_{\kappa}.\qquad(*)
```

**Step 7: the opening.** The challenge is a set $J$ of $\ell$ positions. For each $p\in J$, the verifier reads column $p$ and checks that

```math
R(\xi_p)=\bar{\mathsf{c}}_p+\Gamma\mathsf{c}_p,\qquad V(\xi_p)=\mathsf{c}_p^M+\sum_r\tilde{\upsilon}_r(\rho)\,\mathsf{c}_{p,r},
```

where $`\mathsf{c}_p^M\in L`$ is the column's value for $M$.

A value that a check determines need not be sent. If no $\rho_i$ is zero, $`(*)`$ determines $V[d]$. The checks of step 7 determine $`\mathsf{c}_p^M`$ and $`\bar{\mathsf{c}}_p`$, so only $n_r$ symbols of each column are sent. Two more liberties change no proof. A $\tau$ without gates may be dropped, and constants may pass through steps 5 and 6 as public rows, which the verifier evaluates at $\rho$ in $`(*)`$.

Completeness is perfect: when all messages are true, each error in the proof of Theorem 1 stays zero.

## 3. Knowledge soundness

A cheating prover can commit to anything. So in this section a *commitment* is any family of columns on a set $\mathcal{C}$ of positions. The other positions are *erased*, and the verifier rejects if it reads one.

### The degree test

A proximity test usually shows that the committed rows are close to codewords. Our degree is so low that we can ask for more, with the test of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573) (their Theorem 1). A union bound over all sets of $d+2$ positions shows that, for almost every $G$, the columns which the prover could open lie exactly on polynomials of degree at most $d$. In the short set there are about $2^{202}$ such sets, and one that lies on no such polynomials slips through with probability $2^{-320}$.

Given $\Gamma$ and $R$, call $p\in\mathcal{C}$ *passing* if $`R(\xi_p)=\bar{\mathsf{c}}_p+\Gamma\mathsf{c}_p`$. Call a set of positions *flat* if each of the $n_c$ coordinates of $`\mathsf{c}_p`$ agrees on it with a polynomial of degree at most $d$.

**Lemma 3 (counting).** Fix a commitment. Except with probability $\binom{N}{d+2}|\Sigma|^{-\eta}$ over $G$, the passing set is flat for every $R$ of degree at most $d$.

*Proof.* (a) For nonzero $v\in\Sigma^{n_c}$, the vector $\Gamma v$ is uniform. Indeed, let $r$ be the last index with $v_r\ne 0$. Then $`(\Gamma v)_e`$ is $`G_{e+r-1}v_r`$ plus terms in the $G_i$ with $`i<e+r-1`$. Fix every $G_i$ except $`G_r,\ldots,G_{r+\eta-1}`$. The map from these to $\Gamma v$ is triangular with diagonal $v_r$, and so is bijective.

(b) For a set $S$ of $d+2$ positions, let $`\iota_p=\prod_{p'\in S\setminus p}(\xi_p+\xi_{p'})^{-1}`$. Then $\sum\iota_pf(p)$ is the coefficient of $X^{d+1}$ in the interpolant of a function $f$ on $S$. So $S$ is flat if and only if $`v_S=\sum\iota_p\mathsf{c}_p`$ is zero. If $S$ passes for some $R$, then $`\Gamma v_S=\sum\iota_p\bar{\mathsf{c}}_p`$, an equation from which $R$ has dropped out. For $v_S\ne 0$ it has probability $|\Sigma|^{-\eta}$ by (a). Take the union over $S$.

(c) Sets of at most $d+1$ positions are flat. If every subset of $d+2$ positions in a larger set is flat, fix $d+1$ of its positions. Every other column lies on their interpolants, so the whole set is flat. ∎

Only (a) uses the distribution of $\Gamma$. For any distribution, over any finite field, the bound is $`\binom{N}{d+2}\max_{v\ne 0,u}\Pr[\Gamma v+u=0]`$, as in Theorem 1 of [Feneuil and Rivain](https://eprint.iacr.org/2025/1085)'s SmallWood. If flatness is asked only of passing sets with at least $A$ positions, the bound can be divided by $\binom{A-1}{d+1}$, by the count of [note 000005](../../../000005-pq-voprf/writeup/app/nizk.tex).

**The extractor** is given the commitment, $G$ and $R$. If at least $d+1$ positions pass and the passing set is flat, it interpolates the unique polynomials $`(P^{*},M^{*})`$. It reads the table $`\mathsf{t}^{*}`$ from their top coordinates and unpacks the wires $`\omega^{*}`$, which is always possible since packing is a bijection. This takes $O(N\eta(n_c+d)+Nn_cd)$ products in $\Sigma$.

### Round by round

Under Fiat–Shamir, a forger can redraw any one challenge as often as it can hash, so we need a small error in each round separately. This is the round-by-round soundness of [Canetti et al.](https://eprint.iacr.org/2018/1004) We call a prefix of the transcript *doomed* when the prover is on course to be rejected, or has already given the extractor a witness.

**Theorem 1 (round-by-round knowledge soundness).** Fix $y$ and a commitment. There is a set of doomed prefixes, which contains the empty prefix and whose other members end in a challenge, with two properties.

(i) A full doomed transcript is rejected, or its extracted wires $`\omega^{*}`$ satisfy $y$.

(ii) After a doomed prefix and any message, the next challenge leaves the set with at most the following probability.

| Challenge | Error |
|-|-|
| $G$ | $\binom{N}{d+2}/\vert\Sigma\vert^{\eta}$ |
| $\beta$ | $\mu/\vert L\vert$ |
| $b_0$ | $6/\vert L\vert$ |
| $b_i$ and $\rho_i$, for $i\ge 1$ | $2/\vert L\vert$ |
| $\chi$, $\delta_s$ and $(\delta_2,\theta,\theta')$ | $1/\vert L\vert$ |
| $J$ | $\binom{d}{\ell}/\binom{N}{\ell}$ |

*Proof.* The prefix $(G)$ is doomed unless $G$ is an exception of Lemma 3, and no extension of an exception is doomed. After $R$ there are three cases. If $`\omega^{*}`$ exists and satisfies $y$, all extensions are doomed. Failing that, if at most $d$ positions pass, all extensions are doomed except those in which all of $J$ passes, and the last line of the table bounds that event.

In the third case $`\mathsf{t}^{*}`$, $`M^{*}`$ and $`\Pi^{*}`$ are fixed before $\beta$, and a gate or some $\lambda_i$ fails. We evaluate all quantities on them, and for each message let $\Delta$ be the sent value plus the true one. We then follow an *error* $e$, the gap between the current claim and the truth. A prefix is doomed if its error is nonzero. Before the $\theta$ are drawn, it is also doomed if some $\lambda_i$ is nonzero, or if some $`\hat{a}_{\tau}`$ already sent is false. In each round, a nonzero error becomes a nonzero polynomial of low degree in the new challenge.

- **At $\beta$,** the error is $`(\Phi(h))_{h\in\mathbb{F}_4}`$. If S-box $(v,h)$ is wrong, Lemma 1 makes $\Phi(h)$ a nonzero multilinear polynomial in $\beta$, of degree at most $\mu$.
- **At $b_0$,** let $\Xi'$ have the coefficients $`\bar{m}_i+\zeta_i`$. The error is $`(\Phi+Z\,\Xi')(b_0)`$. This polynomial has degree at most 6, and is nonzero at an $h$ with $\Phi(h)\ne 0$.
- **At $b_i$,** let $\Phi_0=\Phi(b_0)$ and $\Phi_i=\Xi_i(b_i)$. Then $`\Phi_{i-1}=\Xi_i[0]+\beta_i(\Xi_i[1]+\Xi_i[2])`$, and hence $`\Phi_i=\Phi_{i-1}+(\beta_i+b_i)\Xi_i[1]+(\beta_i+b_i^2)\Xi_i[2]`$, which is where $\psi$ comes from. The error is $\Phi_i$ plus the part of $\langle\psi,\bar{m}+\zeta\rangle$ sent so far. It changes from $e$ to $e+(\beta_i+b_i)\Delta_1+(\beta_i+b_i^2)\Delta_2$, a polynomial in $b_i$ that is nonzero if $e\ne 0$.
- **At $\chi$,** we start from $`e=\sum e_{\tau}(A_{\tau}B_{\tau}+C_{\tau})+\langle\psi,\bar{m}+\zeta\rangle`$. The new error is $\chi e+\Delta c'$, which for $e\ne 0$ vanishes at one $\chi$. If all the $`\hat{a}_{\tau}`$ are true, it equals $`f_0+\Pi+\bar{y}_0`$, the error of claim 0. If one is false, the prefix stays doomed until the $\theta$.
- **At $\delta_s$,** the error $e$ of claim $s$ becomes $e+\varphi_s(\Delta)+\delta_s\Delta$, plus $`\sum\theta_{\tau}\Delta\hat{a}_{\tau}+\sum\theta'_i\lambda_i`$ when $s=2$. This is an affine function of the challenges. It is identically zero only if $\Delta$ and $e$ vanish and, when $s=2$, so do all the $`\Delta\hat{a}_{\tau}`$ and $\lambda_i$.
- **At $\rho_i$,** the error is $Y_i+T_i(\rho_i)$. The true previous sum is $T_i(0)+T_i(1)=T_i[1]+T_i[2]$, so the error becomes $\Delta_0+\rho_i(e+\Delta_2)+\rho_i^2\Delta_2$. This polynomial is nonzero if $e\ne 0$.
- **At $J$,** doomed means rejected. The true combination $`V^{*}`$ has $`\sum\mathrm{eq}(\rho,j)V^{*}[\ell+j]=T_{\kappa}(\rho_{\kappa})\ne Y_{\kappa}`$. So a $V$ that meets $`(*)`$ differs from $`V^{*}`$, and agrees with it at no more than $d$ points. For the verifier to accept, every $p\in J$ must pass. Its column then lies on $`(P^{*},M^{*})`$, and the second check forces $`V(\xi_p)=V^{*}(\xi_p)`$. ∎

The usual form of the definition follows by calling the extensions of an $R$ that yields a witness not doomed.

## 4. Simulation

The *view* is all that the prover sends: $R$, $\bar{m}$, $c'$, $\hat{a}$, $o$, the $T_i[0]$ and $T_i[2]$, $V$, and the $n_r$ row values at each $p\in J$. The *tape* is all the uniform choices that it makes in the commitment. We show that the view is exactly uniform, apart from the one relation $`(*)`$.

Most messages have a pad or mask of their own. The interesting ones are $c'$ and the column sumcheck, which share the pad row $\pi$. The mask $M$ cannot help them, since it is spent on hiding $V$. Worse, once $V$ is fixed, any change in $\pi$ forces a change in $M$, and if all entries of $\pi$ had the same weight the two changes would cancel in the sumcheck. This is why the weights $\alpha(j)$ vary. What survives of a change in $\pi_j$ has weight $\alpha(j)+\alpha(\rho)$, and that turns out to be enough for every value of $\rho$.

**Theorem 2 (exact simulation).** Fix $y$, satisfying wires $\omega$, any values of all the challenges, any view that meets $`(*)`$, and any values of the spares. Exactly $|L|^{k-2\kappa}$ tapes give that view and those spares. Hence, if each challenge is any function of the earlier messages, the following hold.

(a) The view has the same distribution whatever $\omega$ is. Each entry in its turn is uniform and independent of the earlier ones, except that $V$ is uniform subject to $`(*)`$.

(b) Given the view and $\omega$, the $`n_{*}`$ rows with spares have uniform values in each single column $p\notin J$, though not jointly over several columns.

*Proof.* We solve for the tape. The messages $\bar{m}$, $\hat{a}$ and $o_s$ fix the pads $\zeta$, $a$ and $\varpi_s$, since the values under those pads depend only on $\omega$, the challenges and $\hat{a}$. Choose any $\pi$. Now the table $\mathsf{t}$ is fixed. The values on $J$ fix each $u_r$, by interpolation at $\ell$ points. Then $V$ fixes $M$, and $R$ fixes $\Lambda$. What is left is the $L$-affine map

```math
\mathcal{T}:\pi\mapsto\big(c',\,T_i[0],\,T_i[2]\big)_{i\le\kappa}\in L^{2\kappa+1}.
```

By completeness, its image lies in the affine set cut out by $`(*)`$. We show from its linear part that it is onto that set.

Change $\pi$ by $\Delta\in L^k$, with $V$ fixed. This changes $M[\ell+j]$ by $\alpha(\rho)\Delta_j$, because $\alpha$ is its own multilinear extension. So it changes $T_i$ by

```math
\Delta T_i=\sum_{j'}\big(\gamma_i(X+\rho_i)+\alpha_i(j')\big)\tilde{\Delta}(\rho_{<i},X,j'),\qquad\alpha_i(j')=\sum_{s>i}\gamma_s(j'_s+\rho_s).
```

It changes $c'$, like $Y_0$, by $\Delta T_1(0)+\Delta T_1(1)$.

Vectors in $L^{2\kappa+1}$ correspond, linearly and bijectively, to chains of quadratics with $`T_{i+1}(0)+T_{i+1}(1)=T_i(\rho_i)`$. The changes that preserve $`(*)`$ are the chains with $`T_{\kappa}(\rho_{\kappa})=0`$. They form a space of dimension $2\kappa$, since we can choose $`T_{\kappa},\ldots,T_1`$ in turn, each with a given value at $\rho_i$. So it suffices to reach, for each $i$, every $\Delta T_i$ that is $X+\rho_i$ times a polynomial of degree at most 1, while $\Delta T_s=0$ for all $s>i$.

For $i=\kappa$, let $\tilde{\Delta}$ be any polynomial of degree at most 1 in $`X_{\kappa}`$. Then $`\Delta T_{\kappa}=\gamma_{\kappa}(X+\rho_{\kappa})\tilde{\Delta}(X)`$. For $`i<\kappa`$, take $`\tilde{\Delta}=(X_i+\rho_i)\,\varsigma(X_{>i})`$ with $\varsigma$ multilinear. The later rounds do not change, and

```math
\Delta T_i=(X+\rho_i)\Big(\gamma_i(X+\rho_i)\sum\varsigma+\sum\varsigma\alpha_i\Big),
```

with sums over the cube. Since $`\gamma_{i+1}\ne 0`$, the function $\alpha_i$ is not constant on the cube, so $(\sum\varsigma,\sum\varsigma\alpha_i)$ takes every value in $L^2$. Thus $\mathcal{T}$ is onto, and its fibers have size $|L|^{k-2\kappa}$.

(a) A view fixes its challenges, and a tape gives that view in the adaptive run exactly when it gives it under those fixed challenges. So all views that meet $`(*)`$ are equally likely. Since $\sum_j\mathrm{eq}(\rho,j)=1$, the relation $`(*)`$ always leaves $|L|^d$ values of $V$, so drawing the entries in turn is uniform on the same set.

(b) Given the view, the spares are uniform, and the other symbols of their rows are fixed. Let $`Z_J=\prod_{p'\in J}(X+\xi_{p'})`$. A row with the spare $`\mathsf{t}_{*}`$ is then $`\mathsf{t}_{*}Z_J`$ plus a fixed polynomial, and $Z_J(\xi_p)\ne 0$. ∎

Parts (a) and (b) also hold for a run that is cut short. Complete its challenges in any way that keeps $p$ out of $J$. Each view of the short run then extends to the same number of full views, and (b) holds for each of them. The theorem does need satisfying wires, so the signer recomputes $y$ and never takes it from outside.

## 5. The signature

We compile the proof as [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) do: the columns go in a Merkle tree, and the challenges come from a hash chain. Theorem 2 hides a single run, so a signer must never answer two sets of challenges from one tape. It therefore derives the tape from a secret and from every input that can influence the challenges. The same inputs then give the same signature, and any others give a fresh tape.

### The hash

We model the hash as a random oracle $H$ with long outputs, of which the first 256 bits are the *digest*. Its arguments are *points*, each an address and an input. The address says what role the point plays, such as "leaf $p$"; a nonce counts as part of the input. Every address, except those that derive keys, holds a format number that fixes all shapes and lengths.

A long input takes several points. We write $`H_{\mathsf{ad}}^{*}(head;x)`$ for the chain that cuts $x$ into pieces, in which point $i$ has address $(\mathsf{ad},i)$ and reads piece $i$ after the previous digest. The first point reads the 256-bit *head* in place of a digest.

The proofs in this section cover two *suites*, or ways to realize points.

- In **suite P**, a point is a whole unkeyed hash of at most 1,024 bytes, with its output read at an offset. The model is one ideal XOF, read in 64-byte blocks. The input starts with a constant 32-byte tag for the role and format. The place, round and nonce fix the offset, and no block belongs to two points, so points are independent. Each block read is a query, including those read for other uses of the hash.
- In **suite C**, a point is one compression, modeled as ideal. It takes a 64-byte piece, with the head or previous digest as its key.

Section 9 says what each assumes of BLAKE3.

### The scheme

The label $par$ names a parameter set, circuit and byte format from a fixed list, in which every circuit computes $F$. Each has its own 256-bit constant $gid$, which may be a digest as long as those on the list are distinct. The signer's other inputs have fixed lengths: the message $m$, the name $bid$ of its firmware build, and $aux$, which holds a digest of the request and optional noise. A longer message can be hashed first, at the price of that hash's collisions.

- **Keys.** The AES key $z$ and a second secret $z'$ are disjoint 256-bit outputs of points that have the seed as head and read the key's index. The public key is $pk=F(z)$.
- **Tape.** Let $`sid=H_{\mathsf{sid}}^{*}(gid;pk,m)`$ and $`tk=H_{\mathsf{tk}}^{*}(z';bid,gid,pk,m,aux,z)`$. In suite P, $tk$ takes one point, and the tape is its long output. In suite C, the tape is the long output of $`H_{\mathsf{tape}}^{*}(z';tk,sid)`$.
- **Tree.** Leaf $p$ is $`H_{\mathsf{leaf},p}^{*}(sid;\text{column }p)`$. It has no salt, and its first point reads the rows with spares. A node is one point, addressed by its place, on $sid$ and its children; the proof does not use $sid$ here. The root is $`rt=H_{\mathsf{root}}^{*}(sid;\text{top nodes})`$.
- **Chain.** Let $st_0=rt$ and $`st_i=H_{\mathsf{chain},i}^{*}(st_{i-1};\text{message},n_i)`$, where $n_i$ is a nonce and the message before challenge 1 is $(gid,pk,m)$. The last point of each link is its *challenge point*. Its output gives $g_i$ *grinding bits* and, from other bits, challenge $i$.
- **Nonces.** A nonce, or its challenge point, is *good* if the grinding bits are zero and the challenge meets a public condition. We require each $\rho_i$ to be nonzero, and $J$ to consist of valid, distinct positions whose paths need few siblings. The signer takes the least good nonce below a public bound, which fits the nonce's width and is fixed by $(bid,par)$. If there is none, it outputs $\bot$.
- **Signature.** The signature $\sigma$ consists of $rt$, the messages, the nonces, the row values on $J$ and the siblings, and is parsed injectively. The verifier recomputes the chain and requires good nonces. It derives $V[d]$, $`\mathsf{c}_p^M`$ and $`\bar{\mathsf{c}}_p`$, and hashes up to $rt$.

Two rules bind anyone who adapts this. Every field that the tree or chain reads must also be an input of $tk$, or one tape can be opened twice. And the chain must read the statement, either in the clear or through digests of $H$, because the doomed set depends on it.

Grinding divides a round's error by $2^{g_i}$, and we let $\varepsilon$ be the largest result over all challenges and all sets on the list. The error of $J$ depends on how positions are read from the hash: it is the largest probability of drawing valid positions that lie inside one set of $d$. That is $\ell!\binom{d}{\ell}2^{-n_b\ell}$ for $\ell$ fields of $n_b$ bits, and at most $(d/N)^{\ell}$ for one position in each of $\ell$ equal strata. Since all sets share the key, accepting a weaker set or a second suite lowers the guarantee for every key.

A verification makes $n_V$ queries. Let $n_S$ bound the number of addresses in a signing plus the expected number of nonces tried, $\sum_i1/\Pr[\text{a nonce for challenge }i\text{ is good}]$. So it also bounds a signing's expected queries.

### Unforgeability

**The game.** There are $U$ keys, derived from independent uniform 256-bit seeds, with any number of indices per seed. The seeds, $z$, $z'$, tapes and unopened columns are hashed nowhere else. The adversary gets every $pk$ and access to $H$. It makes *signing queries* $\mathrm{Sign}(i,bid,par,m,aux)$ with arguments of its choice, and wins with a valid $(par,pk_i,m,\sigma)$ that none of them returned. Since the signer has no state, resets and clones are just repeated signing queries, and a dead random generator is just constant noise.

**The build hypothesis.** The pair $(bid,par)$ determines the map from $(z,m,\text{tape},H)$ to the output. That map is the signer above, for some fixed way of reading the tape under which it is uniform, and $m$ is read once. Without this, two builds under one name could derive the same tape and open it differently.

Let $`\mathrm{Adv}_U^{\mathrm{ow}}(t)`$ be the probability of inverting, in time $t$, one of $U$ images $F(z_i)$ of independent uniform keys.

**Theorem 3 (multi-key strong unforgeability).** Take either suite, with $H$ ideal. Assume the build hypothesis, and that $`|\Sigma|^{n_{*}}\ge 2^{256}`$. Let a classical adversary run in time $t$, with $Q-n_V$ queries to $H$ (blocks of 64 bytes) and $q$ distinct signing queries. There is an inverter that runs it once, without rewinding, in time $`t'=t+O(Q)+q\,t_{\mathrm{sim}}+t_{\mathrm{ext}}`$, such that the adversary wins with probability

```math
\mathrm{Adv}\le\mathrm{Adv}_U^{\mathrm{ow}}(t')+Q\varepsilon+\delta_{\mathrm{col}}+\delta_{\mathrm{sim}},
```

where

```math
\delta_{\mathrm{col}}=\frac{Q^2+n_Sq(2Q+q)}{2^{257}},\qquad\delta_{\mathrm{sim}}=\frac{Q(U+q)+U^2}{2^{256}}+\frac{n_Sq^2}{2^{257}}.
```

Here $`t_{\mathrm{sim}}`$ counts the most queries that the nonce ranges allow one signing (their mean is at most $n_S$) and the field work of one verification, and $`t_{\mathrm{ext}}`$ is the extractor's time.

The four terms are four ways to win: invert $F$, draw a lucky challenge, find a collision, or meet one of the signer's secret points. The proof first signs without the keys. It then shows that a forgery either repeats a signature or has a root of its own, from which we extract a key.

*Proof.* We sample $H$ lazily, keeping a table of the points queried so far.

**Game 1** answers the signer's points for keys, $tk$ and tapes privately, from a second table that all signing queries share. **Game 2** also treats the leaves that way. At a new signing query it draws all the digests of the $N$ leaves privately, hashes the nodes and runs the chain. Only then does it enter in the table the points of the $\ell$ opened leaves, or none if the answer is $\bot$. It stops if such a point is already there.

The real game and Game 2 agree unless one of two things happens, and we bound both in Game 2.

1. Two seeds coincide, or two values of $z'$, or two private points of different signing queries that should differ.
2. The adversary, or the verifier of its output, queries a private point, either before the signing query or while the point is not entered.

By the build hypothesis, each new signing query has a fresh tape and a repeated one gets the stored answer. In Game 2, the root and the answers at all public points are independent of the tape. So the challenges are functions of the earlier messages, as Theorem 2 requires, and so are the least nonces and $\bot$.

A private point either has a uniform, unseen head or key, or is the first point of a leaf. In the latter case it reads the rows with spares. Their values are uniform before the signing query. For $p\notin J$ they stay uniform after it, by Theorem 2(b), since the run depends on the tape only through the view. A query names one address, at which at most $U+q$ such secrets are in use, and it hits each with probability at most $2^{-256}$. Earlier misses do not raise this, since in Game 2 nothing that the adversary sees depends on these secrets. Adding the coincidences gives $`\delta_{\mathrm{sim}}`$.

By Theorem 2(a), the view can be drawn from $pk$ alone, and it fixes the opened columns. So Game 2 runs without any $z$, and we stay in it from here on.

**Event Col** covers collisions, and digests that arrive after they were used. A *value* is the digest of a new point, or one that Game 2 draws for a leaf, except that challenge points give a value only when they are good. Its *type* is its address. A *slot* is an input field that the format fills with a digest, and its type is the address that should fill it. Col holds if a new value equals an earlier value or slot of its type.

A query brings one value and some slots, no two of the same type. So each pair of the adversary's queries costs $2^{-256}$. A signing query brings one value of each type, and fills its slots with values. Its value at a challenge point equals a given string with probability at most $2^{-256}/\Pr[\text{good}]$. So a signing query paired with a query, or with another signing query, costs $n_S2^{-256}$. The sum over pairs is $`\delta_{\mathrm{col}}`$.

**Reading back.** Call a point of a slot's type whose digest fills the slot a *preimage*, counting a challenge point only if it is good. Without Col, a slot has at most one preimage in the table. A slot that has none between signing queries never gets one, because signing queries are atomic and enter only digests that they drew themselves. So when a challenge point is first queried, we can try to follow its slots backward. Either it *reads back*, through good challenge points, to a unique $rt$, triple $(par,pk,m)$ and transcript prefix, with the root's points in the table and headed by the $sid$ of that triple; or it is never part of an accepted signature.

Likewise we read the tree down from $rt$, and erase a position if an entry on the way is missing, malformed or under another $sid$. The result is a commitment as in Section 3. It never changes after the adversary or verifier first makes a query with $rt$ in a slot.

**Event Luck** holds if a new challenge point, queried by the adversary or the final verifier, reads back, is good, and falls in one of two cases.

- (A) $rt$ is the root of a signing query in the point's format, the challenge is the last, and $J$ is the set that the signing query opened.
- (B) $rt$ is the root of no signing query in that format so far, the prefix is doomed, and the challenge leaves the doomed set.

The output is uniform and only one case can apply, so each query costs $\varepsilon$. For (B) this is Theorem 1, and for (A) it holds because a set of $\ell$ positions lies inside a set of $d$.

**The forgery.** Assume that neither event holds, and run the verifier on an accepted signature. Its opened columns are entries of the tree that we read.

Suppose first that $rt$ is the root of a signing query in this format. Then $sid$ is that query's, and so is $(par,pk,m)$. Every position outside that query's $J$ is erased, so it did not abort and the forgery has the same $J$. Its nodes and root were new points, since their children were new values, so anyone else's query that reads back to $rt$ came after it. As Luck does not hold, the forgery's last challenge point was queried by the signer. That point is good, so it is the one that the signer accepted. Reading back now gives equal messages and nonces, and unique preimages give equal columns and siblings. So $\sigma$ is the signature that was returned, and does not win.

Otherwise all the challenge points fall under case (B), even if $rt$ reuses subtrees of signing queries. The transcript stays doomed and is accepted, so Theorem 1 gives a $`z^{*}`$ with $`F(z^{*})=pk_i`$. ∎

The bound survives two changes to the game: the device may prove other things with the same key, and some seeds may be stolen.

**Corollary.** (a) *Other relations.* Let signing queries also run the proof of Section 2 on other circuits under the same $z$ and $z'$, in formats that have their own numbers, distinct $gid$, and 256 bits of spares in the first point of a leaf. Let the build hypothesis cover these formats, with the request in place of $m$, and take $n_S$ and $`t_{\mathrm{sim}}`$ as maxima over all formats. Suppose that the statement is computed from $pk$, the request and $H$, with these queries counted in $Q$. Suppose that the witness consists of $z$ and values computed likewise, that it satisfies the statement for every request that parses, that other requests are refused, and that $tk$ absorbs both in the clear. Then the bound of Theorem 3 stands for forgeries in the formats that compute $F$.

(b) *Theft.* Let the adversary steal seeds adaptively, and win only under a key whose seed is not stolen. Suppose that no signing reads more than $2^{120}$ points. Then

```math
\mathrm{Adv}\le U\,\mathrm{Adv}_1^{\mathrm{ow}}(t'')+Q\varepsilon+\delta_{\mathrm{col}}+3\delta_{\mathrm{sim}},
```

where $t''$ also counts real signings and $2U$ encryptions.

*Proof.* (a) Addresses name the format, so tapes are fresh and no forgery reads back to one of the new signing queries. Theorem 2 simulates them.

(b) We cannot tell in advance which seeds will be stolen, so we simulate one seed at a time. Define Col in the real game, over the types that a verifier reads; the count is the same. For each seed $j$, let Game $2_j$ treat the points and signing queries of that seed as Game 2 does, and run the other signers on the table. It equals the real game until $j$ is stolen or one of its private points is met. We count only up to that moment. The inverter stops if $j$ is stolen, since no forgery under $j$ can then win.

Each pair of a point and a secret of $j$ is the first meeting with probability at most $1/(2^{256}-Q-2^{120}q-2U)$, since each earlier point of the adversary, of a signing or of a key's derivation rules out at most one value of the secret. This is below $1.5/2^{256}$, since the bound is vacuous once $Q$, $q$ or $U$ reaches $2^{129}$. Here the points under one head of another seed count once. The expected numbers of pairs up to the stop are those of the real game. In the sum over $j$, a pair with a point of the adversary counts once, for the seed whose secret it is, and a pair of points of two seeds counts once for each. This gives $`3\delta_{\mathrm{sim}}`$.

If a $pk$ of $j$ equals one of another seed, the inverter already holds a preimage. Otherwise we charge Luck only for points that read back to a $pk$ of $j$, and the expected numbers of these sum to at most $Q$. A forged root is then not the root of another seed's signing query, and the two cases follow as before. Sum over $j$, with the last part of Lemma 4. ∎

### One-wayness of the key map

It remains to show that $F$ is hard to invert if AES-256 is a PRP. The usual argument runs the inverter on the oracle's answers, and declares "cipher" if it succeeds. That is not enough here, because there are as many keys as pairs of blocks, so even a random pair may well have a preimage. But if an inverter succeeds on random pairs with some probability, then on real pairs it returns the very key that was used with about the same probability. A third block detects that.

**Lemma 4 (one-wayness from three fixed points).** Let the cipher $\mathcal{E}$ have $2b$-bit keys and $b$-bit blocks, with $b\ge 3$. Let $c_0,c_1,c_2$ be distinct blocks, and $`F(z)=\mathcal{E}_z(c_0)\Vert\mathcal{E}_z(c_1)`$. An inverter with success probability $\epsilon_1$ gives PRP distinguishers $`\mathcal{D}_2`$ and $`\mathcal{D}_3`$, which query only these blocks and make at most three more encryptions, with

```math
\epsilon_1\le\mathrm{Adv}(\mathcal{D}_2)+\frac{\mathrm{Adv}(\mathcal{D}_3)}{1-2^{2-b}}.
```

Also, $`\mathrm{Adv}_U^{\mathrm{ow}}(t)\le U\,\mathrm{Adv}_1^{\mathrm{ow}}(t+2U)`$.

*Proof.* Let $\mathcal{Y}$ be the set of pairs of distinct blocks, so $|\mathcal{Y}|=2^{2b}(1-2^{-b})$. Let $P(y)$ be the probability that the inverter returns a valid preimage of $y$, and $\bar{P}$ its mean over $\mathcal{Y}$. The distinguisher $`\mathcal{D}_2`$ reads $y$ at $c_0$ and $c_1$, and accepts if the inverter's $`z^{*}`$ has $`F(z^{*})=y`$. Its advantage is $\epsilon_1-\bar{P}$.

The distinguisher $`\mathcal{D}_3`$ also requires $`\mathcal{E}_{z^{*}}(c_2)`$ to be the oracle's answer. Given the cipher, it accepts at least when $`z^{*}=z`$, which has probability

```math
2^{-2b}\sum_z\Pr[z^{*}=z\mid F(z)]=2^{-2b}\sum_yP(y)=\bar{P}(1-2^{-b}).
```

Given a random permutation, it accepts with probability at most $\bar{P}/(2^b-2)$. So $`\mathrm{Adv}(\mathcal{D}_3)\ge\bar{P}(1-2^{2-b})`$. For $U$ images, plant the one to be inverted at a random place among the others. ∎

With keys of $2b-64$ bits, as in AES-192, the same count gives $\bar{P}\le 2^{-63}\epsilon_1$, so two blocks suffice.

### The numbers

Over the denominator $2^{256}$, the terms $`\delta_{\mathrm{col}}`$ and $`\delta_{\mathrm{sim}}`$ add up to $Q^2/2+(Q+U)U+(n_S+1)Qq+n_Sq^2$. The two sets of Section 9 have $\varepsilon\le 2^{-128}$, and [exact counts](../../code/signing/aes-proof-signature/counts/nonces.py) give $`n_S+1<2^{15}`$ in both suites. A signing makes at most $2^{25.1}$ queries, with every search run to the end of its range, and the field work of a verification or an extraction is far below $2^{25}$ products. With these values, Theorem 3 and Lemma 4 give the main theorem.

Take $U=2^{30}$ keys with $2^{64}$ signatures each, so $q=2^{94}$. [We compute](../../code/signing/aes-proof-signature/bounds/classical.py) that the oracle terms are about

```math
2^{-53}+Q\,(2^{-128}+2^{-147})+Q^2/2^{257}.
```

They reach 1/2 at $Q=2^{126.7}$, and 1 at $Q=2^{127.5}$. There is no cap on the signatures under one key, though the bound becomes vacuous at $q=2^{120.5}$ in all.

**What the key needs.** Our reduction loses a factor of $U$, so to certify 128 bits over $2^{30}$ keys from a single-key game it needs keys of at least 158 bits, or 159 with the factor 2 of Lemma 4. The table gives the classical level $`\log_2(t/\mathrm{Adv}_U^{\mathrm{ow}})`$ that it certifies for several key maps, at $U=2^{30}$.

| Key map | S-boxes | Bytes of $pk$ | From a single-key game | For an ideal cipher |
|-|-|-|-|-|
| AES-128, one fixed block | 200 | 16 | 97 (PRP) | 97 |
| AES-128, a random block per key | 200 | 32 | 97 (one-wayness) | 127 (sketch) |
| AES-192, two fixed blocks | 389 | 32 | 162 (PRP) | 162 |
| **AES-256, two fixed blocks** | 473 | 32 | 225 (PRP) | 225 |

In the second row each key draws its own block, which is half of its $pk$. S-boxes that two blocks share are counted once. For $n$-bit keys, the fourth column assumes an advantage of at most $t/2^n$ in the PRP game, or $2t/2^n$ in the one-wayness game, where a second key also wins. The first row uses the proof of Lemma 4 with one block. The biclique attacks of [Bogdanov, Khovratovich and Rechberger](https://eprint.iacr.org/2011/449) are a little faster than trying every key, but need at least $2^{40}$ chosen blocks, where these games give at most three. The variants of [Bogdanov, Chang, Ghosh and Sanadhya](https://eprint.iacr.org/2014/932) make do with so few, and would take 1 to 1.4 bits off the fourth column.

For an ideal cipher and $Q_E$ queries to it, the map of Lemma 4 has $`\mathrm{Adv}_U^{\mathrm{ow}}\le U(Q_E+1)(2^{-2b}+1/|\mathcal{Y}|)`$, since the adversary meets only independent permutations until it queries some $z_i$. With a block per key, the sketch is that a query tests only the one public key that its input or output names, and wins with probability about $2/2^n$. The last column is a heuristic about $F$ alone, since under related keys AES-256 is known to differ from an ideal cipher ([Biryukov, Khovratovich and Nikolić](https://eprint.iacr.org/2009/241)).

By that sketch, AES-128 with a block per key would already match the oracle terms if it were an ideal cipher. Paying 473 S-boxes in place of 200 buys a weaker assumption, and not a higher classical level. The longer key also leaves room for the reduction's running time. Simulating $2^{94}$ signatures takes about $2^{110}$ table lookups and products on average, and fewer than $2^{120}$ with our nonce ranges. At $2^{120}$, the single-key games give nothing for AES-128, a key term of $2^{-42}$ for AES-192, and $2^{-105}$ for ours. So AES-192 would do for these classical bounds. We take 256 bits, the size of a key in [profile P1](../../conventions.md#security-bounds), which is the security target for our parameters.

The key term does not grow with the number of signatures, apart from the reduction's time. FAEST differs here. Each of its signatures hides more than a hundred AES keys in its trees of seeds, so a proof from single-key security loses about 70 bits over $2^{64}$ signatures. [Note 000006](../../../000006-faest/README.md#multi-key-security-of-aes) shows that, at 128 bits and for $2^{64}$ trees, a natural class of classical black-box proofs from single-key security alone must lose about 45 bits or more or have a large additive term, and assumes multi-key security instead. For an ideal cipher and classical attackers, it proves that FAEST's random IV holds the gain from many keys to a factor of about two. Our signer uses AES only in $F$. Its per-signature secrets, the tapes and the unopened columns, are inputs of the ideal hash, and the same search over many targets appears as the term $Q(U+q)/2^{256}$, which their 256 bits absorb.

These figures count precomputation in $t$. [Bernstein and Lange](https://eprint.iacr.org/2012/318) point out that $t/2^n$ is the wrong shape for non-uniform attackers, whose precomputation is free. With $\sqrt{t/2^{256}}$ in its place, our key term is still only $2^{-33}$ at $t=2^{127.5}$.

### What signatures reveal

The step to Game 2 is also a statement about privacy, and it holds even after the AES keys leak.

**Proposition 1 (simulation under key exposure).** The real game and Game 2 differ by at most $`\delta_{\mathrm{sim}}`$, for any $Q$, even if the adversary is given every $z_i$. So signatures show nothing beyond $(par,pk,m)$, which signing queries are repeats, and what nonces and refusals show of the nonce bound.

*Proof.* That step uses neither Col nor the secrecy of $z$. ∎

This bound is linear in $Q$, and rests on the seeds, $z'$, $tk$ and the spares having 256 bits. It reaches 1 near $Q=2^{256}/(U+q)$, which is $2^{162}$ at $q=2^{94}$. With 128-bit seeds, both this bound and that of Theorem 3 would reach 1 at $Q=2^{98}$.

The constant term is $2^{-54}$ at $q=2^{94}$. In suite P it falls to $2^{-196}$, because there two signing queries can clash only by matching in a whole column. That figure belongs to the ideal XOF. BLAKE3 carries only 256 bits from block to block. So even with an ideal compression, two requests to one key that differ only in $m$ share a tape, and open it twice, with probability about $2^{-255}$. Over $2^{64}$ requests to each of $2^{30}$ keys, that comes to [about $2^{-98}$](../../code/signing/aes-proof-signature/bounds/classical.out).

The proposition does not hide $pk$, and a public key that is shown or guessed links its signatures. But the keys of one seed are independent in Game 2, so they cannot be linked to each other until the seed is stolen.

## 6. Binding

Unforgeability is about honest keys. On a ledger an attacker can also make keys of its own, and might look for one under which someone else's signature verifies. [Cremers et al.](https://eprint.iacr.org/2020/1525) define several properties that rule out such tricks. What helps us is that a signature begins with its root $rt$, which is a hash of $sid$, and so of the public key and the message.

**Theorem 4 (binding).**

(a) *Exclusive ownership and message binding.* If one string $\sigma$ is valid for two different triples $(par,pk,m)$ and $(par',pk',m')$, with any keys, then the two verifications contain different points of $H$ with the same digest.

(b) *Possession.* In the game of Theorem 3, let the adversary output a tuple $(par,pk,m,\sigma)$ that no signing query returned, for any $pk$. Let the extractor read the tree from the queries of the adversary and of the verifier, run on this tuple and on every signature returned. The probability that the tuple is valid and yet the extractor finds no preimage of $pk$ is at most $`Q\varepsilon+\delta_{\mathrm{col}}+\delta_{\mathrm{sim}}`$.

(c) *Weak non-resignability.* Let $(m,hint)$ be drawn given $z$ and $z'$, but without access to $H$, and let $hint$ include $aux$. Suppose that $m$ can be guessed from $(z,z',hint)$ with probability at most $`\gamma_{*}`$, and that the formats never split $m$ between points. An adversary gets $z$, $z'$, $hint$ and the signature on $m$, but not $m$ itself, and makes $Q$ queries. It finds a key $pk'\ne pk$ and a signature $\sigma'$ that is valid on $m$ under $pk'$, for some $par'$, with probability at most

```math
Q\gamma_{*}+n_V(Q+n_S+n_V)/2^{256}.
```

*Proof.* (a) The root comes first in every format, so both verifications end at the same $rt$. Walk them back from there, through $sid$, to $(gid,pk,m)$. The first points at which they differ have the same digest.

(b) The proof of Theorem 3 extracts from a forgery without using that its $pk$ is honest. The table of Game 2 also holds the signer's nodes off the opened paths, but these lead only to erased leaves. Verifying a returned signature reads only points that are already in that table, and so adds nothing to $Q$. So the extractor reads the same commitment from the queries named, which have the same distribution in the real game and in Game 2, up to $`\delta_{\mathrm{sim}}`$.

(c) The signature depends on $m$ only through the outputs at points that contain $m$. Until the adversary queries such a point, we may answer them from a private table. Then all that it sees is independent of $m$ given $(z,z',hint)$, even if it guesses one of those outputs. So it queries one with probability at most $`Q\gamma_{*}`$. If it queries none, the verifier of $\sigma'$ computes a fresh $sid'$. This is new as a head, except with probability $(Q+n_S)/2^{256}$. The same holds for each digest along the root's points, and the last of them would have to equal the root in $\sigma'$. ∎

Part (a) needs only collision resistance, over address and input together. In suite P that is collision resistance of the ordinary 32-byte hash. So of the three parts, it alone survives when a circuit computes $H$. For an ideal hash and $Q$ queries in all, counting both verifications and any signer's, a collision has probability at most $Q^2/2^{257}$. For quantum queries the count of collisions in Section S2 gives about $6Q^3/2^{256}$, which [reaches 1/2](../../code/signing/aes-proof-signature/bounds/quantum.out) at $Q=2^{84}$.

Part (c) is for one signature. Take $n$ signatures on distinct messages, each as hard to guess given all the secrets and hints, and let the adversary name its target. Then the same proof gives at most $n$ times the bound.

Part (c) also has a quantum form, which we argue for suite P and the two sets of Section 9. With $Q$ quantum queries in $d_Q$ parallel layers, the square root of the adversary's probability is at most $`2\sqrt{d_QQ\gamma_{*}}+2^{-121}`$. To see this, give the adversary alone fresh outputs at the points that contain $m$. Its queries are then independent of $m$ given $(z,z',hint)$, so one-way to hiding (Sections 8 and S2) gives the first term. Now $sid'$ and the output of the first challenge point are uniform, and independent of each other, of $(par',pk',\sigma')$ and of $H$ at the other points. Fix $(par',pk',\sigma')$ and that output, in one of fewer than $2^{65000}$ ways. Then each value of $sid'$ leads to a point of its own for the root. So for each way, the probability that $2^{13}$ values or more give the root in $\sigma'$ is at most $`1/8192!<2^{-94000}`$ over $H$. Counting that event too, $\sigma'$ is valid with probability at most $2^{-243}$, which gives the second term. [Kulkarni and Xagawa](https://eprint.iacr.org/2024/1069) (Lemma 5.3) also use one-way to hiding, for the case without a hint.

The name in (c) comes from [Aulbach, Düzlü, Meyer, Struck and Weishäupl](https://eprint.iacr.org/2024/591), whose game gives the adversary neither a hint nor the secret key. Some restriction in (c) is unavoidable. [Don, Fehr, Huang and Struck](https://eprint.iacr.org/2023/1634) show that schemes like ours cannot be non-resignable if the hash is fixed, or if the hint may depend on the oracle. The usual case, in which $m$ is drawn or hashed with $H$, is open for our scheme; [Don et al.](https://eprint.iacr.org/2024/793) treat it for the generic transform of Cremers et al.

Signatures are not unique, since the key holder can use any tape and any good nonces. So $\sigma$ should not serve as an identifier, and it can carry a hidden channel. Nor do we show that $pk$ binds its secret key, and every preimage of $pk$ can sign. For an ideal cipher, Lemma 5.3 of [Chiang et al.](https://eprint.iacr.org/2025/113) gives a birthday bound on finding two.

## 7. Faults

Theorem 3 assumes that the device computes correctly. What if an attacker can glitch it? We give the problem and the shape of a defense here, and Section S3 of [the supplement on faults](aes-proof-signature-faults.md) has the rules and proofs.

### Two ways to lose the key

Let an attacker have our device sign the same request twice, with the same noise, and flip one bit in the Merkle tree the second time. The tape is unchanged, but the root is new and so is $J$. The two signatures almost surely show $d+1$ columns, which give $z$. This is the differential fault attack on deterministic signatures, which [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) demonstrate for lattice schemes.

The natural defense is to compute everything twice, in two *lanes*, and to refuse if they disagree. We call this *schedule S⁻*. But now the attacker forces one bit of $z$ to zero in one lane. If the device still signs, the bit was zero, and if it refuses, the bit was one. This is [Clavier](https://doi.org/10.1007/978-3-540-74735-2_13)'s ineffective fault attack, which [Dobraunig et al.](https://eprint.iacr.org/2018/071) extend to imprecise faults. Fresh noise does not stop it.

*Schedule S* aims to leave the attacker nothing to observe. It cuts signing into stages, and when the lanes of a stage disagree, it reruns that stage once. If there is only one fault in the run, the rerun is right. The device rechecks the bytes that it is about to send, and sends them at a time that depends only on the moment of approval and on the nonces, so that the rerun does not show.

### A model

We treat a run as a list of pieces of program, called *cells*, which a supervisor starts in turn. The adversary sees the bytes sent, the refusals and their times, and it resets the device and replays requests freely. It may cause one fault per run: one cell becomes any program that reads and writes the same places, or one stored word changes, or the supervisor runs honest cells in any order.

The model trusts the memory protection that confines each cell, a timer, a flag that records the wiping of memory, the stored code, tables and seed, and the screen and button by which the user approves. The time of an honest cell may depend only on *public words*. These are the inputs, $pk$, $\sigma$, the whole columns on $J$, the final digests of the leaves, the nodes and the states of the chain, as far as the run gets if a nonce search gives up. Theorem 3 still holds if signing queries return all of them, since Game 2 draws them without the key. Faults in the boot code, the screen or the button lie outside the model, and one fault there can sign a message that was never shown.

**Claim 1 (faults; parts (a) and (b) in sketch).** Take either suite with $H$ ideal and a classical adversary, and in (a) and (b) the model above with the full rules of Section S3. Count each approval as a signing query, count all the queries of faulted runs in $Q$, and add the time of all the runs to $t'$. Let $`\delta_{\mathrm{f}}=n_Sq(2Q+q)/2^{257}`$.

(a) In schedule S, except with probability $`\delta_{\mathrm{col}}=\delta_{\mathrm{f}}+Q^2/2^{257}`$, what the adversary sees of a run is a function of the fault and the public words, which takes the time of one run to compute. A run without approval shows only its inputs, or public words of an earlier approved run. The bound of Theorem 3 already pays for the term in $Q^2$, so $\mathrm{Adv}$ is at most that bound plus $`\delta_{\mathrm{f}}`$.

(b) In schedule S⁻, the adversary sees such a function, or $\sigma$, or a refusal, each at a time that the public words fix. Fix in advance a set of $\mathcal{B}$ patterns of refusals, and let the adversary win only if the pattern of its faulted runs lies in the set. Then $\mathrm{Adv}$ is at most $\mathcal{B}$ times the bound of Theorem 3, plus $`\delta_{\mathrm{f}}`$.

(c) Let $aux$ never repeat for the same key, $bid$, $par$ and $m$, though it may be known. Allow any number of faults that replace final leaf digests, nodes, outputs of the chain, nonces or the $\ell$ positions of $J$ by functions of earlier public words. Each value is replaced at most once, before its first use and alike in all lanes and reruns, and $sid$, $gid$, $tk$ and the inputs are never replaced. Then the bound of Theorem 3 holds for forgeries on a triple $(par,pk,m)$ that was never asked for.

Section S3 sketches (a) and (b) as Theorems A and C, and proves (c) as Theorem D. Suite P needs [two more rules](aes-proof-signature-faults.md#whole-hash-calls), because a whole hash call has a running state that a fault can alter.

Part (b) tolerates few refusals. At $q=2^{94}$, three refusals in $2^{20}$ faulted runs make its bound vacuous. Part (c) works because every run has a fresh tape, which is opened only once wherever a fault moves $J$. It needs state or a random generator in the device, and one more fault can make $aux$ repeat. Schedule S also stops at one fault, since a second can use up the rerun and bring back the refusals. A rerun would show in the supply current too, and we leave power analysis open.

### Our firmware

We built both schedules for an emulated Cortex-M4, schedule S for suite C only. They have no memory protection, timer or flag, so they do not meet the model. Against our firmware for S⁻, with the fast set and suite P, [three kinds of fault](../../code/signing/aes-proof-signature-blake3/device/faults.out) give the key.

- **One fault per run.** The pattern of refusals in 256 approved runs gives all of $z$. Our firmware for S does not refuse under this attack, but [the times of its 256 replies](../../code/signing/aes-proof-signature-flat-design/faults/sweeps.out) give the same bits.
- **Two equal faults.** The same fault in both lanes can pass their comparison. With a replay, the opened columns exposed at least some of the secret wires in 24 of 100 trials on the signer alone, and gave the key in [64 of 200](../../code/signing/aes-proof-signature-blake3/device/wallet_faults.out) in the wallet.
- **One lasting fault.** An instruction that is skipped every time it runs also affects both lanes. The firmware therefore has *self-tests*: it hashes its own code, tests its memory and computes a known answer. They stop most such faults, but at least one skip passes them and exposes wires on replay.

The device can also check the verifier's equations before it sends. That [raises the cost](../../code/signing/aes-signature-residue-tail/device/whole.out) from 110 to 113 million cycles in the short set, and from 63 to 66 million in the fast set. Then [no lasting skip](../../code/signing/aes-signature-residue-tail/device/frame_faults.out) of any of the fast signer's 12,345 instructions gave the key on our test request, but refusals and two equal faults still did. Section 7 of [the page on the second form](aes-signature-residue-tail.md) describes a firmware that comes closer to the model, and a glitch at reset that takes its seed.

## 8. Quantum queries

The proof of Theorem 3 looks at the adversary's queries for two purposes: to see that it misses the signer's private points, and to read its Merkle tree. A query in superposition cannot be looked at without disturbing it, but each step has a quantum counterpart.

For the first we use one-way to hiding, in the form of Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). It says that an oracle can be changed, almost unnoticed, on points that are hard to guess. For the second we use the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which keeps the table of queries in superposition. We measure that table only at the end, and read the tree from it, as [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) do. Theorems 1 and 2 involve no oracle, and serve unchanged.

Take the game and hypotheses of Theorem 3, with the short and fast sets in either suite, 256-bit messages and full nonce ranges. The adversary now makes $Q$ quantum queries, counting the verifier's, in $d_Q$ parallel layers. Its signing queries stay classical. There are $q\le 2^{94}$ of them, and at most $q_K$ under each of $U\le 2^{30}$ keys.

**Theorem 5 (strong unforgeability against quantum queries).** There is an inverter $\mathcal{I}$ that runs the adversary once, and has an oracle of its own, for $sid$ and the points that it need not record, such that

```math
\sqrt{\mathrm{Adv}}\le\sqrt{U\,\mathrm{Adv}_1^{\mathrm{ow}}(\mathcal{I})+\mathsf{f}+\mathsf{a}^2}+\mathsf{b},
```

where

```math
\mathsf{a}=\sqrt{6d_QQ(\varepsilon+q/2^{256})}+7\sqrt{Q^3/2^{256}}+2\sqrt{2^{11}qQ/2^{256}},
```

```math
\mathsf{b}=2\sqrt{d_QQ/2^{256}}\,(\sqrt{U}+4+2^8\sqrt{q}),\qquad\mathsf{f}=(2^{11}q^2+U^2+2n_V)/2^{256}.
```

**Theorem 6 (simulation under key exposure).** Let Game 2 overwrite a point where it would otherwise stop. Even if the adversary is given every $z_i$, the real game and Game 2 differ by at most

```math
2\sqrt{d_QQ/2^{256}}\,(\sqrt{U}+3)+(2^{27}qq_K+2U^2)/2^{256}.
```

Section S2 of [the supplement on hidden keys and quantum proofs](aes-proof-signature-hiding.md) proves both for suite C, and gives the inverter's cost. Section S13 of [the supplement on plain BLAKE3](aes-proof-signature-blake3.md) carries them over to suite P, and to devices that stop a nonce search early. The proofs need no property of $sid$, because the chain and $tk$ read the public key and the message in the clear.

### The oracle terms

The leading term is $6d_QQ\varepsilon$, inside $\mathsf{a}^2$, and it has the shape of Grover's search for a lucky challenge. With $d_Q=Q$, [we compute](../../code/signing/aes-proof-signature-hiding/quantum/oracle_terms.py) that the oracle terms reach 1/2 at $Q=2^{62.2}$ and 1 at $2^{62.7}$, against $2^{62.7}$ and $2^{63.7}$ in a search for a 128-bit secret. The constant 6 comes from our Lemma S2.2. For $d_Q=Q$, Theorem 2.4 of Don, Fehr, Majenz and Schaffner gives 10 in its place, and with it $2^{61.8}$ and $2^{62.3}$.

The bound of Theorem 6 reaches 1 at $2^{125}$ queries for one key, and at $2^{112}$ for $2^{30}$ keys. With $q=2^{94}$ and $q_K=2^{64}$, its constant term is $2^{-71}$. Its first term has no factor for $q$, because a query aimed at an unopened leaf must also match the rest of the column, which singles out at most six signatures (step 4 in Section S2). Like Proposition 1, it does not hide $pk$.

### The key term

The key term, $`U\,\mathrm{Adv}_1^{\mathrm{ow}}(\mathcal{I})`$, is an estimate. It matters more than it does classically, because this inverter is slow. To answer a query in superposition, it passes over a quantum record of the earlier queries and over a classical table of the signatures that it has issued. The second pass is not needed if it has *QRAM*, memory that it can read in superposition in one step. [Counted gate by gate](../../code/signing/aes-proof-signature-hiding/quantum/inverter_cost.py), in suite P and for $q=2^{94}$, the inverter adds $Q\,(2^{19.1}Q+2^{17.6}q)$ gates, and $2^{11.0}Q+2^{11.6}d_Q$ to the depth. With QRAM the term in $q$ vanishes. [Section S2](aes-proof-signature-hiding.md#the-inverters-cost) builds the circuits.

[Jaques, Naehrig, Roetteler and Virdia](https://eprint.iacr.org/2019/1146) (Table 12 of [the version on arXiv](https://arxiv.org/abs/1910.01700)) find that Grover's search for an AES-256 key needs gates times depth of about $2^{285}$. So we take the key term, heuristically, to be $2U$ times the inverter's gates times its depth, over $2^{285}$. Let a query cost the adversary depth $2^{11}$, and let its own gates be few beside the added ones. The *sequential* adversary makes its queries one after another. The *parallel* one has depth $2^{64}$, and so has time for $d_Q=2^{53}$ layers, and its oracle terms give 71.4 bits. The table gives [the results for suite P](../../code/signing/aes-proof-signature-blake3/quantum/oracle_terms.out).

| Setting | Sequential: key term at $Q=2^{62.2}$ | Bits from the whole bound | Parallel: key term at $Q=2^{71.4}$ | Bits from the whole bound |
|-|-|-|-|-|
| One key, $2^{64}$ signatures, no QRAM | $2^{-64.5}$ | 62.2 | $2^{-40}$ | 71.4 |
| $2^{30}$ keys, $2^{94}$ signatures, with QRAM | $2^{-36}$ | 62.2 | $2^{-10}$ | 71.4 |
| $2^{30}$ keys, $2^{94}$ signatures, no QRAM | $2^{-5}$ | 62.2 | vacuous | 65.2 |

So the key term decides the bound only for the parallel adversary in the last setting, where it is $Q^2/2^{131.4}$.

The estimate leaves out two costs. First, it prices a call of the inverter's own oracle as a call of $H$, so the assumption on AES is relative to that oracle. A pseudorandom function that is secure against quantum queries [could supply it](../quantum-proofs/quantum-oracle-kit.md), and would add its advantage. A function of bounded independence, as in [Zhandry](https://eprint.iacr.org/2012/076)'s simulation, needs no assumption, but it must also cover the calls of the simulated signers. Section S2 keeps their values in the table, so that they read only $sid$, and [estimates the cost](../../code/signing/aes-proof-signature-hiding/quantum/oracle_terms.out) in suite C. In the last setting it leaves 61.9 bits against the sequential adversary and 63.7 against the parallel one, and QRAM then gains almost nothing.

Second, the depth leaves out the wait for signatures. In the short set a simulated signing makes 28 calls in sequence (a leaf, seven nodes, the root and 19 challenges), so $2^{64}$ requests to a key, made one after another, take depth $2^{79.8}$. [With that added](../../code/signing/aes-proof-signature/bounds/quantum.out), the sequential key terms become $2^{-59.5}$, $2^{-31}$ and $2^{-0.4}$, and the last setting gives 61.2 bits. An adversary with that depth could make $2^{68.8}$ queries in sequence, where the oracle terms are already vacuous.

The quantum bounds for FAEST at the 128-bit level in [note 000006](../../../000006-faest/README.md#quantum-bounds) stay below 1/2, after $2^{64}$ signatures and under counting conventions that give QRAM and prover runs free, up to $2^{50}$ queries at best in its table (its proof paper gets $2^{53}$ with other values for the assumptions). Their main term is the pseudorandomness of a public key under a 128-bit secret, whereas our proof extracts the key, and our secrets and our one AES key have 256 bits (Section S2).

Quantum bounds are open for stolen seeds, other relations, possession (Theorem 4(b)), hidden keys, faults and signing queries in superposition. So is matching the cost of Grover's search when the attacker's depth is limited to $2^{40}$.

## 9. The instance

We now fix the fields, the circuit and the parameters, and see what the signature costs. The byte format is in Section S1 of [the supplement on hidden keys and quantum proofs](aes-proof-signature-hiding.md), and Section S13 adapts it to suite P.

### The fields

Let $`\Sigma=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$ and $L=\Sigma[Y]/(Y^2+Y+X^{61})$, so $\nu=6$ and $D=2$. Eight bytes $b_j\in E$ pack into the symbol $\sum b_jX^j$.

The signer evaluates its rows with an additive FFT. It uses a Cantor basis of $\Sigma$, which has $\varkappa_0=1$ and $`\varkappa_i^2+\varkappa_i=\varkappa_{i-1}`$. The evaluation points are $`\xi_p=\sum_ip_i\varkappa_i`$, where the $p_i$ are the bits of $p$, and the $`\mathsf{X}_i`$ are the FFT's polynomial basis. We take $w=\varkappa_8$ and $`\gamma_i=\varkappa_{i-1}`$, so that $\alpha(j)=\xi_j$.

### The circuit

Let $c_0=0$, and let $c_1$ differ from it in one byte. The difference takes two rounds to spread, so the two encryptions share 27 S-boxes. That leaves 473, counting the key schedule's. The wires are the 473 bytes $s_u+\mathtt{0x63}$, seven bytes for dummy gates with input 0, and the upper half of $z$.

The lower half of $z$ needs no wires. Once the S-box outputs are given, the key schedule is affine and can be run backward. The first block of $pk$ and the last round's S-box outputs give the last round key, and running back from there gives the lower half. The second block of $pk$ is checked by a single constraint $\lambda$, which packs 16 bytes injectively into $L$.

This circuit computes $F$. If the key schedule's gates hold, the 15 round keys are the schedule of the first two, since each of its steps is either used forward or solved backward. The other gates then run both encryptions, and the shared S-boxes have equal inputs in the two. The last round key forces the first output block, and $\lambda$ forces the second.

The wires pack into 62 symbols. With $\mu_1=5$, $\mu_2=2$ and $`n_{*}=4`$, the pads, the pad row and the spares take 66 more, which exactly fills 16 rows of $k=8$. A column has 23 symbols, the rows with spares first.

### The hash

Suite P is unkeyed BLAKE3, and we assume that the 64-byte blocks of its output, at any public offsets, act as a random oracle up to its 128-bit security level. [Gunsing](https://eprint.iacr.org/2022/283) supports this with a theorem on indifferentiability from a random oracle, for an ideal cipher and classical queries, that adapts to this output. Our bounds are stated for the ideal XOF itself. As [Chiesa and Orrù](https://eprint.iacr.org/2025/536) point out, indifferentiability alone does not carry over knowledge soundness or zero knowledge, which here are Theorem 4(b) and Proposition 1. For suite C, the function that we assume to be a random oracle is one BLAKE3 compression, keyed by public data or earlier outputs. [The page on hash modes](../systems/hash-modes.md) discusses both assumptions.

### The two sets

A leaf takes three hash calls and a node takes one. The tree stops at height $h_t$, and the root hashes the $N/2^{h_t}$ nodes there. A good $J$ needs at most $cap$ siblings, and the signer pads them with zeros to that length.

| | Short set | Fast set |
|-|-|-|
| Positions $N$; height $h_t$ | 3,328; 7 | 1,024; 6 |
| Columns opened $\ell$; $cap$ | 15; 107 | 20; 98 |
| Row length $k$; combinations $\eta$ | 8; 5 | 8; 5 |
| Grinding bits for $G$; for $J$ | 10; 6 | 0; 9 |
| Error of $G$ after grinding | $2^{-128.35}$ | $2^{-133.38}$ |
| Error of $J$ after grinding | $2^{-128.37}$ | $2^{-128.16}$ |
| Signature, bytes | 7,146 | 7,775 |
| Hash calls to sign | 19,300 | 5,500 |
| Hash calls to verify (in suite C) | 201 (197) | 222 (216) |
| [Carry-less 64-bit products](../../code/shared/aes-signer/suite-p/test.out) to verify | 35,173 | 37,498 |

The challenges $\beta$ and $b_0$ have three grinding bits, and the later $b_i$ and the $\rho_i$ have one. [We compute](../../code/signing/aes-proof-signature-hiding/second-implementation/errors.py) that every round then has error at most $2^{-128}$, as profile P1 asks. The short set gets by with six bits for $J$ because it reads each position from 12 bits of the hash, and needing all 15 to fall below 3,328 is worth another 4.5.

The counts of hash calls are [expected values](../../code/signing/aes-proof-signature/counts/nonces.out) for suite P, with first blocks cached, and [runs of the reference code](../../code/shared/aes-signer/suite-p/test.out) are consistent with them. [Signing](../../code/signing/aes-proof-signature/counts/times.out) in the reference code averages 2.8 ms for the short set and 1.1 ms for the fast set, and verification takes 0.14 or 0.15 ms. The times were measured on one core of a 2.9 GHz Ice Lake server, using a standard hash library.

The signer runs out of nonces with probability below $2^{-250}$. Our device stops its long searches at about 28 times their mean length, and [so fails](../../code/signing/aes-proof-signature/counts/nonces.out) with probability $2^{-39.4}$ in the short set and $2^{-41.7}$ in the fast set. A failure repeats on the same inputs.

### On a device

We ran suite P under schedule S⁻ on an emulated Cortex-M4, both [alone](../../code/signing/aes-proof-signature-blake3/device/run.out) and in [a wallet firmware](../../code/signing/aes-proof-signature-blake3/device/whole.out) with the self-tests of Section 7. With the challenges and one public message fixed, [the execution trace](../../code/signing/aes-proof-signature-blake3/device/faults.out) was the same for four keys in the short set and for five in the fast set. The cycles below are emulated, except that the cost of the nonce searches is computed. They assume flash without wait states, and slow flash multiplies them by 1.3 to 1.4.

| Millions of cycles | Short set | Fast set |
|-|-|-|
| Signer alone, mean | 88 | 41 |
| Wallet firmware, mean | 110 | 63 |
| Wallet firmware, 99th percentile | 150 | 72 |
| Wallet firmware, with searches at their limits | about 490 | about 140 |

The wallet firmware takes 92 kB of flash, and 23.7 or 25.0 kB of RAM. Section S11 of [the supplement on the device](aes-proof-signature-flat-design.md) describes it for suite C, and Section S13 for suite P.

### In a circuit

[The recursive design](../systems/recursive-design.md) checks signatures inside hash-based proofs that anyone can merge. In its 81 kB variant, one recursive step holds 3,903 hash calls. We wrote our verifier as a circuit for such a step.

Much of the verifier's arithmetic goes into the weights $`\upsilon_{r,j}`$, which come from the wiring of AES and the descent. In the circuit, the host supplies the final weights of the rows and proves them correct in 21 further rounds. All the signatures in a step share the challenges of those rounds, so the wiring and the descent are paid for once. The circuit also checks a relaxed verifier, in which each column brings its own path and there is no cap on siblings. Signatures are malleable there. For classical forgeries on new messages, Lemmas S4.1 and S4.2 of [the supplement on faults](aes-proof-signature-faults.md), with Corollary S4.3, keep the bound of Theorem 3. Section S13 carries them over to suite P.

Those lemmas treat the hash as an oracle, while the circuit computes it. So inside a proof we assume that the signature, with the host's rounds, is unforgeable with the real hash, which Fiat–Shamir does not guarantee in general ([Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). As for any signature checked in a proof, we also assume extraction from a prover who has been given signatures ([Fiore and Nitulescu](https://eprint.iacr.org/2016/112)).

[A circuit for $n$ signatures](../../code/signing/aes-proof-signature-blake3/circuit-p) takes about $21+219n$ hash calls with the short set and $21+250n$ with the fast set, however many of the $n$ are used. One short signature also takes 2,042 multiplicative and 873 linear constraints. The last step of the host's proof spends [about half its calls](../recursion/self-verifying-proof-format.md) on verifying the step before it, and has room for one signature of the design's own signer, [our 29 kB SPHINCS+C variant](recursive-hash-signer.md), at [1,663 calls](../../code/signing/recursive-hash-signer/signer.out). Seven short signatures take 1,554 calls and fit in its place, so the proof does not grow. The host therefore gains when an account has several signers. With one, the step has the same size under either scheme.

That the circuit expresses the relaxed verifier is tested, on honest and on forged signatures, and is not proved.

### Other signatures

The table compares signers on the same emulator. Each computes its signature twice, without self-tests.

| Signature | Bytes | Hash calls in our circuit | Millions of cycles |
|-|-|-|-|
| **This one, short set** | 7,146 | 240 | 88 |
| **This one, fast set** | 7,775 | 271 | 41 |
| [Our AES line signature](aes-line-signatures.md) | 11,055 | 174 | [72](../../code/signing/aes-line-signatures/device/run.out) |
| [Our 17 kB SPHINCS+C variant](stateless-hash-signer.md) | 16,736 | 1,348 | [223](../../code/signing/stateless-hash-signer/device.out) |
| [Our 29 kB SPHINCS+C variant](recursive-hash-signer.md) | 29,436 | 1,663 | [301](../../code/signing/recursive-hash-signer/device.out) |
| [The narrow set](hash-signer-many-keys.md) of the 29 kB variant | 21,684 on average | 1,350 | [235](../../code/signing/hash-signer-many-keys/narrow) |
| SLH-DSA-SHA2-128s | 7,856 | (2,126) | [6,779](../../code/shared/slh-signer/run.out) |
| SLH-DSA-SHA2-128f | 17,088 | (6,196) | [327](../../code/shared/slh-signer/run.out) |

The figures in parentheses are [Saarinen](https://eprint.iacr.org/2024/367)'s counts of hash evaluations outside a circuit, some of which take several compressions. The first two rows include two calls that tie the signature to the proof's statement, which the line signature's count leaves out.

**Hash-based signatures** have the stronger argument, since their reductions need no oracle in the circuit. Our SPHINCS+C variants also sign in 4.5 to 6 kB of RAM, against 23 or 24 kB for this signer alone. For an ideal hash, the classical bound of the 29 kB variant reaches 1 at $2^{152}$ queries. So the fair comparison is with the 17 kB variant or the narrow set, at $2^{127}$ and $2^{127.9}$ against our $2^{127.5}$. In the wallet firmware the 29 kB variant takes [317 million cycles](../../code/systems/recursive-design-specification/firmware.out), about three times as many as the short set and five times as many as the fast set. It spends nearly all of them hashing, so a hardware hash unit would shrink our lead, to a factor of between 1 and 2 by the estimate in Section S11.

**The line signature** is another proof of knowledge of an AES secret, with fewer hash calls and rounds and less memory. Its secret has only 128 bits, and its reduction loses a factor of the number of keys. So over $2^{30}$ keys its bound reaches 1 at about $2^{96}$ work or $2^{88}$ signatures. With a 256-bit cipher its page computes 19.7 kB and about 300 calls.

**ML-DSA** is as small or smaller. A key and a signature take 3.7, 5.3 or 7.2 kB in ML-DSA-44, -65 and -87 (FIPS 204). The first is the nearest to our level, and is much lighter on the device. It signs once in 12 million cycles and 5 kB of RAM on a real board, as tabulated by [Benadjila and Feneuil](https://eprint.iacr.org/2026/078). The last is in NIST's category 5. In the wallet firmware, with the hash signer's checks against faults, [the three take](../../code/signing/stock-mldsa-proof/device/run.out) 28, 47 and 66 million cycles per approval, in 10 to 16 kB of RAM, against this signature's 110 or 63 million. We verify ML-DSA-87 in [a proof of its own](stock-mldsa-proof.md).

**FAEST** is shorter, and asks more of its verifier. Its 128-bit sets are the ones to compare with, since our round errors are $2^{-128}$ despite the longer key. They have 3,466 to 5,170 bytes in [version 3](https://faest.info/faest-spec-v3.0.pdf), down from 3,906 to 5,924 in the version of [Baum et al.](https://eprint.iacr.org/2026/164) [Note 000011](../../../000011-bitcoin-upgrade/appendices/j-measurements.md#timings) times version 3 on a server core, where the fast sets verify in 0.3 to 0.45 ms and the small ones in 2 to 3 ms. [Aranha et al.](https://eprint.iacr.org/2025/1261) ran version 1.1 on a real Cortex-M4, in a compact, constant-time implementation. One signing takes 158 or 187 million cycles with the fast sets, in 31 or 43 kB.

Under other assumptions, [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) sign with version 2 of MQOM on a real board. Their faster sets have 4.0 to 3.3 kB, and take 38 to 77 million cycles in 10 to 12 kB of working RAM, or longer in under 6 kB. In version 3, the two sets that [note 000008](../../../000008-threshold-mpc-in-the-head/README.md#cost) implements have 3,316 and 2,932 bytes. The closest to our aim is CAPSS, by [Feneuil and Rivain](https://eprint.iacr.org/2025/061), which is designed to be verified in a circuit and builds on algebraic permutations. With Anemoi it has 9.5 to 15.5 kB and takes 24,000 to 35,000 R1CS constraints.

## 10. Hidden keys

If the host checks the signature inside its proof, it cannot finish proving until the device has signed. For [signing and proving in either order](../../goals.md#r6), the signature has to travel beside the proof, and then it must not show $pk$. So we let the device sign under a commitment to $pk$. The host separately proves that the commitment holds one of the account's keys, in a proof that we call the *link*. Neither reads the other's output.

The device's proof is good at AES, and the host's is good at hashes and field products, so each opens the commitment in its own way. Read $pk$ as an element of $L^2$, and hide it under a mask $\mathsf{g}\in L^5$. The commitment is $(\mathsf{u},\mathsf{w})$, with

```math
\mathsf{u}=\mathsf{pad}(\mathsf{s})+(\mathsf{g},\mathrm{Hk}_{\mathsf{n}}\mathsf{g})\in L^{10},\qquad\mathsf{h}=H_{\mathsf{pin}}^{*}(gid;\mathsf{u})\in L^4,\qquad\mathsf{w}=\mathsf{g}+(pk,\mathrm{Hk}_{\mathsf{h}}pk)\in L^5.
```

Here $`\mathrm{Hk}_x`$ is the Hankel matrix with entries $x$, the function $\mathsf{pad}$ stretches a 256-bit string $\mathsf{s}$, and $\mathsf{n}$ is a public constant, drawn once, uniformly and independently of $\mathsf{pad}$. Both parties derive $\mathsf{s}$ and $\mathsf{g}$ from a 256-bit random value in the host's request. The digest of the request in $aux$ is keyed by that value too, which keeps the tape secret from someone who has the seed.

The device proves that $\mathsf{g}$ is five AES-256 blocks under a fresh key, and that $pk=F(z)$. That takes 1,532 S-boxes and five constraints $\lambda_i$. The link treats $\mathsf{g}$ as an arbitrary string, and runs no cipher. The two must still agree on $pk$, by a count in the style of [Naor](https://doi.org/10.1007/bf00196774)'s commitment. The string $\mathsf{u}$ fixes the link's $\mathsf{g}$ before $\mathsf{h}$ is known. Each of the $2^{256}$ AES keys for the mask then opens $\mathsf{w}$ to a public key other than the link's with probability at most $2^{-384}$. This is Lemma 5 in Section S0 of [the supplement on hidden keys and quantum proofs](aes-proof-signature-hiding.md), which also gives the following theorem in full and proves it.

**Theorem 7 (hidden keys).** Take suite C, the build hypothesis and a classical adversary, with $H$ ideal and independent of $\mathsf{pad}$. Let verifiers accept one format with a hidden key.

(a) The adversary wins if it outputs a link witness for an honest $pk$, and a signature under the same commitment on a message that $pk$ never signed. It does so with probability at most the bound of Theorem 3 plus $(Q+q)2^{-128}+2^{-129}$.

(b) Let AES-256 be a PRP and $\mathsf{pad}$ a pseudorandom generator, and let the build names be fixed independently of $H$. Let each commitment have one signer and use an independent uniform random value from the host, and let the adversary have neither these values nor a link witness. Then commitments and $q\le 2^{128}$ signatures hide $pk$ computationally, apart from what they show of the nonce bound. The bound on the advantage grows with $q$, and holds even if the adversary has the seeds.

[The oracle terms](../../code/signing/aes-proof-signature-hiding/second-implementation/calls.out) of (a) give 125.9 bits at $q=2^{94}$, with a constant term of $2^{-34}$. The bound for (b) has the term $n_Sq^2/2^{256}$, so it is vacuous from [about $2^{121}$ signatures](../../code/signing/aes-proof-signature/bounds/classical.out) on. For $n$ commitments it loses a factor of $n$ on both assumptions and adds $10n/2^{128}$, which is $2^{-31}$ at $n=2^{94}$. The theorem speaks of a link's witness and not of its proof, so a ledger must assume that one can be extracted. Whoever proves the link learns $pk$. The independence of $\mathsf{pad}$ is a heuristic when only a tag separates it from $H$, and so is the whole theorem if a ledger later merges these signatures in a circuit. Theorem 7P in Section S13 of [the supplement on plain BLAKE3](aes-proof-signature-blake3.md) carries the theorem over to suite P, where (b) needs no condition on build names.

The short and fast signatures now have 8,909 and 9,458 bytes, and the commitment adds 240. In suite P, they take [about 257 and 271 hash calls](../../code/signing/aes-proof-signature/counts/calls.out) to verify, with eight more for the commitment. In our circuit the short one takes 312 in all, and the link takes 10. In suite C, [the signer alone](../../code/signing/aes-proof-signature-flat-design/device/run.out) takes 125 or 88 million cycles and 53 or 54 kB of RAM. [The wallet firmware](../../code/signing/aes-proof-signature-flat-design/device/whole.out) takes 182 or 145 million, in a build that trades time for memory and fits in 35 kB. Another signer of ours, [the key proof](signer-proof-payments.md), proves knowledge of a BLAKE3 preimage. It hides its key with 11,568 bytes and [about 330 calls](../../code/shared/key-proof/counts.out), and is lighter on the device. [Its wallet firmware](../../code/keys/hash-key-blinding/device/run.out) takes 94 million cycles in 16 kB, or 138 million if it too computes everything twice (Section S10). For an ideal hash and classical attackers, Proposition 3 of its page bounds forgery under hypotheses on the format, and Lean proves such a bound for its format on the test network, for uniform keys and mask secrets and with no bound on the time to find a collision.

## 11. Lean

[The Lean proofs](../../lean/signing/aes-proof-signature) check the interactive proof, over a fixed commitment with erasures. They prove Lemmas 1 and 3, Lemma 2 for linear maps, completeness, Theorem 1 for a uniform set $J$ and for positions read from fields of bits, and Theorem 2(a) and (b) for fixed wires and full runs with nonzero $\rho_i$. The values that are not sent are computed from those that are, by functions that do not depend on the wires. Lemma 4 is proved for one key, for any cipher of those sizes and for AES-256.

They also check the fields, packing and evaluation points of Section 9, and that its circuit can be satisfied exactly for the images of $F$. AES-256 is the definition of FIPS 197 in [note 000014](../../../000014-standards); the circuit accepts the wires computed by the reference code for one key.

One theorem, `aes_proof`, puts these together for each set, with coefficients that are fixed before the statement and laid out as in the byte format, though not written out as its weights. Every round has error at most $2^{-128}$ after grinding. Without the cap on siblings, a prover that commits to zeros, on a statement with no preimage, shows that the last error cannot be lowered to $2^{-129}$, and an honest table is accepted with probability at least $2^{-35}$ when no challenge is redrawn. For challenges that depend only on earlier messages and have nonzero $\rho_i$, what the honest prover sends is uniform for every key. A further theorem shows that any $d+1$ columns of an honest table determine the key.

These proofs stop before the hash, so they do not cover the Merkle tree, Fiat–Shamir or Theorem 3, nor the code. Section 9 of [the page on the second form](aes-signature-residue-tail.md) adds theorems for the byte format's weights, for runs that are cut short, and for an ideal oracle without a signer.

## 12. Prior work

Signing by proving knowledge of a cipher's key goes back to Picnic, by [Chase et al.](https://eprint.iacr.org/2017/279) For AES, BBQ, by [Delpech de Saint Guilhem, De Meyer, Orsini and Smart](https://eprint.iacr.org/2019/781), computes the S-box as an inversion of bytes, and chooses the key and the block so that no S-box has input zero. The line runs on through Banquet, by [Baum et al.](https://eprint.iacr.org/2021/068), Limbo, by [Delpech de Saint Guilhem, Orsini and Tanguy](https://eprint.iacr.org/2021/215), and Helium, by [Kales and Zaverucha](https://eprint.iacr.org/2022/588), to FAEST, which [Baum et al.](https://eprint.iacr.org/2023/996) built on VOLE-in-the-head. Our product check is that of Kales and Zaverucha's BN++, and our pair of equations for the S-box comes from [Baum et al.](https://eprint.iacr.org/2024/490)'s improvements to FAEST. Our key map is that of [Chiang et al.](https://eprint.iacr.org/2025/113)

The commitment owes most to [Feneuil and Rivain](https://eprint.iacr.org/2022/1407), who put the shares of an MPC-in-the-head signature in a Merkle tree and opened only a few. They developed the degree test by counting in [Threshold Computation in the Head](https://eprint.iacr.org/2023/1573) and [SmallWood](https://eprint.iacr.org/2025/1085), and built [CAPSS](https://eprint.iacr.org/2025/061) on it. [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125) use such commitments for threshold signatures, which with AES start at about 12 kB. The rows and columns are those of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). A variant, Ligero++ (Bhadauria, Fang, Hazay, Venkitasubramaniam, Xie and Zhang, CCS 2020), was suggested for signatures, and [the authors of Banquet](https://eprint.iacr.org/2021/068) report 224 kB for it with AES. Loquat, by [Zhang et al.](https://eprint.iacr.org/2024/868), is another signature with Merkle commitments that is meant to be verified in a circuit.

Masking a sumcheck with a random polynomial goes back to [Ben-Sasson et al.](https://eprint.iacr.org/2016/988) and [Chiesa, Forbes and Spooner](https://eprint.iacr.org/2017/305), and [Xie et al.](https://eprint.iacr.org/2019/317) made the masks small. Our first sumcheck is padded instead, following [Frigo and shelat](https://eprint.iacr.org/2024/2010). Our descent is related to the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504), whose message is linear in the degree of the field extension, and to the way in which [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) move a claim through a tower of cyclotomic rings.

Theorem 3 adds simulation to the argument of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) (Theorem 7.1), in the round-by-round form of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) (Theorem 8.6) and with grinding as in [Ben-Sasson](https://eprint.iacr.org/2021/582)'s ethSTARK. We derive the tape as [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) do to withstand resets. [Kulkarni and Xagawa](https://eprint.iacr.org/2024/1069) study strong unforgeability and the properties of Section 6 for MPC-in-the-head signatures. In these notes, [the page on inversion gates](../short-proofs/inversion-gates.md) uses the same pair of equations to make the prover as fast as it can.

## 13. Tests

[The reference code](../../code/shared/aes-signer) implements both suites and both sets. In our tests it accepts its own signatures, and rejects a flip in each byte, wire and input. It is not constant time. [A second implementation](../../code/signing/aes-proof-signature-hiding/second-implementation) of suite C, which we wrote from the byte format, gives the same signatures on the test inputs.

[This page's code](../../code/signing/aes-proof-signature) also runs the two algorithms in our proofs, on suite C. The simulator signs without a key by programming the hash, and the extractor recovers the key from an honest commitment with most of its columns erased or altered. Each succeeded in all of 40 runs. A small program checks the rank in the proof of Theorem 2, for every $\rho$, in fields of up to eight elements.
