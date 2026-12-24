# A batch prover for Keccak that commits only to the inputs

Tachyon, Zcash's proposed next protocol, [merges many wallets' proofs into one](../../07-recursion.md). An *aggregator* who does this for hash-based proofs, by proving that it verified them, has hundreds of hash calls to prove for each wallet proof. A thousand wallet proofs make hundreds of thousands of calls. How cheap can a call be in so large a batch?

We commit to the 1,344 input bits of each Keccak call, and to none of the 1,600-bit states that it passes through. As in the GKR protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396), the verifier starts from a claim about a random weighted sum of the output bits. A sumcheck turns that into a claim about the states one Keccak round earlier, and we call this step a *layer*. Layer by layer the claim travels back to the inputs, where the commitment settles it.

For a batch of a quarter of a million calls, the layers of a 12-round call are proved in roughly 1.0 µs, only around 40 times the time needed to compute the call. The commitment to the inputs, together with its opening, contributes another 0.5 µs. Excluded from these figures is the proof that the output of one call equals the input of the next.

## Keeping the work on bits and bytes

The difficulty is that Keccak works on bits, while challenges come from a field of $2^{128}$ elements. The first challenge of an ordinary sumcheck turns each pair of bits into a field element, so the prover's table becomes 64 times larger. Two ideas make the table shrink instead, and a third makes the weights cheap.

**Four calls share a byte.** To see how one product can compute several ANDs, encode two bits as the binary polynomial of degree at most 1 that takes those values at 0 and 1. The product of two such polynomials has degree at most 2, so it fits in $`\mathbb{F}_8`$ without reduction, and its values at 0 and 1 are the two ANDs. This is a *reverse multiplication-friendly embedding*, in the sense of [Cascudo, Cramer, Xing and Yuan](https://eprint.iacr.org/2018/429). Ours puts the same bit of four calls into one byte.

**128 bytes share a polynomial.** We interpolate through 128 such bytes, and let the challenge be a point at which to evaluate, as in [Gruen's](https://eprint.iacr.org/2024/108) *univariate skip*. One challenge now turns 512 bits into a field element, so the table becomes four times smaller.

**The weights are powers of one challenge.** The prover still has to add up bits with 128-bit weights. If 128 consecutive bits have the weights $\kappa,\kappa t,\kappa t^2,\ldots$, then their weighted sum is $\kappa$ times a polynomial in $t$ whose coefficients are the bits themselves. For almost any $t$ we can write $\kappa$ as a binary polynomial in $t$ too, and in that notation the whole sum is one carry-less product (Lemma 7). Keccak's linear map scrambles these weights, so each layer ends with a message that restores their form.

## What it gives

The protocol is an interactive oracle proof (IOP) for $J=512\cdot 2^n$ calls, linked into hash chains and Merkle paths. A call is SHAKE128, with 24 Keccak rounds, or TurboSHAKE128 of [Bertoni et al.](https://eprint.iacr.org/2023/342), with 12. After a small proof of work, each round of the IOP has knowledge error at most $2^{-128}$ (Theorem 1). A random oracle independent of Keccak makes the proof non-interactive, and our bound on its knowledge error reaches 1 at $2^{127.5}$ classical queries or $2^{62.3}$ quantum ones (Theorem 2).

The analysis needs that second hash. If the hash being proved is itself modeled as the random oracle, then any verifier that accepts honest proofs, and makes far fewer queries than there are calls, can be cheated. Proposition 3 shows this by an argument of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728). We intend BLAKE3 for the oracle. That is a heuristic, and it takes care, since [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) build circuits on which a GKR-based argument with Fiat–Shamir accepts false statements. Section E says what we rely on.

The costs of a batch of $2^{18}$ calls are listed below. Each time is a [mean taken on a single core](../../code/short-proofs/batch-keccak-prover/times.out) of an Intel Xeon 8488C, and the layer prover substitutes a placeholder for the Fiat–Shamir transcript.

| | 12 rounds | 24 rounds |
| --- | --- | --- |
| Proving the layers, per call | 1.02 µs | 2.06 µs |
| Committing and opening, per call | 0.49 µs | 0.49 µs |
| Computing a call with vector instructions | 0.027 µs | 0.052 µs |
| The layers' messages, for the whole batch | 138 kB | 277 kB |
| The opening, for the whole batch | 1.2 MB | 1.2 MB |

These times leave out the steps between the layers and the opening, which connect the calls and convert bits into words. Those steps run in a slow reference implementation. The theorems apply to hashes of single-block messages at one fixed length, and the proof is not zero-knowledge. The opening used here is simple and accounts for most of the size. For multi-block hashes, the layers are reused by the prototype we built for [batching proofs from many wallets](../recursion/cross-prover-batching.md), which pairs them with a shorter opening. That page's theorems cover its specification, from which the prototype departs (Section H there).

Keccacheck, by [Kostrzewa et al.](https://eprint.iacr.org/2025/1764), also leaves Keccak's rounds uncommitted. [Liu and Zhang](https://eprint.iacr.org/2025/594) and [Hu et al.](https://eprint.iacr.org/2025/717) adapt GKR to Boolean circuits, the latter by packing bits into univariate polynomials. [Holmgren and Rothblum](https://eprint.iacr.org/2022/994) used a first round of high degree earlier, as [Athamnah, Ron-Zewi and Rothblum](https://eprint.iacr.org/2025/1269) point out. [Wei et al.](https://eprint.iacr.org/2025/719) keep a sumcheck in a small prime field by coupling several instances in each round. Embeddings are used in proofs by [Delpech de Saint Guilhem, Orsini and Tanguy](https://eprint.iacr.org/2021/215) and by [Cascudo and Giunta](https://eprint.iacr.org/2021/694), and our [wide batch prover](../recursion/verifier-trace-batch-prover.md) applies this page's embedding to fully committed BLAKE3 calls. Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which supplies our Lemma 4, proves batches of hashes over binary fields, as do Flock, by [Bünz, Rothblum and Wang](https://eprint.iacr.org/2026/1329), and [Setty's](https://eprint.iacr.org/2026/1656) BinarySpartan.

## A. Definitions

### Fields and points

Let $`K=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$. A 64-bit *word* with bits $`W_{\beta}`$ is the element $`W=\sum_{\beta<64}W_{\beta}X^{\beta}`$ of $K$. Challenges come from the quadratic extension $F=K[Y]/(Y^2+Y+X^{61})$, which has $q=2^{128}$ elements. The polynomial is irreducible because $X^{61}$ has trace 1 over $`\mathbb{F}_2`$. It stays irreducible over extensions of $K$ of odd degree.

Put $\mathrm{eq}(r,u)=\prod_a(1+r_a+u_a)$, where an integer $u$ stands for its binary digits $u_a$. These weights sum to 1 as $u$ runs over the cube. The multilinear extension of a table $f$ is $\tilde{f}(r)=\sum_u\mathrm{eq}(r,u)f(u)$. To *fold* a table at $r\in F$ is to replace its halves $f',f''$ by $(1+r)f'+rf''$, which fixes one variable of the extension. We write $\langle\cdot,\cdot\rangle$ for the inner product.

We interpolate over subspaces of $K$. Define polynomials by $s_0=Z$ and $`s_{k+1}=s_k^2+s_k`$. Then $s_k=\sum_i\binom{k}{i}Z^{2^i}$ is additive and monic of degree $2^k$, and $`s_{64}=Z^{2^{64}}+Z`$ vanishes on $K$. So $s_1$ is a nilpotent map on $K$ with kernel $`\mathbb{F}_2`$, and $K$ has a basis $\omega_1=1,\omega_2,\omega_4,\ldots$ with $`s_1(\omega_{2^i})=\omega_{2^{i-1}}`$. Number the points of $K$ as $`\omega_x=\sum_ix_i\omega_{2^i}`$. The roots of $s_k$ are the first $2^k$ points. The products $N_k=\prod_as_a^{k_a}$ are monic of degree $k$, and so form a basis of the polynomials. This is the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), taken on the Cantor basis $\omega_{2^i}$.

The first 256 points are the subfield $\mathbb{G}$ of bytes. Its trace $`\mathrm{Tr}(u)=\sum_{j<8}u^{2^j}`$ is an $`\mathbb{F}_2`$-linear map from bytes to bits. The first 128 points are our interpolation domain $`\mathbb{D}=\{\omega_d:d<128\}`$. Its vanishing polynomial is $s=s_7$, and we put $L_d=s(Z)/(Z+\omega_d)$.

### Keccak

A state has 25 *lanes* of 64 bits, and $S(\lambda,\beta)$ is bit $\beta$ of lane $\lambda$. A *row* is five consecutive lanes, in the order of FIPS 202. One Keccak round is $S'=\chi(\mathsf{L}S)+\mathrm{RC}$. Here $\mathsf{L}$ is the $`\mathbb{F}_2`$-linear map made of the steps theta, rho and pi, and $\mathrm{RC}$ is the round constant, in lane 0. The only nonlinear step is

```math
\chi(b)_{\lambda}=b_{\lambda}+(1+b_{\lambda^{+}})b_{\lambda^{++}},
```

where $\lambda^{+}$ and $\lambda^{++}$ are the next two lanes of the row, cyclically. On a state, $\chi$ acts separately for each $\beta$. The formula makes sense for 25 elements of any ring, and we will apply it to polynomials. A *call* is $R$ Keccak rounds, with $R=12$ or $24$.

To work on 128 bits at a time, we cut each row into the *groups* of lanes (0,1), (2,3) and (4). We write $\lambda=(g,h)$ for lane $`h\in\{0,1\}`$ of group $g$.

### The relation

Think of a Merkle path with four children to a node. Each call's output must appear in one of four places in the next call's input, and two bits of the path select which. Our relation gives every call a *link* of this kind. For a hash chain the four places coincide, and for a root they lie in the public statement.

Calls are numbered $I=(i,d,e)$, where $`i<4`$ is the position in a byte, $`d<128`$ is the point of $\mathbb{D}$, and $`e\in\{0,1\}^n`$. So there are $J=512\cdot 2^n$ of them, and any dummy calls that fill the batch are linked too. The witness is a table $W$ of words, indexed by $`x\in\{0,1\}^m`$. The public description of a batch, its *index*, lists $n$, $m$, $R$ and the following.

- **Inputs.** A position $\mathrm{in}(I,\lambda)$ in $W$ for each lane $`\lambda<21`$.
- **Constants.** A *mask* $\mathcal{M}$ of pairs $(\lambda,\beta)$, which is the same for all calls and contains lanes 21 to 24, and constant bits $\mathsf{k}(I;\lambda,\beta)$ on it.
- **Links.** For $`\lambda,\iota<4`$, the name $`\pi_{\iota}(I,\lambda)`$ of a word of $W$ or of the statement. In both cases we write $`W(\pi_{\iota}(I,\lambda))`$ for that word.
- **Selectors.** Two bits $b_0(I)$ and $b_1(I)$, each either public or a named bit of $W$.

Call $I$ starts from $\mathsf{k}$ on the mask, and from bit $\beta$ of $W(\mathrm{in}(I,\lambda))$ elsewhere. When the mask sets the last four lanes to zero and supplies the domain and padding bytes, this is the standard hash of a one-block message of one fixed length. Let $\mathrm{Out}(I,\lambda)\in K$ be lane $\lambda$ of the output. The witness is *valid* if every 256-bit output equals the selected one of its four named values, that is, if for all $I$ and all $`\lambda<4`$,

```math
\mathrm{Er}(I,\lambda):=\mathrm{Out}(I,\lambda)+\sum_{\iota<4}\mathrm{eq}((b_0(I),b_1(I)),\iota)\,W(\pi_{\iota}(I,\lambda))=0.
```

The theorems hold for any index, including useless ones. A call ignores the bits of $W$ that lie under its mask, so a link or selector that names one gets a bit that need not equal the constant that the call used. And linking an output only to bits or words that are otherwise free constrains nothing. An application must derive the index itself, and reject any that fails to express its statement in these ways.

### Soundness

We use a form of the *round-by-round knowledge soundness* of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), which says that a prover without a witness must get lucky in some single round. Our form is weaker than theirs, since its extractor reads the whole transcript. A public-coin IOP has errors $(\varepsilon_i)$ if there are sets of bad challenges and a deterministic extractor $\mathcal{E}$ as follows. For each transcript prefix $\mathrm{tr}$ that ends with the prover's $i$-th message, the set $`\mathrm{Bad}_i(\mathrm{tr})`$ has density at most $\varepsilon_i$ in the $i$-th challenge space. A prefix includes the index, the statement and the prover's whole oracle. From every accepted transcript with no bad challenge, $\mathcal{E}$ returns a valid witness.

A round with $\mathsf{g}$ *ground bits* has $\mathsf{g}$ more uniform challenge bits, which must all be zero. This divides its error by $2^{\mathsf{g}}$. In the non-interactive proof, the prover meets the condition by *grinding*, that is, by trying nonces.

For the non-interactive proof, a finite list of *shapes* is fixed before the random oracle $\mathcal{H}$ is drawn. A shape fixes all the parameters of the protocol, which we list at the end of Section C. Keccak is the concrete function, and does not depend on $\mathcal{H}$.

In the *knowledge soundness game*, an adversary makes $q_A$ queries to $\mathcal{H}$ and outputs triples of an index, a statement and a proof. It wins if the verifier $V$ accepts a triple for which the extractor returns no valid witness. Against a classical adversary, the extractor reads the log of all queries. Against a quantum one, it simulates $\mathcal{H}$ by a compressed oracle, which keeps a database of queries in superposition (Section E), and measures the database after $V$ has run.

## B. Four algebraic lemmas

The first lemma lets the verifier read a polynomial's sum over $\mathbb{D}$ from a single coefficient.

**Lemma 1 (sums over the domain).** (a) The derivative $s'$ is 1. The $L_d$ are the Lagrange polynomials of $\mathbb{D}$, are monic of degree 127, and sum to 1. (b) For $`k<512`$, the sum $\sum_dN_k(\omega_d)$ is 1 if $k=127$, and 0 otherwise.

*Proof.* (a) Each $\binom{7}{i}$ is odd, so $`s=\sum_{i<8}Z^{2^i}`$ and $L_d(\omega_d)=s'=1$. The sum of the $L_d$ has degree below 128 and is 1 on $\mathbb{D}$. (b) For $k\ge 128$, either $s_7$ or $s_8=s_7^2+s_7$ divides $N_k$, which therefore vanishes on $\mathbb{D}$. Otherwise $N_k=\sum_dN_k(\omega_d)L_d$, and we compare the coefficients of $Z^{127}$. $\square$

The second is the embedding. It sends the all-ones vector to 1, so we can apply $\chi$ to bytes just as it is written, and recover the four results with the trace.

**Lemma 2 (embedding).** There are $v_i,\theta_i\in\mathbb{G}$, for $`i<4`$, such that $\sum_iv_i=1$, and $\mathrm{Tr}(\theta_iv_jv_k)$ is 1 if $i=j=k$ and 0 otherwise. With $\phi(a)=\sum_ia_iv_i$, all $`a,b,c\in\mathbb{F}_2^4`$ satisfy

```math
\mathrm{Tr}\big(\theta_i\,(\phi(a)+(1+\phi(b))\phi(c))\big)=a_i+(1+b_i)c_i.
```

*Proof.* Write $\mathbb{G}$ as the AES field, in hexadecimal, and take $v=(02,10,4\mathrm{d},5\mathrm{e})$, whose sum is 01. The squares are 04, 1b, fa, e4, and the products for $jk=01,02,03,12,13,23$ are 20, 9a, bc, bc, 97, 91. Parities under the four bit masks 87, 19, c9, 89 give linear forms with the required values. For example, 87 leaves 04, 03, 82, 84 of the squares and 00, 82, 84, 84, 87, 81 of the products, and only the first of these has odd parity. Every linear form is $u\mapsto\mathrm{Tr}(\theta u)$ for some $\theta$, and [computation](../../code/short-proofs/batch-keccak-prover/counts.py) confirms that here $\theta=(93,8\mathrm{a},\mathrm{da},7\mathrm{e})$. By bilinearity, $\mathrm{Tr}(\theta_i\phi(a)\phi(b))=a_ib_i$. The identity follows because $\phi(\mathbf{1})=1$, so that $\phi(a)=\phi(a)\phi(\mathbf{1})$ and $1+\phi(b)=\phi(\mathbf{1}+b)$. $\square$

Lemma 2 is the one statement of this page that is [proved in Lean](../../lean/short-proofs/batch-keccak-prover). There `ByteFieldEmbed.byte_field` shows that every field with 256 elements has a root $x$ of the AES polynomial $x^8+x^4+x^3+x+1$, and that these constants, read as polynomials in $x$, give the embedding there. Then `ByteFieldEmbed.chi_bit` derives the identity. The error counts of a layer, in the form that [the batching page](../recursion/cross-prover-batching.md) gives it, are proved one step at a time in [that page's folder](../../lean/recursion/cross-prover-batching/).

The third lemma restores the weights. An inner product is the constant term of a *Laurent polynomial*, one that may have negative exponents. With two entries,

```math
(U_0+U_1\mathsf{T}^{-1})(S_0+S_1\mathsf{T})=U_1S_0\mathsf{T}^{-1}+(U_0S_0+U_1S_1)+U_0S_1\mathsf{T}.
```

The prover sends the other coefficients, and the verifier evaluates at a random $t'$. The first factor is then a known scalar. So a claim with the arbitrary weights $U_0,U_1$ has become one with weights proportional to $1,t'$. We do this for all groups of lanes at once.

**Lemma 3 (reshaping).** Let $U$ and $\hat{S}$ be tables over $F$ indexed by $(\lambda,\beta)$. For each group $g$ put $`U_g(\mathsf{T})=\sum_{h,\beta}U((g,h),\beta)\mathsf{T}^{64h+\beta}`$, and define $`\hat{S}_g`$ likewise. Then $`\mathsf{h}(\mathsf{T})=\sum_gU_g(1/\mathsf{T})\hat{S}_g(\mathsf{T})`$ has exponents in $[-127,127]$ and constant term $`\mathsf{h}_0=\langle U,\hat{S}\rangle`$. For $t'\ne 0$,

```math
\mathsf{h}(t')=\sum_{\lambda,\beta}\kappa'_{\lambda}t^{\prime\beta}\hat{S}(\lambda,\beta),\qquad\text{where }\kappa'_{(g,h)}=U_g(1/t')\,t^{\prime 64h}.
```

*Proof.* Expand the products. The constant term pairs equal exponents. $\square$

The layers end in a claim about the bits of $W$, but the commitment is to its words. The last lemma bridges the two. From the 64 weighted sums $`\mathsf{s}_{\beta}`$, one for each bit position, the verifier can form $`\sum_{\beta}X^{\beta}\mathsf{s}_{\beta}`$, which is a weighted sum of words. But that tests only one equation on 64 values. Squaring the $`\mathsf{s}_{\beta}`$ squares the weights and leaves the bits alone, so repeated squaring supplies the other 63. The identity is from Hashcaster, and [Diamond and Posen](https://eprint.iacr.org/2024/504) give an account of it.

**Lemma 4 (bits to words).** Let $\mathrm{wt}$ be a table over $F$, and let $`\mathsf{s}_{\beta}^{*}=\sum_x\mathrm{wt}(x)W(x)_{\beta}`$. For $`j<64`$ and $\mathsf{s}\in F^{64}$ put $`\eta_j(\mathsf{s})=\sum_{\beta}X^{\beta 2^{64-j}}\mathsf{s}_{\beta}`$. Let $\sigma$ and the entries of $\mathsf{r}$ lie in a finite extension of $F$.

- (a) $`(\sigma\eta_j(\mathsf{s}^{*}))^{2^j}=\sum_x(\sigma\,\mathrm{wt}(x))^{2^j}W(x)`$.
- (b) The map $`\mathsf{s}\mapsto(\eta_j(\mathsf{s}))_j`$ is linear and injective.
- (c) The multilinear extension of $\mathrm{wt}^{2^j}$ at $\mathsf{r}$ is $\widetilde{\mathrm{wt}}(\mathsf{r}^{2^{-j}})^{2^j}$, where powers and roots are taken entry by entry.

*Proof.* (a) Squaring is additive and fixes bits, and $X^{2^{64}}=X$. (b) The matrix is Vandermonde in the 64 distinct conjugates of $X$. (c) For $x$ in the cube, $\mathrm{eq}(\mathsf{r},x)=\mathrm{eq}(\mathsf{r}^{2^{-j}},x)^{2^j}$. $\square$

## C. The IOP

After committing to $W$, the prover announces a random combination $v$ of all the outputs. It must then defend $v$ twice: through the *links*, as the same combination of the linked words, and through the *layers*, as what Keccak makes of the inputs. Both routes end in claims about $W$. The *join* merges those that concern its bits, the *switch* leaves a single claim about its words, and the *opening* checks that against the commitment.

Unless we say otherwise, each challenge is uniform in $F$ and has a round of its own. Section D lists the ground bits. We describe each message by its honest value. Often the prover leaves out one entry, and the verifier solves for it from the equation that it would otherwise have checked.

### Commitment

The commitment is a matrix of Reed–Solomon codewords, as in Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). Write $W$ as $2^{m-15}$ rows of $k_0=2^{15}$ words. The encoding $\mathrm{Enc}$ reads a row as the coefficients of a polynomial in the basis $N_k$, and evaluates it at $\omega_x$ for $`x<n_0=53{,}248`$. The prover's oracle $u$ is the resulting $n_0$ columns, each in $K^{2^{m-15}}$.

The shape may declare some rows *dead*, and the rest are *live*. The entries of a dead row are zero, and are neither sent nor hashed. This only restricts the oracle, so soundness is unchanged, and completeness needs $W=0$ there.

### Top

Every layer begins and ends with a claim of the same form. For a table $S$ of states, one for each call, the claim $\mathrm{CF}(\tau,\varpi,r,\kappa,t;v)$ says that

```math
v=\sum_{I,\lambda,\beta}\tau_i\,\varpi_d\,w(e,\lambda,\beta)\,S(I;\lambda,\beta),\qquad\text{where }w(e,\lambda,\beta)=\mathrm{eq}(r,e)\,\kappa_{\lambda}\,t^{\beta}.
```

So a weight in this *claim form* has one factor for each of $i$, $d$, $e$, $\lambda$ and $\beta$. We require $\sum_i\tau_i=\sum_d\varpi_d=1$ and $t\ne 0$.

The verifier draws $p$, and then $`c_1,\ldots,c_{n+9}`$. With its next message the prover sends $`v=\sum_I\mathrm{eq}(c,I)\sum_{\lambda<4}p^{\lambda}\mathrm{Out}(I,\lambda)`$. This equation is already in claim form, because $\mathrm{eq}(c,I)$ factors as $`\tau_i\varpi_d\,\mathrm{eq}(r,e)`$ and a word weights its bits by powers of $X$. It is the *layer claim* $\mathrm{CF}(\tau,\varpi,r,\kappa,X;v)$ on the output states, with $`\kappa_{\lambda}=p^{\lambda}`$ for $`\lambda<4`$ and $`\kappa_{\lambda}=0`$ otherwise. The *link claim* is $v=\sum_I\mathrm{eq}(c,I)\Gamma(I)$, where

```math
\Gamma=\sum_{\iota<4}\mathrm{eq}((\tilde{b}_0,\tilde{b}_1),\iota)\,\tilde{\ell}_{\iota},\qquad\ell_{\iota}(I)=\sum_{\lambda<4}p^{\lambda}W(\pi_{\iota}(I,\lambda)).
```

### Links

A sumcheck reduces the link claim to the value of $\Gamma$ at a random point $\varrho$. Its running value starts as $v'=v$.

**(L1)** For $j=1,\ldots,n+9$, the prover sends the coefficients $`\mathsf{q}_1,\mathsf{q}_2,\mathsf{q}_3`$ of the cubic $`\mathsf{q}(Z)=\sum_{I'}\mathrm{eq}(c_{>j},I')\,\Gamma(\varrho_{<j},Z,I')`$. The verifier sets $`\mathsf{q}_0:=v'+c_j(\mathsf{q}_1+\mathsf{q}_2+\mathsf{q}_3)`$, draws $\varrho_j$ and sets $v':=\mathsf{q}(\varrho_j)$.

**(L2)** The prover sends the values $`\bar{b}_0,\bar{b}_1,\bar{\ell}_0,\ldots,\bar{\ell}_3`$ of the six extensions at $\varrho$. The verifier checks that $`v'=\sum_{\iota}\mathrm{eq}(\bar{b},\iota)\bar{\ell}_{\iota}`$, and draws $\mu$. This leaves two claims:

```math
\sum_{\iota}\mu^{\iota}\tilde{\ell}_{\iota}(\varrho)=\sum_{\iota}\mu^{\iota}\bar{\ell}_{\iota},\qquad\tilde{b}_0(\varrho)+\mu\tilde{b}_1(\varrho)=\bar{b}_0+\mu\bar{b}_1.
```

With their public terms moved to the right, the first is the *word claim* $\langle W,A_L\rangle=T_L$, and the second is the *bit claim* $`\sum_{x,\beta}B(x,\beta)W(x)_{\beta}=T_B`$.

The join will need $B$ as a sum of $\mathsf{R}$ products, $`B(x,\beta)=\sum_{l=1}^{\mathsf{R}}\mathrm{wt}_l(x)\epsilon_l(\beta)`$. Taking unit vectors for the $\epsilon_l$ always gives a rank $\mathsf{R}\le 64$. The verifier derives the decomposition from the index and the challenges, by a rule that is fixed with the shape and never supplied by the prover. An index for which the rule's identity can fail is malformed, and is rejected.

### Layers

There is one layer for each Keccak round, from the last (the *top layer*) to the first (the *bottom layer*). It turns a claim $\mathrm{CF}(\tau,\varpi,r,\kappa,t;v)$ on $S'=\chi(\mathsf{L}S)+\mathrm{RC}$ into a claim on $S$. The verifier first adds $`\kappa_0\sum_{\beta}\mathrm{RC}_{\beta}t^{\beta}`$ to $v$. Since the weights of the calls sum to 1, that removes the round constant.

For each $(e,\lambda,\beta)$, pack that bit of $\mathsf{L}S$ from 512 calls into one polynomial over $\mathbb{G}$, and apply $\chi$ to the polynomials:

```math
A_{e,\lambda,\beta}=\sum_dL_d\,\phi\big((\mathsf{L}S)(\cdot,d,e;\lambda,\beta)\big),\qquad P_{e,\lambda,\beta}=\chi(A_{e,\cdot,\beta})_{\lambda}.
```

Each $P$ has degree at most 254. By Lemma 2, the bits that the claim adds up are $`\mathrm{Tr}(\theta_iP_{e,\lambda,\beta}(\omega_d))`$.

**Step 1: remove the trace.** The trace is a sum of eight repeated squares, and we want sums that are linear in $P$. So we move the squarings onto the weights. For $`j<8`$ put

```math
a_j=\sum_i\tau_i^{2^j}\theta_i,\qquad M_j=\sum_{e,\lambda,\beta}w(e,\lambda,\beta)^{2^j}P_{e,\lambda,\beta},\qquad y_j=a_j\sum_d\varpi_d^{2^j}M_j(\omega_d).
```

The claim, raised to the power 128, reads $`v^{128}=\sum_{j<8}y_j^{2^{7-j}}`$. The prover sends $y_0,\ldots,y_6$. The verifier sets $`y_7:=v^{128}+\sum_{j<7}y_j^{2^{7-j}}`$, and draws $\gamma$ to combine the eight.

**Step 2: bind 512 calls.** Let $\varpi^{(j)}=\sum_d\varpi_d^{2^j}L_d$. Then $\sum_j\gamma^jy_j$ is the sum over $\mathbb{D}$ of $H=\sum_j\gamma^ja_j\varpi^{(j)}M_j$, which has degree at most 381. The prover sends the coefficients of $H$ at $N_k$ for $k\le 381$, $k\ne 127$. Following Lemma 1, the verifier takes $\sum_j\gamma^jy_j$ for the one at $`N_{127}`$. It draws $z$, and sets $v:=H(z)$ and $g_j:=\gamma^ja_j\varpi^{(j)}(z)$.

**Step 3: bind $e$ and $\beta$.** What remains is an ordinary sumcheck, on tables with 512 times fewer entries. Put $`\hat{A}_{\lambda}(e,\beta)=A_{e,\lambda,\beta}(z)`$, with multilinear extension $`\mathcal{A}_{\lambda}`$, and $`\Omega_{\lambda}=\sum_jg_jw(\cdot,\lambda,\cdot)^{2^j}`$. The claim is that $`\Phi=\sum_{\lambda}\tilde{\Omega}_{\lambda}\chi(\mathcal{A})_{\lambda}`$ sums to $v$ over the cube.

For each of the $n$ bits of $e$ and the 6 bits of $\beta$, the prover sends the coefficients $`\mathsf{m}_0,\mathsf{m}_2,\mathsf{m}_3`$ of the cubic sumcheck polynomial $\mathsf{m}$. The verifier sets $`\mathsf{m}_1:=v+\mathsf{m}_2+\mathsf{m}_3`$, draws a challenge, and replaces $v$ by the value of $\mathsf{m}$ there. The challenge is called $\rho_a$ for bit $a$ of $e$, and $`\rho'_a`$ for bit $a$ of $\beta$. Because $w$ is a product, the verifier can compute $`\tilde{\Omega}_{\lambda}(\rho,\rho')`$ as $`\sum_jg'_j\kappa_{\lambda}^{2^j}`$, where

```math
g'_j=g_j\prod_a\big(1+r_a^{2^j}+\rho_a\big)\prod_{a<6}\big(1+\rho'_a(1+t^{2^{a+j}})\big).
```

**Step 4: cross $\chi$ and $\mathsf{L}$.** The prover sends $`\mathsf{b}_{\lambda}=\mathcal{A}_{\lambda}(\rho,\rho')`$ for $`\lambda<\Lambda`$. Here $\Lambda=25$, except in the top layer, where only the first row has weight and $\Lambda=5$. The verifier checks that $`v=\sum_{\lambda<\Lambda}\chi(\mathsf{b})_{\lambda}\sum_jg'_j\kappa_{\lambda}^{2^j}`$, and draws $\alpha$.

By now the challenges have combined all the calls into one state over $F$. For any table of states, write $`\hat{S}=\sum_Iv_iL_d(z)\,\mathrm{eq}(\rho,e)\,S(I)`$, with the $v_i$ of Lemma 2. Each $`\mathsf{b}_{\lambda}`$ should be a weighted sum of lane $\lambda$ of $\mathsf{L}\hat{S}$, and transposing $\mathsf{L}$ moves the weights onto $\hat{S}$. So the verifier takes the table that is $\alpha^{\lambda}\mathrm{eq}(\rho',\beta)$ for $`\lambda<\Lambda`$ and zero elsewhere, and applies $\mathsf{L}^{\top}$ to get $U$. It sets $`\mathsf{h}_0:=\sum_{\lambda<\Lambda}\alpha^{\lambda}\mathsf{b}_{\lambda}`$, and the claim is $`\mathsf{h}_0=\langle U,\hat{S}\rangle`$.

In the bottom layer, the verifier also removes the constants: it adds $`\sum_{\mathcal{M}}U\hat{\mathsf{k}}`$ to $`\mathsf{h}_0`$, and then sets $U:=0$ on $\mathcal{M}$. The masked bits no longer count, so from here on we let $S$ hold all the bits of $W(\mathrm{in}(I,\lambda))$, with zero in lanes 21 to 24.

**Step 5: restore the weights.** The prover sends the *Laurent message*, the coefficients $`\mathsf{h}_k`$ of Lemma 3 for $`0<\vert k\vert\le 127`$. The verifier draws $t'$. The new claim on $S$ is $\mathrm{CF}\big((v_i),(L_d(z)),\rho,\kappa',t';\mathsf{h}(t')\big)$.

The verifier rejects challenges that would make it divide by zero. These are $t'=0$, for Lemma 3, and a $z$ that has $s(z)=0$ or equals the previous layer's $z$, for the faster formulas of Lemma 10.

### Join

The bottom layer leaves the *bottom claim* $`v=\sum_{x,\beta}\mathrm{wt}_0(x)\epsilon_0(\beta)W(x)_{\beta}`$. Here $\epsilon_0(\beta)=t^{\prime\beta}$, and $`\mathrm{wt}_0(x)`$ is the sum of $`v_iL_d(z)\,\mathrm{eq}(\rho,e)\kappa'_{\lambda}`$ over the $(I,\lambda)$ with $\mathrm{in}(I,\lambda)=x$. This looks just like one of the $\mathsf{R}$ terms of the bit claim, so we treat them together.

For $0\le l\le\mathsf{R}$, the prover sends the vector $\mathsf{s}^{(l)}\in F^{64}$ with entries $`\sum_x\mathrm{wt}_l(x)W(x)_{\beta}`$. The verifier checks that $v=\langle\epsilon_0,\mathsf{s}^{(0)}\rangle$ and $`T_B=\sum_{l\ge 1}\langle\epsilon_l,\mathsf{s}^{(l)}\rangle`$. It draws $\nu$, and puts $\mathsf{s}=\sum_l\nu^l\mathsf{s}^{(l)}$ and $`\mathrm{wt}=\sum_l\nu^l\mathrm{wt}_l`$. The claim is now that $\mathsf{s}$ is the vector $`\mathsf{s}^{*}`$ of Lemma 4.

### Switch

Lemma 4 turns that into 64 equations on words, which we add to the word claim with random coefficients. Equation $j$ raises its challenge to the power $2^j$. Squaring permutes $F$, so the number of bad values for a challenge is at most the ratio of its highest exponent to its lowest. Letting each challenge serve only eight equations keeps that ratio at 128. The verifier draws $(\sigma_0,\ldots,\sigma_7)\in F^8$, in one round. With $j'=\lfloor j/8\rfloor$, it puts

```math
T=T_L+\sum_{j<64}(\sigma_{j'}\eta_j(\mathsf{s}))^{2^j},\qquad A=A_L+\sum_{j<64}(\sigma_{j'}\mathrm{wt})^{2^j}.
```

The one remaining claim is $\langle W,A\rangle=T$.

### Opening

A last sumcheck folds the matrix down to one row. For each of the $m-15$ bits of the row number, the prover sends the coefficients $`\mathsf{m}_0,\mathsf{m}_2`$ of the quadratic $\mathsf{m}(Z)$, the inner product of $W$ and $A$ when both are folded at $Z$. The verifier sets $`\mathsf{m}_1:=T+\mathsf{m}_2`$, draws $\xi$ and sets $T:=\mathsf{m}(\xi)$. Then $W$, $A$ and $u$ are folded at $\xi$.

Finally, the prover sends the folded $W$ in full, as $f\in F^{k_0}$. The verifier checks that $\langle f,A\rangle=T$. In one round it draws 364 independent uniform positions below $n_0$, and at each it checks that $\mathrm{Enc}(f)$ equals the folded column of $u$.

### Shapes

We can now say what a shape holds: $n$, $m\ge 15$, the number $R$ of Keccak rounds, the rank $\mathsf{R}$ of the bit claim, all lengths, the live rows and a format identifier. The identifier fixes the fields, the bases, the embedding $(v,\theta)$, the rule for $B$, the ground bits, the order of the rounds and the switch.

## D. Round-by-round soundness

In a typical round, a prover who defends a false claim has to send a wrong polynomial, and escapes only if the challenge is a point where that agrees with the right one. So the round's error is a count of roots, and we grind just enough bits to cancel the count. For example, $H$ has degree at most 381, so $z$ alone gives 119.4 bits, and nine ground bits raise that to 128.4.

**Theorem 1 (round-by-round knowledge soundness).** The IOP of Section C is round-by-round knowledge sound with the errors below. After grinding, each is at most $2^{-128}$. The extractor $\mathcal{E}$ decodes each row to half the code's distance, in time quasi-linear in the length of the oracle. If $W$ is valid, and is zero on dead rows, the honest prover is accepted whenever all ground bits are zero and no challenge is one that the verifier rejects.

| Challenge | Error before grinding | Ground bits | $-\log_2$ of the error after grinding |
| --- | --- | --- | --- |
| $c_j$ | $1/q$ | 0 | 128.00 |
| $`p,\varrho_j,\mu,\rho_a,\rho'_a`$ | $3/q$ | 2 | 128.42 |
| $\gamma$ | $7/q$ | 3 | 128.19 |
| $z$ | $381/q$ | 9 | 128.43 |
| $\alpha$ | $24/q$ | 5 | 128.42 |
| $t'$ | $254/q$ | 8 | 128.01 |
| $\nu$ | $\mathsf{R}/q$ | $\lceil\log_2\mathsf{R}\rceil$ | at least 128 |
| $(\sigma_0,\ldots,\sigma_7)$, in one round | $128/q$ | 7 | 128.00 |
| $\xi$ | $53{,}248/q$ | 16 | 128.30 |
| The 364 positions, in one round | $(1-10241/53248)^{364}$ | 16 | 128.17 |

*Proof.* We decode a table from the oracle. If it is invalid, we follow a false claim from the top to the opening.

*Extraction.* Let $e_0=(n_0-k_0)/2=10{,}240$, so that the code has distance $2e_0+1$. Call an oracle *close* if it differs in at most $e_0$ columns from the row-wise encoding of a table over $F$, which is then unique, and *far* otherwise. If $u$ is close, each row of that table is a polynomial that takes values in $K$ at $n_0-e_0\ge k_0$ points of $K$. By interpolation, its coefficients lie in $K$, so they are words. This table is our $W$, and $\mathcal{E}$ finds it by decoding each row, in quasi-linear time with the fast Euclidean algorithm.

If $W$ is valid, all the bad sets are empty. If $u$ is far, they are empty until the opening. So let $u$ be close and $W$ invalid, and let a star mark the honest value of a message or claim, computed from $W$ and the challenges so far. We show that some claim stays false, unless a check fails or a challenge is a root of a nonzero polynomial that the prefix determines. Those roots are the round's bad set. A round that leaves the false claim untouched needs no bad set.

*Top.* Take the first $I$ for which some $\mathrm{Er}(I,\lambda)\ne 0$. For all but at most 3 values of $p$, the table $`\sum_{\lambda}p^{\lambda}\mathrm{Er}(\cdot,\lambda)`$ is nonzero at $I$. The fold of a nonzero table vanishes for at most one $c_j$, so the value left after all the folds is nonzero. That value is the sum of the true values of the layer claim and the link claim, because $\Gamma(I)$ picks out the selected words when the selectors are bits. So $v$ is false for one of the two.

*Links.* The polynomial $`\mathsf{q}^{*}`$ has degree at most 3, from two selectors and one $\tilde{\ell}$. The true running value is

```math
(1+c_j)\,\mathsf{q}^{*}(0)+c_j\,\mathsf{q}^{*}(1)=\mathsf{q}_0^{*}+c_j(\mathsf{q}_1^{*}+\mathsf{q}_2^{*}+\mathsf{q}_3^{*}),
```

and the same expression in $\mathsf{q}$ equals $v'$. So a false $v'$ forces $`\mathsf{q}\ne\mathsf{q}^{*}`$, and the two agree at no more than 3 points. At the end the true value is $\Gamma(\varrho)$. If $v'$ is false and the check in (L2) passes, then $`\bar{\ell}\ne\bar{\ell}^{*}`$ or $`\bar{b}\ne\bar{b}^{*}`$. In the first case the word claim is true for at most 3 values of $\mu$, and in the second the bit claim is true for at most one.

*Layers.* Suppose that a layer's claim is false. Removing the round constant leaves a false claim $`v\ne v^{*}`$ on $\chi(\mathsf{L}S)$, whose bits are the $`\mathrm{Tr}(\theta_iP_{e,\lambda,\beta}(\omega_d))`$ by Lemma 2. We take the five steps in turn.

1. Squaring is additive, so $`\sum_{j<8}(y_j^{*})^{2^{7-j}}=\sum_{I,\lambda,\beta}(\tau_i\varpi_dw)^{128}\sum_{j<8}(\theta_iP(\omega_d))^{2^{7-j}}`$. The inner sum is the trace, which is a bit, so the whole is $`(v^{*})^{128}`$. The same sum of the $y_j$ is $v^{128}$. Hence $`y\ne y^{*}`$, and at most 7 values of $\gamma$ are bad.

2. By Lemma 1(b), the coefficient of $`H^{*}`$ at $`N_{127}`$ is $`\sum_dH^{*}(\omega_d)=\sum_j\gamma^jy_j^{*}`$, which differs from the one that the verifier takes. So $`H\ne H^{*}`$. Both have degree at most $127+254=381$, which bounds the number of bad $z$.

3. Since $\chi$ does not mix different values of $(e,\beta)$, the value $`H^{*}(z)=\sum_{e,\lambda,\beta}\Omega_{\lambda}(e,\beta)\,\chi(\hat{A}(e,\beta))_{\lambda}`$ is the sum of $\Phi$ over the cube. The verifier's choice of $`\mathsf{m}_1`$ makes $`\mathsf{m}(0)+\mathsf{m}(1)=\mathsf{m}_1+\mathsf{m}_2+\mathsf{m}_3=v`$, and $\Phi$ is cubic in each variable, so each round has at most 3 bad challenges. The formula for $`\tilde{\Omega}_{\lambda}(\rho,\rho')`$ holds because $`w^{2^j}=\mathrm{eq}(r^{2^j},e)\,\kappa_{\lambda}^{2^j}\prod_a(t^{2^{a+j}})^{\beta_a}`$ has one factor for each variable.

4. At $`\mathsf{b}^{*}`$, the sum that the verifier checks is $\Phi(\rho,\rho')$. This holds in the top layer too, because only the first row has weight and $\chi$ stays within a row. So the check passes only if $`\mathsf{b}\ne\mathsf{b}^{*}`$, and at most 24 values of $\alpha$ are bad. Since $\mathsf{L}$ acts only on $(\lambda,\beta)$, we have $`\mathsf{b}_{\lambda}^{*}=\sum_{\beta}\mathrm{eq}(\rho',\beta)(\mathsf{L}\hat{S})(\lambda,\beta)`$, and so $`\sum_{\lambda<\Lambda}\alpha^{\lambda}\mathsf{b}_{\lambda}^{*}=\langle U,\hat{S}\rangle`$. Thus $`\mathsf{h}_0`$ is false. It stays false when the bottom layer removes the constants, because the masked part of the inner product is exactly $`\sum_{\mathcal{M}}U\hat{\mathsf{k}}`$, and the old and new $S$ agree off the mask.

5. By Lemma 3, $\mathsf{h}$ and $`\mathsf{h}^{*}`$ differ in their constant terms. So $`\mathsf{T}^{127}(\mathsf{h}+\mathsf{h}^{*})`$ is a nonzero polynomial, with at most 254 roots. For any other $t'$, the value $\mathsf{h}(t')$ of the new claim differs from its true value $`\mathsf{h}^{*}(t')`$. The new weights $v_i$ sum to 1, and so do the $L_d(z)$, as the claim form requires.

No step needs $t$ to generate $F$, or the weights to be nonzero. So the argument covers the top layer, where $t=X$.

*Join.* If the bottom claim or the bit claim is false and its check passes, then some $\mathsf{s}^{(l)}$ is not the honest one. Some coordinate of $`\sum_l\nu^l(\mathsf{s}^{(l)}+\mathsf{s}^{(l)*})`$ is then a nonzero polynomial in $\nu$, with at most $\mathsf{R}$ roots. So after the join, either $`\mathsf{s}\ne\mathsf{s}^{*}`$, or the word claim is off by $\delta:=T_L+\langle W,A_L\rangle\ne 0$.

*Switch.* Put $`D_j=\eta_j(\mathsf{s}+\mathsf{s}^{*})^{2^j}`$. By Lemma 4(a),

```math
T+\langle W,A\rangle=\delta+\sum_{j<64}\sigma_{j'}^{2^j}D_j.
```

If $`\mathsf{s}=\mathsf{s}^{*}`$, this is $\delta\ne 0$. Otherwise some $D_j\ne 0$, by Lemma 4(b). Fix the seven challenges other than $`\sigma_{j'}`$. The right side is then a non-constant polynomial of degree at most $2^7=128$ in $`\sigma_{j'}^{2^{8j'}}`$, which is uniform because squaring permutes $F$.

*Opening.* We keep the invariant that the folded oracle is either far, or close to a table on which the claim is false. The far case rests on the *proximity gap* of Reed–Solomon codes: if the fold of two halves is close for more than $n_0$ values of $\xi$, then the two halves together are close. This is due to [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) for single rows, and to [Diamond and Gruen](https://eprint.iacr.org/2024/1351) for matrices (Theorems 2.2 and 3.1 of the latter). So at most $n_0$ values of $\xi$ are bad. In the close case, the folded oracle is close to the folded table, on the same columns, and the quadratic sumcheck has at most 2 bad values.

At the end one row is left. If it is far, $\mathrm{Enc}(f)$ differs from it in at least $e_0+1$ positions. If it is close to $`f^{*}`$, on which the claim is false, the check $\langle f,A\rangle=T$ forces $`f\ne f^{*}`$. Then $\mathrm{Enc}(f)$ again differs from the row in at least $(2e_0+1)-e_0=10{,}241$ positions. The last bad set consists of the tuples of positions that miss all of these.

*Completeness.* For a valid $W$, both top claims are true. The identities above then show, round by round, that the honest message passes the checks, that the verifier solves for the honest value of the entry left out, and that the next claim is true. $\square$

### Two extensions

**An extra claim.** An application may add one more claim $`\langle W,A_{+}\rangle=T_{+}`$ over $F$ to the word claim, with the factor $\mu^4$. It then counts as part of validity, and $`(A_{+},T_{+})`$ must be in the index or the statement. A claim that depends on another protocol's challenges is not covered. If the extra claim or some $`\bar{\ell}_{\iota}`$ is false, at most 4 values of $\mu$ are bad, so the same two ground bits still give $2^{-128}$.

**Another commitment.** Our [wide batch prover](../recursion/verifier-trace-batch-prover.md) opens its commitment with challenges from a field of $2^{192}$ elements, which contains $K$ but not $F$. We can hand it a claim by running the switch in a field that contains both, and taking a trace.

**Lemma 5 (switch to a 192-bit field).** Let $E\supset K$ have $2^{192}$ elements, let $C=E[Y]/(Y^2+Y+X^{61})$, and let $\mathrm{tr}(c)=c+c^{2^{192}}$ be the trace from $C$ to $E$. Draw $\sigma_0,\sigma_1,\mu'$ from $C$, and with $j'=\lfloor j/32\rfloor$ put

```math
T=\mathrm{tr}\Big(\mu'T_L+\sum_{j<64}(\sigma_{j'}\eta_j(\mathsf{s}))^{2^j}\Big),\qquad A=\mathrm{tr}\Big(\mu'A_L+\sum_{j<64}(\sigma_{j'}\mathrm{wt})^{2^j}\Big).
```

This switch is complete, and has error at most $2^{31}/2^{192}$. For $\mathsf{r}$ over $E$,

```math
\tilde{A}(\mathsf{r})=\mathrm{tr}\Big(\mu'\tilde{A}_L(\mathsf{r})+\sum_{j<64}\big(\sigma_{j'}\widetilde{\mathrm{wt}}(\mathsf{r}^{2^{-j}})\big)^{2^j}\Big).
```

*Proof.* The trace is $E$-linear, so words and values of $\mathrm{eq}(\mathsf{r},\cdot)$ pass through it. Completeness and the last formula then follow from Lemma 4(a) and (c). For soundness, write $`\sigma_{j'}=a_{j'}+b_{j'}Y`$ and $\mu'=a''+b''Y$, with six uniform coordinates in $E$. Then

```math
T+\langle W,A\rangle=a''\,\mathrm{tr}(\delta)+b''\,\mathrm{tr}(Y\delta)+\sum_{j<64}\Big(a_{j'}^{2^j}\,\mathrm{tr}(D_j)+b_{j'}^{2^j}\,\mathrm{tr}(Y^{2^j}D_j)\Big).
```

On $F$, the map $\mathrm{tr}$ is the trace to $K$, since $192\equiv 64$ modulo 128. Each $(1,Y^{2^j})$ is a basis of $F$ over $K$, and the trace form is nondegenerate. So if $\delta$ or some $D_j$ is nonzero, one of the coordinates has a nonzero coefficient. Fix the other five. What remains is a non-constant polynomial of degree at most $2^{31}$, in that coordinate or in its $2^{32}$-th power. $\square$

The earlier rounds pay for the change too. The wide commitment binds the prover only to a list of tables, up to 221 in its [main shape](../recursion/verifier-trace-batch-prover.md#i-parameters). A challenge is then bad if it is bad for any of them, so every error before the opening grows by that factor, to about $2^{-120}$ for the challenges from $F$. Eight more ground bits in each of those rounds restore $2^{-128}$, and a layer then takes about 222,000 nonces, against the 868 counted in Section F.

### Why the ends have this form

Three tempting simplifications of our protocol fail.

- **Paired lanes at the top.** In the lower layers, the 128 bits of a group have weights proportional to $1,t,\ldots,t^{127}$. At the top, where $t=X$, those weights would be dependent, since $X^{64}+X^4+X^3+X+1=0$. Flipping output bits 0, 1, 3 and 4 of lane 0 and bit 0 of lane 1 would go unnoticed for all challenges. So each output lane gets its own power of $p$.
- **Two challenges in the switch.** With two challenges from $F$ in place of eight, the error is $2^{31}/q=2^{-97}$, and [a false claim attains it](../../code/short-proofs/batch-keccak-prover/checks/two_coin_switch.py).
- **Challenges from $E$ in Lemma 5.** Suppose that $\sigma_0,\sigma_1,\mu'$ came from $E$. If the last layer's $t'\in F$ is not in $K$, any error in the bottom claim can be written as $a+bt'$ with $a,b\in K$. The prover absorbs it by sending $`\mathsf{s}=\mathsf{s}^{*}+(a,b,0,\ldots,0)`$. Every $D_j$ then lies in $K$, where $\mathrm{tr}$ vanishes, so the lie always passes.

## E. Fiat–Shamir

### Compilation

We commit to the columns of $u$ in a Merkle tree, and derive the challenges from a hash chain over the transcript. Both use the oracle $\mathcal{H}$, which maps byte strings to outputs of one fixed length. The first 32 bytes of an output are its *digest*. We intend $\mathcal{H}$ to be BLAKE3, in its standard hash mode with extendable output.

Every input begins with a *tag* of fixed length. The tag injectively encodes the kind of query, the shape, the step or height, and the position, and it determines how the rest is parsed.

- A leaf of the binary tree hashes one column. A node hashes the two digests below it, with a constant for a missing child.
- The first transcript query hashes the fully expanded index, the statement, the root and a nonce. The index may be replaced by its digest, under a tag of its own, which $V$ computes once and counts among its queries.
- Transcript query $i$ hashes the digest of query $i-1$, the prover's $i$-th message and an 8-byte nonce.

Each round's challenge and ground bits lie in disjoint parts of the output, past the digest. A position comes from reducing a 128-bit integer modulo $n_0$. The reduction inflates the probability of any position by a factor less than $1+2^{-112}$, and the round's margin of 0.17 bits absorbs this.

The honest prover tries nonces until the ground bits are zero and $V$ accepts the challenge. For any one prefix the $2^{64}$ answers are independent, so they all fail with probability below $e^{-2^{47}}$, and a union bound covers the prefixes that it queries. Many nonces work, so a proof is not unique.

### Knowledge soundness

The extractor rebuilds a transcript by following digests backwards through the adversary's queries. We need it to find only one query behind each digest, and no bad challenge along the way.

A *database* $\Delta$ is a finite partial function from inputs to outputs, such as a log of queries. A *cell* is a field of an input that holds a digest, and its *child tag* is the tag of the query that should have produced that digest. In our compilation an input's tag determines its child tags, different cells of one input have different child tags, and following child tags never leads in a cycle.

Let $\mathrm{Col}$ be the set of databases in which two entries have the same tag and the same digest. Outside $\mathrm{Col}$, a cell points to at most one entry, the one with its child tag and its digest. The *reading* $`\mathrm{read}_{\Delta}(\mathsf{i})`$ is the input $\mathsf{i}$ together with all the entries reached from it. For each possible reading, fix a set $\mathrm{Bad}(\mathrm{read})$ of outputs, of density at most $\varepsilon$. Let $\mathsf{P}$ consist of $\mathrm{Col}$ and the databases that have an entry with $`\Delta(\mathsf{i})\in\mathrm{Bad}(\mathrm{read}_{\Delta}(\mathsf{i}))`$.

A quantum adversary leaves no log. [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle* simulates $\mathcal{H}$ perfectly while keeping a superposition of databases, which grow by at most one entry per query. A quantum query can remove an entry as well as add one, so we bound the moves both into and out of $\mathsf{P}$.

**Lemma 6 (bad databases are rare).** Let $`\mathsf{i}\notin\mathrm{dom}\,\Delta`$, let $O$ be a uniform output, and put $\Delta'=\Delta[\mathsf{i}\mapsto O]$.

- If $\Delta\notin\mathsf{P}$, then $\Pr[\Delta'\in\mathsf{P}]\le\varepsilon+\vert\Delta\vert/2^{256}$.
- If $\Delta\in\mathsf{P}$, then $\Pr[\Delta'\notin\mathsf{P}]\le\vert\Delta\vert/2^{256}$.

After $Q$ classical queries, the log is in $\mathsf{P}$ with probability at most $Q\varepsilon+Q^2/2^{257}$. After $Q$ quantum queries, the measured database is in $\mathsf{P}$ with probability at most $10Q^2(\varepsilon+Q/2^{256})$.

*Proof.* Adding an entry never removes a collision, so let $\Delta\notin\mathrm{Col}$. Let $\mathcal{Z}$ hold the digests of the entries that have the tag of $\mathsf{i}$, and the contents of the cells that have it as their child tag. An entry has at most one such cell, and if it has one then its own tag is different, so $\vert\mathcal{Z}\vert\le\vert\Delta\vert$. If the digest of $O$ misses $\mathcal{Z}$, no collision arises and no old reading changes. The reading of $\mathsf{i}$ never returns to its own tag, so it does not depend on $O$, and $O$ is bad with probability at most $\varepsilon$. This proves the first two claims, and summing over $\vert\Delta\vert=0,\ldots,Q-1$ gives the classical bound.

For the quantum bound we use equations (3) and (4) and Theorem 2.4 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). They bound the square root of the probability by a sum of $Q$ terms $\sqrt{10\Pr[O\in\mathcal{O}]}$. Each $\mathcal{O}$ lies within the set of outputs that move one database, of fewer than $Q$ entries, into or out of $\mathsf{P}$. So $\Pr[O\in\mathcal{O}]\le\varepsilon+Q/2^{256}$. $\square$

**Theorem 2 (knowledge soundness).** Compile the IOP as above, with a random oracle $\mathcal{H}$ independent of Keccak. Let $\varepsilon=2^{-128}$, and let $k_V$ be the number of queries that $V$ makes on all the output triples. A classical adversary wins the game of Section A with probability at most

```math
Q\varepsilon+\frac{Q^2}{2^{257}},\qquad\text{where }Q=q_A+k_V,
```

and a quantum adversary with probability at most

```math
10Q^2\Big(\varepsilon+\frac{Q}{2^{256}}\Big)+\frac{2k_V}{2^{256}},\qquad\text{where }Q=q_A+2k_V.
```

These bounds reach 1 at about $Q=2^{127.5}$ and $Q=2^{62.3}$. The extractor follows digests through the database, runs $\mathcal{E}$ once for each accepted triple and, against a quantum adversary, runs the compressed oracle.

*Proof.* Parse the reading of transcript query $i$ as a prefix of the IOP. The prover's oracle comes from the reading of the first transcript query, which is part of every later one, and a column whose path is incomplete counts as zero. Let $\mathrm{Bad}$ be the set of outputs whose challenge is in $`\mathrm{Bad}_i`$ and whose ground bits are zero. Let it be empty if the chain is incomplete, the index is malformed, or the query is of another kind. Validity does not depend on $\mathcal{H}$, so these sets are functions of the reading, and Theorem 1 bounds their density.

Suppose that the final database is outside $\mathsf{P}$ and holds all of $V$'s queries, and take an accepted proof. Each cell along $V$'s chain and Merkle paths points to $V$'s own query. So the prefixes extend to a single IOP transcript, with the messages, challenges and opened columns that $V$ saw. It is accepted and has no bad challenge, so $\mathcal{E}$ returns a valid witness.

It remains to apply Lemma 6. A classical log always holds $V$'s queries. In the quantum case we repeat those queries once, and by Lemma 2.6 of [Don et al.](https://eprint.iacr.org/2022/270) the measured database holds them except with probability $2k_V/2^{256}$. $\square$

[Running the compressed oracle](../quantum-proofs/tower-quantum-theorem.md#5-the-cost-of-recording) from one sorted list takes on the order of $Q^2$ plain gates times the length of the longest input, and $Q^2$ alone is over $2^{124}$ at $Q=2^{62.3}$. Quantum RAM makes it nearly linear in $Q$, at a small error. A reduction that turns an extracted witness into a collision of the proved hash spends this time too.

### Why a second hash

It would be simpler to use Keccak for $\mathcal{H}$ too. But a verifier cannot certify a random oracle's value at a point that it has not queried. If it looks at 5 of 50 claimed values, a prover who invents one of them at random, and otherwise behaves honestly, gets away with it nine times in ten. This argument is from [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728). We state it with an auxiliary output, so that it also covers an oracle that reveals the states between Keccak rounds.

**Proposition 3 (one oracle).** Let an oracle answer $\mathsf{i}$ with a pair $(G(\mathsf{i}),\mathrm{aux}(\mathsf{i}))$, where the pairs are samplable and independent over $\mathsf{i}$, and $G(\mathsf{i})$ is uniform on 256 bits. Fix distinct inputs $`\mathsf{i}_1,\ldots,\mathsf{i}_J`$, and call a statement $(o_I)$ true if $`o_I=G(\mathsf{i}_I)`$ for all $I$. Take any argument with completeness error $\varepsilon_c$, whose parties use the oracle as a black box and whose verifier makes at most $k_V$ queries. Then a cheater who resamples the pair at one uniformly chosen $`\mathsf{i}_I`$, and runs the honest prover once against the altered oracle, gets a false statement accepted with probability at least $1-\varepsilon_c-k_V/J-2^{-256}$.

*Proof.* Draw $I$ uniformly, and let $O'$ be the oracle $O$ with a fresh sample at $`\mathsf{i}_I`$. Run the prover under $O'$, on the statement that is true for $O'$. For each $I$, the oracle $O'$ has the same distribution as $O$, so $I$ is independent of $O'$ and of the parties' randomness. Under $O'$, the verifier therefore accepts except with probability $\varepsilon_c$, and queries $`\mathsf{i}_I`$ with probability at most $k_V/J$. If it does not make that query, it runs identically under $O$. Finally, $`G(\mathsf{i}_I)`$ is independent of $o_I$, so the statement is true for $O$ only with probability $2^{-256}$. $\square$

The relation of Section A can express this statement, by masking all the input bits and linking the outputs to public words. The proof counts only those of $V$'s queries that are among the $`\mathsf{i}_I`$, so hashing a long index and statement under other tags does not help. Hence no model of this kind makes our protocol both complete and sound on large batches, if one hash is both the oracle and the proved function.

This is a limit of the model, and does not settle what happens with the concrete Keccak in both roles. Nor does it cover oracles with low-degree extensions, or an ideal permutation with inverse queries.

### Scope

Theorem 2 treats $\mathcal{H}$ as ideal and Keccak as a circuit, and would hold for any number of Keccak rounds. Replacing $\mathcal{H}$ by BLAKE3 is a heuristic, and for some circuits with uncommitted wires that heuristic fails. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) build a circuit that computes the proof's first challenge, and uses it to make a GKR-based argument accept a false output. Their Section 4 shows that leaving the hash out of the circuit is not enough, since the circuit might run its witness as a program.

So we intend the heuristic only for this fixed family of circuits. Here an uncommitted wire depends on one call's input, through a fixed function that is not $\mathcal{H}$. We rely on three further facts: no layer interprets its input, no output feeds another call without being committed, and one tree under $\mathcal{H}$ commits to all the inputs. Section 5 of that paper suggests countermeasures of this kind. Whether they suffice is an open question there, and it is open for our protocol too.

[Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to instances that a prover's program generates, and formalizes a mitigation, which is to hash the generated instance. Our first transcript query does so, with the expanded index and the statement.

Theorem 2 also covers only one level of proof. If the wallet proofs in a batch use Keccak as their own oracle, then each level has a theorem, but their composition has none. If their relation computes BLAKE3 as well, a single model would need an $\mathcal{H}$ that differs from both hashes, and our figures do not cover that case.

## F. The work of prover and verifier

The four lemmas of this section change no message. They say how to compute and check the messages cheaply.

### The prover

Two tasks in a layer touch every bit of its states: the weighted sums $M_j$ of Step 1, and the evaluation at $z$ that shrinks the tables for Step 3. The first lemma adds up bits whose weights are powers of $t$.

**Lemma 7 (power basis).** Let $t$ have degree 128 over $`\mathbb{F}_2`$, and let $`\mathrm{ev}:\mathbb{F}_2[\mathsf{T}]\to F`$ send $\mathsf{T}$ to $t$. For $c\in F$, let $c^{\circ}$ be its preimage of degree below 128. Then binary polynomials $u_l$ satisfy $\sum_lc_lu_l(t)=\mathrm{ev}\big(\sum_lc_l^{\circ}u_l\big)$.

*Proof.* The map $\mathrm{ev}$ is a ring homomorphism, and is bijective on polynomials of degree below 128. $\square$

After Step 5, the 128 bits of a pair of lanes have weights $c,ct,\ldots,ct^{127}$. Read those bits as a polynomial $u$. Their contribution is the one carry-less product $c^{\circ}u$, and the prover adds up such products without reduction, applying $\mathrm{ev}$ only to the total. At the top, where $t=X$, it splits $c=c'+c''Y$ and uses the lemma in $K$.

Step 1 needs eight sums of bytes, with weights $w,w^2,\ldots,w^{128}$. They all follow from sums of bits with the weights $w$ alone.

**Lemma 8 (conjugates from bits).** Let $\epsilon_0,\ldots,\epsilon_7$ be a basis of $\mathbb{G}$, and let $`P_x=\sum_{l<8}P_{x,l}\epsilon_l`$ with bits $`P_{x,l}`$. Then $`\sum_xw_x^{2^j}P_x=\sum_l\epsilon_l\big(\sum_xw_xP_{x,l}\big)^{2^j}`$.

*Proof.* Squaring is additive and fixes bits. $\square$

Each $P$ has degree at most 254, so its values at the 256 bytes determine it. The prover extends each $A$ from $\mathbb{D}$ to $\mathbb{G}$, multiplies bytes, and takes one weighted sum for each of the $256\cdot 8$ bits of the result. A polynomial holds 512 calls, so there are only four bits to add up for each AND.

It remains to evaluate each $A$ at $z$. Done directly, that is 128 products of a byte with an element of $F$. But $F$ has dimension only 16 over the bytes, so we can first reduce the 128 bytes to 16. The 16 are their syndrome in a Goppa code.

**Lemma 9 (evaluation as a syndrome).** Let $z\notin K$. Its minimal polynomial $\mathsf{p}$ over $\mathbb{G}$ has degree 16. Write

```math
\frac{\mathsf{p}(Z)+\mathsf{p}(Z')}{Z+Z'}=\sum_{j+l\le 15}c_{jl}N_j(Z')N_l(Z).
```

For bytes $A_d$, put $\Sigma_j=\sum_d\big(A_d/\mathsf{p}(\omega_d)\big)N_j(\omega_d)$. Then $`\sum_dA_dL_d(z)=s(z)\sum_lN_l(z)\sum_jc_{jl}\Sigma_j`$.

*Proof.* Every proper subfield of $F$ lies in $K$, so $z$ generates $F$, and its degree over $\mathbb{G}$ is $128/8$. The quotient is a polynomial of total degree 15, and has such an expansion because $N_k$ is monic of degree $k$. Since $\mathsf{p}(z)=0\ne\mathsf{p}(\omega_d)$, the quotient at $(z,\omega_d)$, divided by $\mathsf{p}(\omega_d)$, is $1/(z+\omega_d)=L_d(z)/s(z)$. $\square$

So the prover scales each byte, and applies a matrix of 16 rows that does not depend on $z$. This leaves one element of $F$ for every 512 bits, on which Step 3 runs.

Lemmas 7 and 9 need $t',z\notin K$, and our code also divides by the entries of $r$. A prover can skip the nonces that give unsuitable challenges. Our code aborts instead, with probability about $2R/2^{64}$.

### The verifier

The verifier has to evaluate the eight polynomials $\varpi^{(j)}$ in Step 2, and to find the new weights $\kappa'$ in Step 5. Done directly, each takes over a thousand multiplications, and each has a short recurrence.

**Lemma 10 (the verifier's recurrences).** (a) Let $\varpi_d=L_d(y)$, with $s(y)s(z)(y+z)\ne 0$. Then $`\varpi^{(j)}(z)=s(y)^{2^j}s(z)\,\mathsf{A}_{2^j}`$, where $`\mathsf{A}_0=1/s(z)`$ and $`\mathsf{B}_1=1/s(y)`$, and the later terms are

```math
\mathsf{A}_k=\frac{\mathsf{A}_{k-1}+\mathsf{B}_k}{y+z},\qquad\mathsf{B}_k=\frac{1}{s(y)}\sum_{i<8,\;2^i<k}\mathsf{B}_{k-2^i}.
```

(b) For $\mathsf{e}\in F^{64}$, with indices taken modulo 64, the sums $`\mathsf{C}_k=\sum_{\beta<64}\mathsf{e}_{\beta+k}t^{\prime-\beta}`$ satisfy $`\mathsf{C}_{k+1}=t'\big(\mathsf{C}_k+(1+t^{\prime-64})\mathsf{e}_k\big)`$.

*Proof.* (a) Put $`\mathsf{A}_k=\sum_d(y+\omega_d)^{-k}(z+\omega_d)^{-1}`$ and $`\mathsf{B}_k=\sum_d(y+\omega_d)^{-k}`$. The first recurrence is the partial fraction expansion of $1/((y+\omega_d)(z+\omega_d))$. The initial values come from $\sum_d1/(Z+\omega_d)=s'/s=1/s$. At $Z=y+\mathsf{T}$, the same identity reads $`(s(y)+s(\mathsf{T}))\sum_k\mathsf{B}_k\mathsf{T}^{k-1}=1`$, which is the second recurrence. (b) Shift $\beta$ by one. The term $`\mathsf{e}_k`$ leaves the sum, and $`\mathsf{e}_kt^{\prime-64}`$ enters. $\square$

In part (a), $y$ is the previous layer's $z$. The top layer has other weights, so there the verifier spends about $8\cdot 128$ more multiplications. Part (b), with $`\mathsf{e}_{\beta}=\mathrm{eq}(\rho',\beta)`$, evaluates every rotation of a lane's weights. Since $\mathsf{L}$ only rotates, moves and adds lanes, $\kappa'$ is a combination of these values. The exception is a lane that the bottom layer masks in part, which is summed directly.

The verifier also has to compute with the weights $A$ of the switch, and with the constants $\hat{\mathsf{k}}$. That cost depends on the index, and we prove no bound on it. If constants or public selectors change from batch to batch, then both this work and the hashing of the index are linear in their number.

A regular index also keeps the join small. Suppose that $I=(I',I'')$, where $I'$ names a word that holds both of the call's selectors, and $I''$ fixes their positions in it, as when one word holds the directions of a Merkle path. Then $\mathsf{R}=1$, because $\mathrm{eq}(\varrho,I)$ factors.

### Sizes

[We count](../../code/short-proofs/batch-keccak-prover/counts.py) the messages for $J=2^{18}$, that is, $n=9$. The five steps of a layer send $7+381+45+25+254=712$ elements of $F$, in 19 rounds, and the prover expects to try 868 nonces. The verifier hashes them in 210 BLAKE3 compressions, and the formulas above take about 2,100 multiplications in $F$. With the nonces, 12 layers come to 138 kB and 2,515 compressions, and 24 layers to 277 kB and 5,035. The top, the links, the join and the switch add $61+64(\mathsf{R}+1)$ elements in 40 rounds, which with the nonces is 3.3 kB for $\mathsf{R}=1$ and 68 kB for $\mathsf{R}=64$. In all these steps, doubling the batch adds only one round of three elements to each layer and to the links, and one more challenge $c_j$.

The opening is much larger. For $J=2^{19}$ and 21 words per call, 336 rows are live. The row $f$ occupies 524 kB, the 364 columns 978 kB, and their Merkle paths (16 digests apiece) 186 kB, a total of 1.69 MB. In each of its ten rounds the expected number of nonces is $2^{16}$. The aggregator of [cross-prover batching](../recursion/cross-prover-batching.md) uses a smaller, recursive opening modeled on Ligerito ([Novakovic and Angeris](https://eprint.iacr.org/2025/1187)), and Lemma 7 of that page states its errors.

## G. Measurements

### The layers

[The layer prover](../../code/short-proofs/batch-keccak-prover) is written in C and uses GFNI instructions for the bytes and vector carry-less multiplication for the weights. It serves only to measure speed. Its transcript is a duplex over 12-round Keccak that does not bind the statement. This puts it outside Theorem 2, since that theorem needs a separate hash. Rather than a commitment, its verifier takes the inputs directly. In its top claim, a random $t$ replaces $X$, and the change touches only the four output lanes of one layer.

[The times](../../code/short-proofs/batch-keccak-prover/times.out) are averages on a single core. They cover computing the states and the grinding, with warm buffers.

| Calls in the batch | $2^{13}$ | $2^{15}$ | $2^{17}$ | $2^{18}$ | $2^{19}$ | $2^{20}$ |
| --- | --- | --- | --- | --- | --- | --- |
| µs per call, 12 rounds | 1.95 | 1.22 | 1.04 | 1.02 | 1.01 | 1.00 |
| µs per call, 24 rounds | 3.90 | | | 2.06 | 2.03 | |

Each batch carries a fixed overhead of 8 ms (15 ms at 24 rounds), so small batches are slower per call. We prove $1600(R-1)+320$ ANDs per call, and in batches of $2^{17}$ or more that comes to under 0.06 ns per AND. The layer prover uses around 0.45 kB of memory per call, and the tables of the commitment and opening below come to [1.1 kB](../../code/short-proofs/batch-keccak-prover/counts.out) per call. Both figures include the 0.17 kB of inputs. Running [twelve copies in parallel](../../code/short-proofs/batch-keccak-prover/times-parallel.out) slows the layers by 7%, and the commitment and opening below by 23%. The ordinary call used for comparison processes eight states in vector registers. [Note 000003](../../../000003-fast-mlkem-mldsa/writeup/keccak.md) tailors rounds of this kind to each core.

A [plain Python verifier](../../code/short-proofs/batch-keccak-prover/checks/verifier.py), which evaluates the layers' formulas directly, agrees with the C verifier on honest and cheating proofs. Its cheating provers plant as many roots as Theorem 1 allows: 7, 381, 3, 24 or 254. They are accepted whenever we force the challenge to be one of those roots, so the layers' errors are tight.

### The other steps

[A second program](../../code/short-proofs/batch-keccak-prover/opening/opening.c) carries out the commitment and opening of Section C on a random table and a random claim, using the BLAKE3 tree and transcript from Section E. On $2^{19}$ calls it spends 0.46 µs per call, of which approximately 45% goes to the sumcheck, 35% to encoding and 15% to hashing. The proof it outputs has the size counted above, 1.69 MB. The verifier takes 6 ms, and 17 ms more to fold $A$, which it is given as a full table. Computing the $2^{19}$ calls directly takes 14 ms at 12 rounds and 27 ms at 24, so the verifier saves little or no time unless the index is regular enough to spare it that table. [The program's tests](../../code/short-proofs/batch-keccak-prover/opening/opening.out) include a cheater leaving just 10,241 columns wrong, who gets through four positions at close to the rate Theorem 1 allows.

The links, the join and both switches have [a slow interactive implementation](../../code/short-proofs/batch-keccak-prover/reference/protocol.py), over the full fields, for up to 1,024 calls of two Keccak rounds. It sends (L1) at degree 4, and sums the final claim directly.

### Aggregating wallet proofs

[The batching page](../recursion/cross-prover-batching.md) builds a full aggregator on these layers and reports its costs. It strings the calls together into multi-block sponges and places other steps above and below the layers, so Theorems 1 and 2 do not cover it. Theorems E and F1 there cover it as specified on that page. The second rewinds the attacker to reach the wallets' witnesses, and gives about 53 bits against classical attackers, from the collision resistance of a 256-bit hash. Checking one of the wallet proofs there at 12 rounds uses [626 calls](../../code/recursion/cross-prover-batching/shapes.out). Were the same count to apply to the one-block calls of Section A, padding would bring a batch of 1,024 proofs up to $2^{20}$ calls. If the padding's inputs are placed in dead rows, 411 rows are live. The layers, the commitment and the simple opening would then come to approximately 1.3 ms and 2 kB per proof, not counting the links or the verifier's other work.

### Other provers

Our [wide batch prover](../recursion/verifier-trace-batch-prover.md) also commits to the bits inside each call. On the same processor and at the same 128 bits it takes [4.4 to 4.6 µs](../../code/recursion/verifier-trace-batch-prover/tree.out) for a BLAKE3 compression, witness included, about three times our 1.5 µs for a 12-round call, which absorbs more input. The comparison is rough, since its figure counts the wiring between calls and ours does not. In return for its cost, it is designed to use one hash throughout a tree of merges, invoking a random-oracle heuristic at each level, whereas our uncommitted layers need a second hash.

[Setty's](https://eprint.iacr.org/2026/1656) paper reports, in its Table 1, the throughput of complete provers on 12 cores of an M4 Max, measured on unlinked 24-round permutations at 100 bits of security with the witness included. Flock spends 41 µs per permutation per core, BinarySpartan 42 µs and Hashcaster 165 µs. The closest number we have is 2.7 µs at 24 rounds, covering the layers, the commitment and the opening while twelve copies run. It is a sum of stages that were timed apart, on different hardware, and it excludes the links, the join and the switch. Each copy works on its own batch of $2^{19}$ calls, for which the layers and our simple opening send about 2 MB. BinarySpartan commits with Ligerito instead.

Note 000001 has two provers for Keccak over binary fields. Its [outer proof](../../../000001-threshold-ml-dsa/ideas/aggregate/outer-proof.md#keccak-by-layers) also works back by layers, on 12-round calls, and commits 64 words a call (inputs, a middle state and outputs) where we commit 21. Its [inner proof](../../../000001-threshold-ml-dsa/ideas/aggregate/proving-mldsa.md#keccak-over-binary-fields-with-committed-rounds) commits every round, uses the univariate skip on the bits of a lane, and tests the five products in a row of $\chi$ with two. Whether that identity shortens our layers, where four calls share a byte, is open.

## H. Open problems

**Can Theorem 1 cover a real verifier?** That needs multi-block sponges, messages of several lengths, the recursive opening, and an index that is cheap to check. Batch sizes other than $512\cdot 2^n$, or links between batches, would also save the padding, which is a factor of 1.64 for 1,024 proofs of 626 calls.

**When is Fiat–Shamir sound for uncommitted layers?** We would like a proof that the restrictions in Section E suffice for BLAKE3, and a model in which one hash can be both the oracle and the proved function. Proposition 3 rules out the simplest such model.

**Can batches be merged again?** This prover could be the first level of a tree, with BLAKE3 as its oracle and the wide batch prover above it. But the wide prover's own recursion is only a sketch (Section K of its page), and we have no theorem that composes the levels.

**What would a stronger quantum bound cost?** Theorem 2 stops near $2^{62}$ quantum queries. To reach about $2^{128}$ we would want round errors of $2^{-256}$ and 384-bit digests, which is our [profile P2](../../conventions.md#security-bounds). How much of the speed would survive challenges twice as long?
