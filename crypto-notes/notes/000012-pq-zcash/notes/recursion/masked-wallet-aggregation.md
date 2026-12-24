# One masked proof over many wallet proofs

A hash-based wallet proof, which a wallet makes for its own payment, is too large to keep on chain. In the bounded-depth variant of [our recursive design](../systems/recursive-design.md), which checks sums and signatures inside such proofs, an ordinary payment uploads a pair of them, of 79 kB each. A block of 910 payments would carry about 144 MB. Can whoever builds the block replace them all with one short proof, without showing them to readers of the chain?

We describe such a block proof, the *seal*. It shows that the block prover knows accepting runs of the verifiers for up to 8,192 pairs of wallet proofs, and for 910 pairs it takes 152 kB. With BLAKE2b modeled as a random oracle, we prove that the seal is knowledge sound and that an honest prover's seal hides the wallet proofs. A seal cannot be merged again. [Chapter 7](../../07-recursion.md) compares it with proofs that can, and [another page](../short-proofs/graded-tower-seal.md) with the *graded tower*, which first proves wallet proofs in batches.

## 1. The idea and the results

### Commit to the inputs, and recompute the rest

Verifying a pair of wallet proofs takes some field arithmetic and 1,433 calls to Keccak-f, the permutation inside SHA-3. Each call has 24 rounds, and committing to the state after every round would be expensive. So the prover commits only to the inputs of the calls, and to some hints for the arithmetic.

Everything else is recomputed by the GKR protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396), which walks backward through a circuit. At each layer a *sumcheck*, removing one variable of a sum per round, turns a claim about the layer's outputs into a claim about its inputs. Here a layer is one Keccak round, applied to every call in the block at once, so doubling the block adds just one round to each layer's sumcheck. In the end there remains one linear claim about the committed bits, and a Reed–Solomon commitment settles it.

### Pads that the verifier carries along

The messages of a sumcheck depend on the witness. To hide them, the prover commits to one extra row $\pi$ of uniform field elements, and adds a fresh entry of it, a *pad*, to each element that it sends. The verifier can no longer read the messages. But it has no need to, because all that it does with them is linear.

Take one round, in characteristic 2. The claim is that a polynomial $h(Y)=h_0+h_1Y+h_2Y^2$ has $h(0)+h(1)=v$, which means that $h_1=v+h_2$. The prover sends $m=h_0+\pi_1$ and $m'=h_2+\pi_2$. The next claim is about the value at the verifier's challenge $y$:

```math
h(y)=\big[m+yv+(y+y^2)m'\big]+\big[\pi_1+(y+y^2)\pi_2\big].
```

The verifier knows the first bracket, and the coefficients of the second. So it carries each claim as a number plus a linear form in $\pi$. At the end, that form joins the linear claim about the witness, and one opening checks both.

### A pad paired with zero

The trouble comes at the end of a layer, where the claim is about a product $AB$ of two hidden values. If the prover sends both under pads, the verifier's formula contains a product of two pads and is no longer linear. [Frigo and shelat](https://eprint.iacr.org/2024/2010), who pad a sumcheck in this way, check that product with one quadratic constraint per layer. We avoid the product instead, so that every claim stays linear in the pads.

Take a fresh pad $\pi_0$, and write $AB$ as the inner product of $(A,\pi_0)$ and $(B,0)$. The pad meets a zero, so the claim has not changed. This inner product is the coefficient of $Y$ in $(A+Y\pi_0)(YB+0)$. The prover sends the other two coefficients under pads of their own, the verifier picks $y$, and the claim becomes one about $(A+y\pi_0)\cdot yB$.

For $y\ne 0$ the first factor is now uniform, so the prover can simply send it, as $a$. Two claims remain: that $A+y\pi_0=a$, and that $ayB$ has the claimed value. Both are linear, and a random combination makes them one. The verifier never meets a product of pads.

The same round halves a longer inner product, much as in the multiplication check of [Baum, Malozemoff, Rosen and Scholl](https://eprint.iacr.org/2020/1410). The products of a Keccak round form an inner product of 960 terms. We append one pad and one zero, and ten halvings leave a single product.

### What we prove

The seal is an interactive oracle proof (IOP), in which the verifier reads only a few columns of the prover's long messages. Merkle trees and Fiat–Shamir, both under BLAKE2b, make it noninteractive. It uses *grinding*: the prover must find a nonce that makes some further bits of a challenge zero, and each such bit halves the error of the round.

**Main theorem (Theorems 1–5 and 7, Proposition 6).** Assume the facts about the verifier's fixed data (Section 2) and about the prover (Section 6).

- *Knowledge soundness.* Every round errs with probability at most $2^{-132}$, grinding included. An extractor that does not rewind finds, for each pair, an accepting run of both verifiers: the input of every Keccak-f call, and the hints. It also finds the pair's hidden *anchor*, the past ledger root that it uses, as an index into a public table and within a public bound.
- *With an ideal hash.* Let BLAKE2b be a random function on the seal's tagged inputs, and treat all other hashing as ordinary code. Then $c$ classical calls to BLAKE2b or to the inverse of its cipher, counting those of all parties, make extraction fail with probability at most $`c\,2^{-132}+c^2\,2^{-257}`$. The quantum bound comes from Theorem 1 of [the page on short towers](short-proof-tower.md). With $2^{40}$ accepted statements, it reaches 1 at $2^{64.9}$ quantum queries beside $2^{80}$ classical calls, or at $2^{51.7}$ beside $2^{100}$. These counts do not charge for the extractor's time (Section 4).
- *Completeness and zero knowledge.* The IOP is complete, and perfectly zero-knowledge if only the drawn columns are opened, except that on rare challenges the prover *stops* and makes another *attempt*. Stops depend only on public data. With uniform and independent challenges their probability is at most $2^{-87}$, or $2^{-32.4}$ once we count the prover's cap on grinding and its further tests.
- *Hiding.* Let BLAKE2b be random on the prover's calls too. Let the prover be honest and free of faults, with its timing and memory unseen, and let it make $2^{31}$ attempts, each on 448 truly random bits. Then $2^{128}$ quantum queries, beside $2^{128}$ classical calls, distinguish two witnesses with advantage at most $2^{-78}$. They distinguish the prover from a simulator, which programs one answer per attempt, with advantage at most $2^{-45}$. Section 6 gives the weaker bounds for seeded randomness.

The error $2^{-132}$ is that of the seal alone, and the parameters meet it with no slack. It rests on two of our results about Reed–Solomon codes: Lemmas 2 and 3 of [the page on folded openings](../short-proofs/folded-tower-openings.md), and [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md).

The commitment is opened in three or four *levels*. At each, extraction needs the $N$ committed columns to agree with polynomials of degree below $k$ at enough points. The usual threshold is the *Johnson bound* of about $\sqrt{kN}$ points ([Chapter 6](../../06-short-proofs.md)). At the last level, the polynomial-multiplier test mixes the rows with random polynomials in place of constants, and makes do with 2 to 7% of that.

Published coding bounds give a weaker guarantee for the same protocol. [We compute](../../code/recursion/masked-wallet-aggregation/cited_bounds.py) 76 to 84 bits per round from Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and 65 to 74 from Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), against our 132. These figures are counted level by level, and we have not proved that the levels compose under those bounds.

The theorems end at accepting runs of the wallet proofs' verifiers. Those proofs' own soundness is treated on [a separate page](../short-proofs/recursive-inner-proofs.md).

### What it costs

A seal over 16 pairs [takes 85 kB](../../code/recursion/masked-wallet-aggregation/sizes.py) on average, and one over 910 pairs 152 kB. [Our prototype](../../code/shared/masked-seal/) makes them in [1.1 and 14 core-seconds](../../code/recursion/masked-wallet-aggregation/prototype/summary.out), not counting the check of the wallet proofs as they arrive, which [adds 0.1 and 4.5](../../code/recursion/masked-wallet-aggregation/prototype/admission.out). Verification takes about 4 ms for either, after a load of 0.2 s, and is linear in the size of the wallet verifiers and in the length of the statement. Section 7 has more figures, and the tests that connect the prototype with the protocol written here.

## 2. What a seal proves

A payment is divided into *groups* of four actions (spends or outputs), and an ordinary payment is one group. Each group has two wallet proofs: V for value and membership, and S for spend authority. Their verifiers call no hash but Keccak-f. One seal can cover all the groups of a block.

The seal's verifier has fixed data, the *circuit files*, identified by a tree hash called the *circuit digest* (Section 4). They hold the two wallet verifiers as programs, 19 sizes of seal called *formats*, and some numbers called *advice* for the parameter test of Lemma 3. They also have room for the verifier's source, which would tie the byte encoding to the digest, and which our files leave empty.

Our theorems hold for any circuit files with the parameters and properties stated here and in [the supplement](masked-wallet-aggregation-layouts.md), which gives the formats and byte layouts. The error bounds are computed from [the parameters](../../code/recursion/masked-wallet-aggregation/formats.py). [One program](../../code/recursion/masked-wallet-aggregation/circuit/) builds our files, and [another](../../code/recursion/masked-wallet-aggregation/circuit/section2.out) tests on them the counts and properties stated in this section.

### Fields

A *word* is an element of the field $`F=\mathbb{F}_2(\mathsf{x})`$ with $q=2^{128}$ elements. An integer or string $m$ with bits $m_j$ gives the word $[m]=\sum m_j\mathsf{x}^j$. The subfield $B\subset F$ has $2^{32}$ elements, and a basis $`\mathsf{e}_0=1,\ldots,\mathsf{e}_{31}`$ over $`\mathbb{F}_2`$.

Our codes use the points and polynomials of the additive FFT of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), on a Cantor basis. This basis has $\beta_0=1$ and $`\beta_i^2+\beta_i=\beta_{i-1}`$, and point number $`x<2^{32}`$ is $\omega(x)=\sum x_i\beta_i\in B$. The polynomial $X_I$ is monic of degree $I$, with $X_I(\omega(x))=\prod_j\omega(\lfloor x/2^j\rfloor)^{I_j}$. Following [Diamond and Posen](https://eprint.iacr.org/2024/504), Section 3 reads one vector both as a polynomial in the $X_I$ and as a multilinear one.

We write $\mathrm{eq}(r,i)=\prod(1+r_j+i_j)$, so that $\tilde{f}(r)=\sum\mathrm{eq}(r,i)f(i)$ is the multilinear extension of $f$, and $\vartheta^i=\prod\vartheta_j^{i_j}$. The letters $a,c,d,e,h,i,j,l,m,o,u,x,y$ are local.

### Verifiers as programs

A verifier that follows a hash chain feeds the output of one call into the next. We want all calls to run side by side. So we take the input of every call as given, and add constraints that tie each input to the output before it. We also take as given some *hints*, values such as inverses that are easier to check than to compute.

A *program* has $c$ *calls* and $h$ hints. They are stored in *sites* of 25 *lanes* of 64 bits, the shape of a Keccak state. Sites $`m<c`$ are the calls, and each later site holds twelve hints of two lanes each. An *input* $\mathrm{In}$ gives a value to each lane of a call or hint, and 0 to all other lanes. $\mathrm{Out}(m)$ is Keccak-f of $\mathrm{In}(m)$.

The arithmetic is done on *wires*, each holding a word. There are three kinds.

- A *view* reads lanes. It is $\Gamma([o],[o'])$, where $\Gamma$ is an $`\mathbb{F}_2`$-linear map of 128 bits, and $o$ and $o'$ are XORs of In lanes and of Out lanes of calls.
- A *public word* holds 64 bits of the statement.
- A *sum* adds up a constant, multiples of earlier wires, and products of two earlier wires.

A *constraint* says that a wire is 0, or else is a *lane constraint*, whose two halves each say that an XOR of up to three lanes equals a constant. We write $`\mathsf{C}_P(\mathsf{y},\mathrm{In})=1`$ if and only if all constraints of the program $P$ hold at the public words $\mathsf{y}$. We call $\mathrm{In}$, which spells out a whole run of the verifier, the [*long form*](../systems/proof-tower-machine-checks.md) of a proof.

The circuit files hold two programs. $P_V$ has 716 calls, and its public words are a digest $\mathsf{d}$ and an anchor, of 32 bytes each. $P_S$ has 717 calls, and its public words are one digest, called $\mathrm{item}$.

A validator checks the bytes of a wallet proof by computing some $\mathrm{In}$ from them, with further tests along the way, and then running $`\mathsf{C}_P`$. So bytes that pass give a long form that passes. Lemma S2 of the supplement proves the converse, leaving aside the *relay rule*, a validator's extra test that nonces are the least possible. That lemma assumes a mechanical check of the programs, and [our checker](../../code/recursion/masked-wallet-aggregation-layouts/lemma-check/), which we trust without a proof, accepts ours.

### The statement

The statement is a *list*. It holds $n_c\ge 1$ groups $`(\mathsf{d}_i,\mathrm{item}_i)`$, with neither digest zero, and then a *tail*. The tail is a table $T$ of the anchors that the groups may use. It comes in two kinds.

- A plain tail holds $1\le n_a\le 2^{13}$ anchors $T(j)$. Every group has the *bound* $u_i=n_a-1$, so it may use any of them.
- A tail that ends in 32 bytes of ones holds $n_a=2^{13}$ anchors, and a 16-bit bound $u_i$ for each group. This is meant for one seal over many old blocks, where a group's anchor must be no later than its own block.

Put $T(j)=T(n_a-1)$ for $`n_a\le j<2^{13}`$. The prover claims to know *children*: for each $`i<n_c`$, a triple $`(j_i,\mathrm{In}_i^V,\mathrm{In}_i^S)`$ of an index into $T$ and two long forms. They must pass the check

```math
\mathsf{Chk}=1\Longleftrightarrow\forall i:\ j_i\le u_i<2^{13},\ j_i<n_a,\ \mathsf{C}_{P_V}((\mathsf{d}_i,T(j_i)),\mathrm{In}_i^V)=\mathsf{C}_{P_S}(\mathrm{item}_i,\mathrm{In}_i^S)=1.
```

A format has $n$ *slots*, where $n$ is 16, 32, 64, or one of sixteen multiples of 128 up to 8,192. A list takes the first format with $n\ge n_c$. Slot $`i<n`$ holds group $\min(i,n_c-1)$, so spare slots repeat the last group. The slot's nine public words $`\mathsf{y}_i`$ are that group's $\mathsf{d}$, $\mathrm{item}$ and bound.

### One program for a slot

Every slot runs the same program $P=P_T$, which has 1,433 calls, 1,523 hints and 10,022 constraints. We build it in two moves. The first is a union: we rename the calls, hints, wires and public words of $P_S$ to follow those of $P_V$, and keep all constraints.

The second move replaces the public anchor by a lookup in $T$. The anchor is four public words of 64 bits. In $P_V$, number $e$ of these is read by only one constraint, which equates it with an In lane $o_e$, and no wire reads these four constraints. We drop them, and add one hint that holds the index, the bound, and the borrows from subtracting the first from the second. Their bits are one-bit views $x_d$, $`\bar{u}_d`$ and $h_d$, at bits $d$, $16+d$ and $32+d$ of the hint's first lane, with $`h_0=h_{13}=0`$. One constraint clears the hint's other bits. Products build the selector wires $`\theta'_a=\mathrm{eq}(x_0\ldots x_5,a)`$ and $`\theta''_e=\mathrm{eq}(x_6\ldots x_{12},e)`$. Then we require

```math
\begin{aligned}h_d+h_{d+1}+(\bar{u}_d+x_d)(h_d+x_d)&=0\quad\text{for }d<13,\\ {[u]}+\sum\bar{u}_d\mathsf{x}^d&=0,\\ {[o_{2l}\,\Vert\,o_{2l+1}]}+\sum_e\theta''_e\sum_a\theta'_aT_l(64e+a)&=0\quad\text{for }l<2.\end{aligned}
```

Here $u$ is the slot's bound, $\Vert$ joins two lanes into 128 bits, and $T_0$ and $T_1$ are the two halves of an anchor, which enter as constants taken from the statement.

**Lemma 1 (decoding).** If $`\mathsf{C}_P(\mathsf{y}_i,\mathrm{In}_i)=1`$ for all $`i<n_c`$, then the indices $j_i=\sum 2^dx_d$ and the renamed lanes are children that pass $\mathsf{Chk}$. Conversely, children that pass $\mathsf{Chk}$ give such inputs $`\mathrm{In}_i`$.

*Proof.* Fix a slot. One-bit views are bits, so $\theta'$ and $\theta''$ are unit vectors, and the third line says that $`o_0\,\Vert\cdots\Vert\,o_3=T(j)`$. The second line says that $`u<2^{13}`$ and that its bits are the $`\bar{u}_d`$. In the first line, equal bits $`x_d=\bar{u}_d`$ keep the borrow, and unequal ones set it to $x_d$. By induction, $h_d=1$ if and only if $j\bmod 2^d>u\bmod 2^d$. So $`h_{13}=0`$ says that $j\le u$. Since $u=n_a-1$ or $n_a=2^{13}$, also $`j<n_a`$.

Now put $T(j)$ for the anchor words of $P_V$. The dropped constraints hold, and no other wire changes. Both programs read only lanes of calls and hints, a further property that we ask of the files, and the renaming takes calls to calls and hints to hints. So by induction each wire has the value of its copy in $P$, and both programs accept. For the converse, the renaming is injective, and $j$ and $u$ determine the new hint. ∎

### The witness

Many In lanes are constants or copies, and we need not commit to those. A fixed rule (Section S1 of the supplement) *defines* some lanes of calls and hints as a constant, or as a constant plus an earlier lane. Each definition is a half of a lane constraint, or the sum of two halves. The other 28,734 lanes get *positions* $p$, in order. After substitution, each lane $o$ has a constant $\kappa(o)$, and a position $p(o)$ or none.

The prover commits to bits $W(i,p,z)$, for slot $i$, position $p$ and $`z<64`$. They stand for the inputs $`\mathrm{In}_i(o)=W(i,p(o),\cdot)+\kappa(o)`$. We call $W$ a *witness* if $`\mathsf{C}_P(\mathsf{y}_i,\mathrm{In}_i)=1`$ for all $`i<n`$. The constraints that served as definitions are still proved with the rest. No solution is lost, since by induction on lanes every input that meets the lane constraints has this form.

### The schedule

Wires are not committed. The protocol works back from the constraints to the views by two operations. To *expand* a sum is to replace it by its terms, which takes no interaction. To *open* a product is to reduce it to claims about its factors, and the products of one *stage* are opened together.

For each stage $l=5,\ldots,0$, the circuit files list sums to expand, and then products $uw$ to open, each with the sum that it belongs to. The products are gathered by their factor $u$. The number $E_l$ of these factors is 2,171, 3,319, 3,720, 4,721, 2,484 and 0 in turn.

A wire is *weighted* if a constraint names it, if an expanded sum names it outside its products, or if it is a factor of an opened product. On loading the files, the verifier tests two things. Each weighted sum is expanded once, after everything that gives it weight. And the openings, as a multiset of triples (sum, $u$, $w$), are exactly the products of the expanded sums, each coming after its sum.

### Filling the cube

A sumcheck runs over a whole Boolean cube, but $n$ need not be a power of two. Let $\bar{n}=\lceil\log_2 n\rceil$. In the *absent* slots $`n\le i<2^{\bar{n}}`$ we set all lanes and wires, public words included, to 0. We read each constant $c$ as $`c\,\mathsf{1}(i)`$, where $\mathsf{1}(i)$ is 1 for $`i<n`$ and 0 otherwise.

Sites are treated alike. In slots $`i<n`$, the sites $`m<64\cdot 23`$ (the number of calls, rounded up) are *live*. There the Keccak states are $S_0=\mathrm{In}$, $`S_{l+1}=\chi(\mathsf{L}S_l)+RC_l`$ and $`S_{24}=\mathrm{Out}`$, where $\mathsf{L}$ is Keccak's linear layer, $\chi$ its nonlinear one and $RC_l$ a round constant. At every other $(i,m)$ with $`m<2^{11}`$, all $S_l$ are 0. Since $\chi(0)=0$, every equation holds on the whole cube, once its constants are multiplied by public indicators.

## 3. The oracle proof

The protocol carries a claim from "all constraints hold" down to the committed bits. Steps 1 to 5 are GKR, run on all slots in parallel. Step 6 is a *ring switch*, which turns a claim about bits into one about the field elements that pack them. Steps 0 and 7 to 9 are a commitment in the style of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187)'s Ligerito, with out-of-domain samples. All challenges are public.

### The committed table

A *row* $g\in F^k$ has *places* $`I<k\le 2^{\nu}`$. We read it both as the polynomial $\sum g(I)X_I$ and as $\tilde{g}$ in $\nu$ variables, low bit first. The table of level 0 has 128 rows $`f_{\rho}`$ over $B$, and one row $\pi$ over $F$. Each entry of $f$ packs 32 bits, as $`f_{\rho}(I)=\sum_{c<32}\mathsf{e}_cf(c,\rho,I)`$. We treat $(f,\pi)$ as 256 rows, of which the last 128 all equal $\pi$. So seven variables pick $\rho$, and an eighth chooses between $f$ and $\pi$.

A *unit* is $2^{8+\delta}$ places, where $\delta$ is 1 for $n\ge 128$ and 0 otherwise. The places in use fall into four ranges. An honest prover fills the first three ranges of $f$, and all of $\pi$, with uniform *masks*, and leaves any unused places of $f$ at 0.

| Places | Range | What $f$ does there |
| --- | --- | --- |
| *low* | 0 to 1,023 | hides the samples and the opened columns |
| *pad* | 1,024 to 3,071 | hides the pads, which $\pi$ holds here, when step 7 mixes $\pi$ with $f$ |
| *ring* | one unit, from 3,072 | hides the unpadded words $\Xi_c$ and $e_0$ of steps 6 and 7 |
| *data* | further units $(a,u)$ | holds $W$ |

To lay out $W$, split $i=(a,i')$ and $p=(u,p')$, with $\min(7,\bar{n})$ low bits in $i'$ and $14+\delta$ in $(i',p')$ together. A bijection of bit positions (Section S1 of the supplement) maps $(i',p',z)$ to $c$, $\rho$ and a place in the unit, with $c$ made of two bits of $p'$ and three of $z$. Then $W(i,p,z)$ is that bit of unit $(a,u)$. Units exist for $`a<\lceil n/128\rceil`$ and for each $u$ that holds a position. Elsewhere on $`i<2^{\bar{n}}`$ and $`p<2^{15}`$, we set $W=0$.

### Rounds with pads

A round *of degree* $d$ draws uniform challenges in $F$, and asks that at least $\lceil\log_2 d\rceil+4$ further challenge bits, the *grinding bits*, be zero. This brings an error of $d/q$ down to $2^{-132}$.

The verifier keeps a word $v$, and a linear form $\lambda\in F^k$ on the pad places. In steps 2 to 7, unless a word is called *clear*, the prover sends the true word plus the next pad $\pi(1024),\pi(1025),\ldots$. Each update has the form $v:=c_0v+\sum c_jm_j+\text{public}$ in the sent words $m_j$. With it, $\lambda$ becomes $c_0\lambda$ plus $c_j$ at the pad of each $m_j$. The value really claimed is $`v^{*}=v+\langle\lambda,\pi\rangle`$. It obeys the same update in the *read* words, which are the sent words plus their pads.

Three kinds of round have degree 2. In each, the claim fixes one coefficient of a quadratic $\mathsf{h}(Y)$, the prover sends the other two as $m$ and $m'$, and the verifier draws $y$. The new claim is about $\mathsf{h}(y)$.

| Round | Claim $`v^{*}`$ | $m,m'$ are coefficients of | New $v$ |
| --- | --- | --- | --- |
| *sum* | $\mathsf{h}(0)+\mathsf{h}(1)$ | $1,Y^2$ | $m+yv+(y+y^2)m'$ |
| *eq*, on $r_j$ | $(1+r_j)\mathsf{h}(0)+r_j\mathsf{h}(1)$ | $Y,Y^2$ | $v+(r_j+y)m+(r_j+y^2)m'$, and then $r_j:=y$ |
| *cross* | the coefficient of $Y$ | $1,Y^2$ | $m+yv+y^2m'$ |

The first two are sumcheck rounds, on a sum of tables of values and of products of two such tables. To *fold* a table on one bit at $y$ is to replace its halves $f_0,f_1$ by $(1+y)f_0+yf_1$, and the true $\mathsf{h}(Y)$ is the sum with every table folded at $Y$. In an eq round the sum is weighted by $\mathrm{eq}(r,\cdot)$, the bit is $j$, and $\mathsf{h}$ leaves out that bit's factor of eq. A cross round halves an inner product. If $\mathsf{A}=(\mathsf{A}',\mathsf{A}'')$ and $\mathsf{B}=(\mathsf{B}',\mathsf{B}'')$, then $\langle\mathsf{A},\mathsf{B}\rangle+\Lambda$ is the coefficient of $Y$ in

```math
\mathsf{h}(Y)=\langle\mathsf{A}'+Y\mathsf{A}'',Y\mathsf{B}'+\mathsf{B}''\rangle+Y\Lambda.
```

### The inner product

The subprotocol $\mathrm{IP}(E)$ makes a claim $`\sum_{e<E}\mathsf{A}_e\mathsf{B}_e+\Lambda`$ linear. Append the *idle* entry, in which $`\mathsf{A}_E`$ is the next pad and $`\mathsf{B}_E=0`$. While the length $E'$ exceeds 1, cut both vectors at $\lceil E'/2\rceil$, fill up with 0, and run a cross round.

Let $y(e)$ be the product of the challenges of the rounds in which entry $e$ lay in the second half, $y'(e)$ the same for the first half, and $\varpi$ the product of all the challenges. The claim has become $\bar{\mathsf{A}}\bar{\mathsf{B}}+\varpi\Lambda$, with $`\bar{\mathsf{A}}=\sum y(e)\mathsf{A}_e`$ and $`\bar{\mathsf{B}}=\sum y'(e)\mathsf{B}_e`$. The prover sends a clear word $a$, honestly $\bar{\mathsf{A}}$, and the verifier draws $\gamma$ (degree 1). It adds $\gamma a$ to $v$, and $\gamma y(E)$ to $\lambda$ at the idle pad. The claim is now

```math
\sum_{e<E}\big(\gamma y(e)\mathsf{A}_e+ay'(e)\mathsf{B}_e\big)+\varpi\Lambda.
```

### From the constraints to the committed bits

**0. Commit.** The prover sends an oracle $\mathsf{U}$, whose *column* $`x<N`$ holds the values, or *symbols*, of all $`f_{\rho}`$ and $\pi$ at $\omega(x)$. Several tables may be close to an oracle, and samples serve to single out one. The verifier draws 14 *coded samples* $`\zeta_{\iota}\in F^{8+\nu}`$. These are uniform except in the ninth and tenth place coordinates, which are $\omega(\iota)$ and $\omega(\iota)^2+\omega(\iota)$ to save the prover time. For each sample the prover sends two clear words: the *value* $`v_{\iota}`$ of the table's multilinear extension there, and its *slope* $`s_{\iota}`$ in the first variable.

**1. Constraints.** The verifier draws $r\in F^{\bar{n}}$ and $\vartheta\in F^{14}$ (degree 32). Constraint $j$ gets the weight $\vartheta^j$, with a lane constraint read as one word, and their weighted sum is claimed to be $v=0$. From stage to stage the claim keeps the form

```math
\sum_i\mathrm{eq}(r,i)\Big[\sum o(w)w(i)+\sum o(w,w')w(i)w'(i)\Big],
```

over the unexpanded wires, the lane constraints and the unopened products, with public weights $o$.

**2. Stages.** For $l=5,\ldots,1$, first expand the stage's sums: pass each sum's weight to its terms, and add its weighted constant times $\tilde{\mathsf{1}}(r)$ to $v$. Run $\bar{n}$ eq rounds, in which a product to be opened in this stage is two tables. Every other term is one table, and for a product that waits, this is the table of its values $w(i)w'(i)$. They leave an inner product of $`\mathsf{A}_u=\tilde{u}(r)`$ and $`\mathsf{B}_u=\sum_wo(u,w)\tilde{w}(r)`$, with all other terms in $\Lambda$. Run $\mathrm{IP}(E_l)$. The verifier **checks** that $\varpi\ne 0$, divides $v$, $\lambda$ and the claim by $\varpi$, and adds the weights of $\mathsf{A}$ and $\mathsf{B}$ to $o$.

**3. Split.** Expand the sums of stage 0, and move constants and public words into $v$, summed over $`i<n`$ with the weights $\mathrm{eq}(r,i)$. Views are linear in bits, so the claim has one term for the inputs and one for the outputs, with public weights:

```math
\langle U^{(1)},\widetilde{\mathrm{In}}(r)\rangle+\sum_m\langle U'(m),\tilde{S}_{24}(r;m)\rangle.
```

The prover sends $v^{(1)}$ for the first term. The verifier sets it aside with $r^{(1)}=r$, and adds it to $v$, which leaves the second. Eleven sum rounds fold $m$ at a point $r'$, and $U'$ to $U\in F^{25\times 64}$.

**4. Layers.** For $l=23,\ldots,0$, the claim is $`\langle U,\tilde{S}_{l+1}(r,r')\rangle`$. Remove the round constant by adding to $v$ the product of $\langle U,RC_l\rangle$ and the extension, at $(r,r')$, of the indicator of live sites. Run $\bar{n}+11$ eq rounds, one on each bit of $(i,m)$, on the tables of $\Theta=\mathsf{L}S_l$. Keccak's $\chi$ acts on rows of five bits, as $`\chi(\Theta)_x=\Theta_x+\Theta_{x+2}+\Theta_{x+1}\Theta_{x+2}`$ with $x$ modulo 5. A weighted sum of the five outputs needs only three products:

```math
\sum_xU_x\chi(\Theta)_x=\Theta_1(U_0\Theta_2+U_4\Theta_0)+\Theta_3(U_1\Theta_2+U_2\Theta_4)+\Theta_4\cdot U_3\Theta_0+\sum_x(U_x+U_{x+3})\Theta_x.
```

The state's 320 rows thus give an inner product of 960 terms in the folded $\tilde{\Theta}$, with the last sum as $\Lambda$. Run $\mathrm{IP}(960)$, with no check or division. The claim is now a linear one, $\langle U'',\tilde{\Theta}\rangle$, and $U:=\mathsf{L}^TU''$ makes it a claim about $S_l$.

**5. End batching.** Two claims about $\mathrm{In}$ remain. The verifier draws $\mu$ (degree 1) and puts $v:=v^{(1)}+\mu v$, tracking the pad of $v^{(1)}$ in $\lambda$. Put $r^{(2)}=r$, and $`U^{(2)}(m,\cdot)=\mu\,\mathrm{eq}(r',m)U`$ on live sites. Move the constants $\kappa(o)$ into $v$, and add up each $U^{(j)}$ over the lanes that share a position. The claim is

```math
\sum_{j=1,2}\sum_{p,z}U^{(j)}(p,z)\tilde{W}(r^{(j)};p,z).
```

Then 21 sum rounds fold $(z,p)$ at a point $b$, leaving $\sum_j\tilde{U}^{(j)}(b)\tilde{W}(r^{(j)};b)$. By the layout of $W$ this is

```math
\sum_c\mathrm{eq}(b',c)\sum_{\rho,I}\Omega_0(\rho,I)f(c,\rho,I),
```

where $b'$ is five coordinates of $b$, and the public weight $\Omega_0$ is 0 outside the data units.

The next step reveals the inner sums, so we first mix in the ring unit. On that unit, let $\Omega_1$ be the eq weight that $(r^{(1)},b)$ gives to $\rho$ and to the place within a unit. Elsewhere let it be 0. The prover sends $a'$, honestly the last display with $\Omega_1$ for $\Omega_0$. The verifier draws $\mu'$ (degree 1) and adds $\mu'a'$ to $v$, and the weight becomes $\Omega=\Omega_0+\mu'\Omega_1$.

**6. Ring switch.** The prover sends clear words $\Xi_c$ for $`c<32`$, honestly $\sum\Omega(\rho,I)f(c,\rho,I)$. Squaring is additive and fixes bits, so honest words satisfy $`\sum_c\mathsf{e}_c\Xi_c^{2^j}=\langle\Omega^{2^j},f\rangle`$, which is a claim about the packed rows. This is the switch of Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe beside their own. The verifier draws $`\varsigma_0,\ldots,\varsigma_{32}`$ (degree 1) and puts

```math
v:=\varsigma_{32}\Big(v+\sum_c\mathrm{eq}(b',c)\Xi_c\Big)+\sum_{j<32}\varsigma_j\sum_c\mathsf{e}_c\Xi_c^{2^j}.
```

The claim is $\langle\alpha,f\rangle$, with $`\alpha=\sum_{j<32}\varsigma_j\Omega^{2^j}`$.

**7. Folds.** Seven sum rounds fold $\rho$ at $y_1,\ldots,y_7$, low bit first. They take $\alpha$ to $\alpha'$, and $f$ to a single row $\psi$. Now $v$ itself should equal $\langle\alpha',\psi\rangle+\langle\lambda,\pi\rangle$, which is a sum over the eighth variable. So one more sum round takes care of all the pads. Its words $(e_0,e_2)$ are clear and its challenge is $y_8$. It leaves the claim $v=\langle\alpha'',g\rangle$, with

```math
g=(1+y_8)\psi+y_8\pi,\qquad\alpha''=(1+y_8)\alpha'+y_8\lambda.
```

The samples follow the folds. Before each $y_j$ with $j>1$ the prover sends new slopes, clear. After each of the eight challenges, $`v_{\iota}:=v_{\iota}+(y_j+\zeta_{\iota,j})s_{\iota}`$.

We call steps 1 to 7 $\Pi$. All later words are clear.

### Opening the folded row

The row $g$ is still too long to send. So the prover commits to it as a new, smaller table, and the verifier compares it with a few columns of the old one.

**8. Levels.** A format has 3 or 4 levels, each with its own $N$, $k$, $\nu$, number of folds $R$ and number of opened columns $t$. At level 0, $R=8$, and later it is 4 or 5. A superscript $+$ marks the next level up, which has $k^{+}=k/2^{R^{+}}$ and $\nu^{+}=\nu-R^{+}$. The prover writes $g$ as the table $f_j^{+}(I)=g(2^{R^{+}}I+j)$ over $F$, with $`j<2^{R^{+}}`$. It commits to this as in step 0, with $R^{+}+3$ uniform samples, or as in step 9 if the next level is the last.

The verifier draws $t$ *points* $x$, each a uniform 64-bit number reduced modulo $N$, and a challenge for each point and each sample of the current level. Let $`\mathsf{U}_{\mathbf{y}}(x)`$ be column $x$ folded at the level's challenges $\mathbf{y}$. It should equal $g$ at $\omega(x)$. Likewise the *last values* $`v_{\iota}`$, those left by the folds, should equal $\tilde{g}$ at the samples' place coordinates. So the verifier adds each $`\mathsf{U}_{\mathbf{y}}(x)`$ and $`v_{\iota}`$, times its challenge, to $v$. It adds the same multiples of $X_I(\omega(x))$ and of $`\mathrm{eq}(\zeta_{\iota},I)`$, on place coordinates, to the weight. Then $R^{+}$ sum rounds with slopes fold $j$, giving a new $g$ and a new weight.

**9. Last level.** Here the polynomial-multiplier test replaces the samples. After the oracle $\mathsf{U}$, the verifier draws *seeds* $`\xi_j,\xi'_j`$ for $j\le r_0$, where the level sets $r_0$. They define a multiplier $`M_i=\sum_j\xi_j{\xi'_j}^{\,i}X_j`$ for each row $`i<2^R`$. The prover sends $g'\in F^{k+r_0}$, honestly $\sum M_if_i$. After the points of the level below and the $R$ sum rounds (degree 2), it sends the whole folded row $h\in F^k$. The verifier draws $t$ points. It **checks** that $`g'=\sum M_i\mathsf{U}_i`$ and $`h=\mathsf{U}_{\mathbf{y}}`$ at each, and that $v$ is the inner product of $h$ with the folded weight.

Each level also sets two numbers $\mathsf{g}$ and $\mathsf{g}'$. Its samples, seeds and folds with slopes have $\mathsf{g}+4$ grinding bits, and its points have $\mathsf{g}'$.

## 4. Knowledge soundness

The proof has two halves. First we pretend that the oracle encodes some table, and show that a false claim about that table stays false through $\Pi$, unless a challenge falls in a small *bad* set. Then we show that the levels bind the prover to one table, and let us decode it.

### A false claim stays false

Fix a table $(f,\pi)$. Sent and read words then determine each other, so the pads give a cheating prover no new freedom. A *claim* is a read value $`v^{*}`$ together with a function $\Phi$ of tables, both named by the transcript. Its *defect* is $`v^{*}+\Phi(f,\pi)`$, which is zero exactly when the claim is true. Each prefix of the transcript has a vector $\mathcal{E}$ of defects, one for each pending claim.

A round is *faithful of degree* $d$ if two things hold. First, the new defects are, up to nonzero factors, the values at its challenges of polynomials of total degree at most $d$, which are fixed by the table, the prefix and the prover's message. Second, if all these polynomials are zero and the round's checks pass, then $\mathcal{E}$ was zero.

When $\mathcal{E}\ne 0$, we call the zeros of the first nonzero polynomial bad. Off them, a check fails or $\mathcal{E}$ stays nonzero. Their *density*, the probability that a uniform draw is among them, is at most $d/q$, and each grinding bit halves it. This is Lemma 1 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md), whose method we follow.

**Lemma 2 (faithful rounds).** Sum, eq and cross rounds are faithful of degree 2, and the last round of IP is faithful of degree 1.

*Proof.* The read words and $`v^{*}`$ determine a polynomial $`\mathsf{h}^{*}`$ of degree at most 2 that meets the claim, and the new $`v^{*}`$ is $`\mathsf{h}^{*}(y)`$. So the new defect is $`(\mathsf{h}^{*}+\mathsf{h})(y)`$, while the old one is a linear form in the coefficients of $`\mathsf{h}^{*}+\mathsf{h}`$.

In IP, the idle entry leaves the claim unchanged, since $`\mathsf{B}_E=0`$. Let $e$ be the defect before $a$ is sent. The new value $`v^{*}+\gamma a`$ should equal $\gamma\bar{\mathsf{A}}+a\bar{\mathsf{B}}+\varpi\Lambda$, so its defect is $e+(a+\bar{\mathsf{A}})(\bar{\mathsf{B}}+\gamma)$. This is zero for all $\gamma$ only if $a=\bar{\mathsf{A}}$ and $e=0$. Moving the idle pad's term into $\lambda$ keeps the defect. ∎

**Theorem 1 (soundness for a fixed table).** Take a table whose $W$ is not a witness. Each round of $\Pi$ has a bad set of density at most $d/q$ before grinding, where $d$ is the round's degree. If no challenge is bad, then a check fails, or $v\ne\langle\alpha'',g\rangle$ for the table's fold $g$.

*Proof.* Let $\mathcal{E}$ start as the values of all constraints in all slots, so that it is nonzero. We check that each step is faithful.

*Step 1.* The weights $\mathrm{eq}(r,i)\vartheta^j$, for $`j<2^{14}`$, are linearly independent polynomials of degree at most $\bar{n}+14\le 27$.

*Step 2.* Expanding is an identity on the cube, absent slots included. After eq rounds on all bits of $i$, in any order, a product of two tables has become $\tilde{u}(r)\tilde{w}(r)$. A single table $f$, which may hold the values of a product that waits, has become $\tilde{f}(r)=\sum_i\mathrm{eq}(r,i)f(i)$. So $\Lambda$ has the form of step 1 at the new $r$, and dividing by $\varpi$ restores its weights. By the tests on the schedule, $\mathsf{A}$ and $\mathsf{B}$ are linear in wires not yet expanded, and $o(u,w)$ is the final weight of an expanded sum. Every product is opened after its sum and none in stage 0, so after the last expansion no sum or product is left.

*Step 3.* The old defect $e$ splits into $e^{(1)}$, which waits until step 5, and $e+e^{(1)}$. Both vanish only if $e$ does. Constraints read Out only at calls, so $U'$ is zero off the live sites.

*Step 4.* The weight $U$ does not depend on $(i,m)$, and $\chi$ has no constant term. So once the round constant is removed, the summand has the displayed form on the whole cube. The map $\mathsf{L}$ is $`\mathbb{F}_2`$-linear inside a site, so it commutes with folds, and $`\langle U'',\tilde{\Theta}\rangle=\langle\mathsf{L}^TU'',\tilde{S}_l\rangle`$.

*Step 5.* The two defects become $e^{(1)}+\mu e$. Later a defect $e$ becomes $e+\mu'e'$, where $e'$ is that of $a'$. Units exist for exactly the slots $`i<n`$, so $`\mathrm{In}_i(o)=W(i,p(o),\cdot)+\kappa(o)\mathsf{1}(i)`$ on the cube. An eq weight is a product over bit positions, which the layout only permutes. The five that make up $c$ belong to $(p,z)$, so both terms share $b'$.

*Step 6.* Let $d_c$ be the defect of $\Xi_c$. Squaring is additive and fixes bits, so the new defect is

```math
\varsigma_{32}\Big(e+\sum_c\mathrm{eq}(b',c)d_c\Big)+\sum_{j<32}\varsigma_j\sum_c\mathsf{e}_cd_c^{2^j}.
```

If this is the zero form, then taking $2^j$-th roots gives $`\sum_c\mathsf{e}_c^{2^{32-j}}d_c=0`$ for all $j$. The Moore matrix of a basis is invertible, so every $d_c$ is 0, and then so is $e$.

*Step 7.* The 128 copies of $\pi$ fold to $\pi$, so $g$ is the table folded eight times. ∎

### From an oracle to a table

A table or row *fits* an oracle at the points where their columns agree. We need to pass from a folded row that fits back to a table that fits, and we quote two results that do so.

**Levels with samples** (Lemmas 2 and 3 of [the page on folded openings](../short-proofs/folded-tower-openings.md)). Let $`2\le k<N`$ and $k\le 2^{\nu}$. Take integers $j\ge 0$, $D\ge 1$ and $a$, with $k+(R+1)j\le a\le N$ and $a^2>N(k-1)$. For $\tau$ uniform samples, or $\tau+3$ coded ones, put

```math
A=a+(R-1)j,\qquad\mathcal{J}=\Big\lfloor\frac{N(a-k+1)}{a^2-N(k-1)}\Big\rfloor,\qquad\eta=\sum_{i=1}^{R}\bigg(\Big(\frac{q\mathcal{J}}{D}\Big)^3\Big(\frac{R+\nu-1}{q}\Big)^{\tau}\bigg)^{1/i}.
```

Here $A$ is the agreement that we ask for, and $\mathcal{J}$ is Johnson's bound on the number of tables that fit on $a$ points. The samples have a bad set of density at most $\eta$, and each fold has one of density at most $(D+1+\lfloor\frac{N-a}{j+1}\rfloor)/q+\eta$. The oracle, samples, values and first slopes fix a set $\mathcal{L}$ of at most one table, of the oracle's shape (at level 0, a pair $(f,\pi)$ with $f$ over $B$). Off the bad sets, suppose that a row has the last values and fits $`\mathsf{U}_{\mathbf{y}}`$ on a set $\mathcal{S}$ of at least $A$ points. Then it is the fold of the member of $\mathcal{L}$, which fits $\mathsf{U}$ on all but $Rj$ points of $\mathcal{S}$.

**The last level** (Theorem 1(b) of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md)). Let $A\ge k+3r_0+1$. The seeds have a bad set of density at most

```math
\epsilon_1=(2^R/q)^{r_0+1}\binom{N}{k+2r_0+1}\Big/\binom{A-r_0-1}{k+r_0}.
```

Off that set, suppose that $g'$ fits $`\sum M_i\mathsf{U}_i`$ on a set $\mathcal{S}$ of at least $A$ points. Then the rows are fractions with a common denominator: $`\Delta\mathsf{U}_i=\Psi_i`$ on $\mathcal{S}$, for polynomials with $\Delta\ne 0$, $\deg\Delta\le r_0$ and $`\deg\Psi_i<k+r_0`$.

Our points are drawn modulo $N$, so each has probability at most $1/N+2^{-64}$. All $t$ of them fall in a given set of fewer than $A$ points with probability at most $\epsilon_2=((A-1)(1/N+2^{-64}))^t$.

The verifier confirms that these errors are small when it loads the circuit files. It works in integers, and the advice gives it $a$, $j$ and $D$, with two numbers $L$ and $u$ that serve to bound $\mathcal{J}$ and $\eta$. All 70 levels of our formats [pass the test](../../code/recursion/masked-wallet-aggregation/advice.py).

**Lemma 3 (parameter test).** Let the advice consist of integers that are not negative. At each level with samples, let the verifier test that $\tau=R+3$, $`2\le k<N`$, $k\le 2^{\nu}$ and $D\ge 1$, and that

1. $k+(R+1)j\le a\le N$;
2. $`Na+LN(k-1)<(L+1)a^2`$;
3. $L^3(R+\nu-1)^{\tau}\le\min(u^RD^3,q-1)$;
4. $N/(j+1)+D+1+u+R\le 2^{\mathsf{g}}$, with 2 more on the left at level 0;
5. $\epsilon_2+1/q\le 2^{\mathsf{g}'-132}$.

At the last level, let it test that $`k+3r_0<A\le N`$, $\epsilon_1\le 2^{\mathsf{g}}/q$ and $\epsilon_2\le 2^{\mathsf{g}'-132}$. Then the bad set of the samples has density at most $2^{\mathsf{g}}/q$. So does that of each fold with slopes, even when we add the two roots of its sum round.

*Proof.* Test 2 reads $(L+1)(a^2-N(k-1))>N(a-k+1)>0$, so $\mathcal{J}\le L$. By test 3, the base of the powers in $\eta$ is at most $(u/q)^R$ and at most $q^{1-R}$, so $q\eta\le u+R-1$. As $a>j$, we have $1+\frac{N-a}{j+1}\le\frac{N}{j+1}$. Add $D+2$ and apply test 4. ∎

Behind a Merkle root, some columns may never have been hashed at all. So we let each column of an oracle be either *found* or *erased*, and let the verifier reject if it reads an erased one.

We also put the result in the form of *round-by-round knowledge soundness*, Definition 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). This asks for a set of *doomed* prefixes, which holds the empty prefix and no accepted transcript. Whenever the next challenge leaves that set with probability above the error, an extractor must find a witness.

**Theorem 2 (knowledge soundness of the IOP).** In each of the 19 formats, every prefix has a bad set of density at most $2^{-132}$, grinding included. An extractor maps each accepted transcript with no bad challenge to a witness $W$, which is fixed after step 0. Lemma 1 decodes it to children that pass $\mathsf{Chk}$.

Call a proper prefix doomed if it has no bad challenge, and a complete transcript doomed if it is rejected. This gives round-by-round knowledge soundness with error $2^{-132}$. The extractor reads the challenges, and is needed only at the last draw.

*Proof.* Read erased columns as zero. After the folds of a level, call a row $g$ *valid* if it meets the claim, has the last values, and fits $`\mathsf{U}_{\mathbf{y}}`$ on at least $A$ found points. We will pass validity down from each level to the one below.

The last level needs a set $\mathcal{L}$ too. Let the seeds not be bad, and let $g'$ fit on at least $A$ points. Fix the fractions $`\varphi=(\Psi_i/\Delta)_i`$ that the quoted result gives for the set of all points where $g'$ fits. Put $`\mathcal{L}=\{\varphi\}`$ if they are all polynomials of degree below $k$. In every other case $\mathcal{L}$ is empty.

*The bad sets* are those quoted above, and the following.

1. In $\Pi$, those of Theorem 1 for the member of $\mathcal{L}$, if its $W$ is not a witness.
2. At the points of a level, if the member $g$ of $\mathcal{L}^{+}$ is not valid: the tuples within the found points that $g$ fits, if these are fewer than $A$. With any other tuple of found points, the challenges that make the merged claim true.
3. At the folds of later levels, the two roots, if the member of $\mathcal{L}$ has a false claim. At the last level, if $\varphi$ is nonzero modulo $`F[X]_{<k}`$, the one challenge that makes its fold zero there.
4. At the last points, the tuples within the found points that pass both checks, if these are fewer than $A$.

In item 2, any other tuple leaves one of the merged equations false. The defect is then a nonzero affine form in challenges that are independent of the points (a repeated point gets two). So the density is at most $\epsilon_2+1/q$. The two cases of item 3 exclude each other, so a last fold has at most two bad challenges. Lemma 3 and the grinding bits give $2^{-132}$ everywhere.

*Going down.* Take an accepted transcript with no bad challenge. By item 4, at least $A$ found points pass, so $\varphi$ exists. The polynomial $\Delta h+\sum\mathrm{eq}(\mathbf{y},i)\Psi_i$ vanishes at these points and has degree below $k+r_0$, so it is zero, and $h$ is the fold of $\varphi$. Since $h$ is a polynomial of degree below $k$, item 3 gives $\varphi\in\mathcal{L}$. The last check makes the claim about $\varphi$ true after the folds, and hence before them. By item 2, $\varphi$ is a valid $g$ for the level below. So it is the fold of that level's member of $\mathcal{L}$, whose claim is true in turn. We repeat this down to level 0, where item 1 gives a witness.

*The extractor* follows the same path. At the last level it takes the found points where $g'$ fits, and $\varphi$ fits all but the $e=r_0$ possible roots of $\Delta$. At each lower level it takes those where the decoded $g$ fits, and the table fits all but $e=Rj$. There are at least $A\ge k+2e$ such points, so unique decoding finds each row.

Finally, before the last draw only a bad challenge leaves the doomed set. If the last draw accepts with probability above $2^{-132}$, then some accepted tuple is not bad, and the extractor succeeds without reading it. ∎

[We compute](../../code/recursion/masked-wallet-aggregation/levels.py) the errors of all 70 levels in exact arithmetic. The table gives the fewest bits per round, grinding included and rounded down, against the target of 132. The 754 to 1,015 rounds of $\Pi$ also have 132 at worst.

| Levels | Samples or seeds | Folds | Points |
| --- | --- | --- | --- |
| level 0 (19) | 135.4 | 132.12 | 132.04 |
| middle (32) | 134.3 | 132.03 | 132.13 |
| last (19) | 137.5 | 133 | 132.0008 |

The extractor is efficient. The rows of a level have their errors in one common set, which a single random mix of the rows locates (Lemma S1 of [the supplement](masked-wallet-aggregation-layouts.md)). A miss has probability below $2^{-112}$, and is noticed and redone. [We estimate](../../code/recursion/masked-wallet-aggregation/extractor_cost.py) $2^{29.6}$ field products in all at 16 slots, and $2^{35.2}$ at 8,192. Locating the errors row by row is deterministic, and [adds at most](../../code/recursion/masked-wallet-aggregation/summary.py) $2^{37.3}$.

### With a hash

We compile the IOP by the transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) (BCS), in which oracles become Merkle trees and challenges become hashes of the transcript. The hash $`G(\text{tag}\,\Vert\,\mathrm{cv}\,\Vert\,\text{data})`$ is BLAKE2b-512 under a fixed 16-byte personalization string, on an 8-byte tag, a 32-byte chaining value and 88 bytes of data. Both the seal and the circuit digest use the layout of Section 3 of [the page on short towers](short-proof-tower.md).

A *session id* hashes the circuit digest, the tree of the list, $n_c$, the length of the tail, the format number, which the verifier derives from $n_c$, and a free 32-byte *salt*. The transcript is a chain of numbered calls from the session id. Each absorbs four words or a root, and a *draw* of challenges absorbs the remaining words and a nonce. A column is also hashed by a chain from the session id, of up to six calls, and each level has one tree.

Section 4 of that page calls circuit files *admissible* for $\mathsf{Chk}$ if (i) they have bad sets of density $\varepsilon$ and an extractor of witnesses, (ii) a decoder turns witnesses into passing children, and (iii) none of these depends on $G$, and neither does the circuit or $\mathsf{Chk}$. Its Theorem 1 then turns each attacker $\mathcal{A}$ into an attacker $\mathcal{B}$ against an ideal functionality, where a list passes only if passing children are handed in.

**Theorem 3 (knowledge soundness with an ideal hash).** The circuit files are admissible for $\mathsf{Chk}$ with $\varepsilon=2^{-132}$. Let $G$ be a random function on its inputs, and let all other hashing be ordinary code. Then every event in the games of that page has

```math
|P_{\mathcal{A}}-P_{\mathcal{B}}|\le c\,2^{-132}+c^2\,2^{-257},
```

where $`P_{\mathcal{A}}`$ is its probability with $\mathcal{A}$ against the real verifier, and $`P_{\mathcal{B}}`$ its probability with $\mathcal{B}$ against the functionality. The number $c$ counts the classical calls of all parties. In that page's model one may also invert BLAKE2b's cipher. The mode $G$ uses one input of the cipher for each key, so by Lemma 2 there an inverse call counts as a call to $G$, at no further loss. With quantum queries, the bound of that page's Theorem 1 holds.

The classical bound [reaches 1](../../code/recursion/masked-wallet-aggregation/hiding/bounds.py) at $2^{128.4}$ calls. With $2^{40}$ lists, the quantum one does so at $2^{64.9}$ queries beside $2^{80}$ calls, or at $2^{51.7}$ beside $2^{100}$. The quantum bound is on the square root of a probability. Beside $2^{80}$ calls, an event that the functionality excludes has probability at most about 1/4 at $2^{64}$ queries, and $2^{-9.9}$ at $2^{60}$.

*Proof.* Conditions (i) and (ii) are Theorem 2 and Lemma 1. They may depend on $T$ and the $u_i$, which are in the list and so are hashed before every challenge. For (iii), the programs are fixed gates, and Keccak-f is ordinary code.

It remains to see that the verifier follows the layout. Section S2 of the supplement defines its calls. Each is a line of the layout's table, and its fields are in range in all 19 formats. The format fixes how many words each call absorbs, so filling with zeros is injective. The challenges of a round come from calls that differ only in one field of the tag. The next state, the first challenge and the grinding bits are disjoint bytes of output. ∎

The bounds of Theorem 3 count calls and queries. They leave out the time of $\mathcal{B}$, which is the attacker that everything below the seal must resist. $\mathcal{B}$ records every call and decodes each accepted list once. By the estimate above, $2^{40}$ lists of the largest format take [$2^{75.2}$ field products](../../code/recursion/masked-wallet-aggregation/hiding/bounds.py). Against quantum queries, Section 6 of the page on short towers keeps the record in quantum RAM, at more than $2^{97}$ gates for $2^{80}$ calls. Online extraction also needs an index for walks. By Lemma 5 there, the index adds to the square root a term that does not depend on the size of its table. This term is about $2^{-5.4}$ at $2^{80}$ calls, and more than 1 beyond $2^{83.6}$. So beside $2^{100}$ calls, that page extracts online only with a sorted list, in time quadratic in the calls.

### What is left to the wallet proofs and the ledger

The children are long forms, or by Lemma S2 bytes that validators accept, the relay rule aside. The next step down is Theorem 3 of [the page on the wallet proofs](../short-proofs/recursive-inner-proofs.md), which gives them 136 bits per round by the polynomial-multiplier test. For the same protocol, published coding bounds guarantee about 39 from one pair of seeds, and further arguments of ours raise this to between 46 and 55 (Section 5 there). That theorem treats the wallet proofs' hash as an oracle, whereas the seal runs it as code, so joining the two takes the heuristic of Section 7.

The check $\mathsf{Chk}$ does not tie $`\mathsf{d}_i`$ to $`\mathrm{item}_i`$, refuse repeated groups, or test that the anchors, bounds and salt are the right ones. The ledger must do all of these.

## 5. Completeness

The verifier divides by $\varpi$ in step 2, and that is the only place where it can reject an honest prover.

**Theorem 4 (completeness).**

- (a) Children that pass $\mathsf{Chk}$ give a witness $W$, in which spare slots copy the last group.
- (b) Take any witness, any masks, and any challenges whose grinding bits are zero. The prover that sends true words has $v=\langle\alpha',\psi\rangle+\langle\lambda,\pi\rangle$ after $y_7$. It is accepted unless one of the 61 challenges of the cross rounds in step 2 is zero.
- (c) The formats use 1,471 to 1,993 pads, which fit the 2,048 pad places, as the verifier tests on loading. With nonces below $2^{32}$, and the salt aside, the proofs of (b) have between 30,292 and 200,288 bytes, inside the verifier's range of 8,192 to $2^{18}-1$.

*Proof.* (a) is Lemma 1, since a spare slot has the public words of the last group, and passing to positions loses no solution.

(b) All constraints are zero, so the first claim has no defect. In each round $`\mathsf{h}^{*}=\mathsf{h}`$, the true words $a$, $v^{(1)}$, $a'$ and $\Xi_c$ have no defect, and the other steps in the proof of Theorem 1 are identities. A multilinear extension is affine in each coordinate, so $`v_{\iota}+(y_j+\zeta_{\iota,j})s_{\iota}`$ is its value with $y_j$ put in. Folding columns commutes with evaluation, $X_I(\omega(x))$ factors over the bits of $I$, and $`\deg\sum M_if_i<k+r_0`$.

(c) [We count](../../code/recursion/masked-wallet-aggregation/levels.py) the words, the roots, the nonces in their short and long encodings, from 1 to $t$ columns per level, and at most one sibling for each parent in a tree. ∎

The theorem starts from passing children. That a correct payment has wallet proofs that pass depends on the compiler of their programs, and we have not proved it.

## 6. Hiding

The masks of an honest block prover hide the wallet proofs and the indices $j_i$ from readers of the chain. They do nothing against whoever relays the wallet proofs, who sees their anchors. The order of the list, its tail and the salt are public, and must be derived from chain data, since a tight bound $u_i$, for instance, would give away $j_i$.

A dishonest prover can use its masks, salt, nonces and unused places as a covert channel. Still, a seal is a function of the wallet proofs, the list, the salt and the prover's randomness, so under any hash it shows no more than those. A wallet's secrets thus rest on the hiding of its own proofs. [Our page on hiding](../zero-knowledge/masked-proof-hiding.md) proves that at other sizes, and we assume it at these, on the grounds given in Appendix C of [the page on the graded tower](../short-proofs/graded-tower-seal.md). Only witness indistinguishability is shown to carry over to the seal, which proves real Keccak-f calls and so refuses a wallet proof simulated by programming them.

The prover is not part of the circuit files, and the facts that we state about it are hypotheses of the theorems below.

### The oracle proof

We cut what the verifier sees into parts, and find for each part some masks that move it freely without moving the earlier ones. Lemmas 1 and 2 of the page on hiding, whose method we follow, make this precise.

- *Sweep.* Let the masks be uniform in a finite abelian group. Suppose that each part, a function of the masks, has a subgroup of shifts that fix the earlier parts and move this one by an onto homomorphism. Then the parts are jointly uniform.
- *Traces.* A *strategy* is any function from the messages so far, and independent randomness, to the next challenge or a stop. A *trace* is the messages up to the end or the stop. Let two provers stop at the first prefix of challenges that fails a test, and let their messages have the same distribution after each passing prefix. Then their traces have the same distribution against every strategy.

For a row $h$, write $h[\iota]$ for $\tilde{h}$ at the place coordinates of the sample $`\zeta_{\iota}`$. Put $`\mathsf{R}_{\iota}=(f_{\rho}[\iota])_{\rho}`$, and let $`\zeta_{\iota}^{*}`$ be the sample's eighth coordinate. The value and the first seven slopes are linear forms in the vector $`(1+\zeta_{\iota}^{*})\mathsf{R}_{\iota}+\zeta_{\iota}^{*}\pi[\iota]`$, and the eighth slope is $\psi[\iota]+\pi[\iota]$. Here $`\psi=\sum\sigma_{\rho}f_{\rho}`$, with $`\sigma_{\rho}=\mathrm{eq}(y_1\ldots y_7,\rho)`$.

Apart from the $t$ columns of level 0, steps 8 and 9 depend only on $g$, $\alpha''$ and challenges. So we can be generous, and let *the verifier's view* hold the whole row $g$, every $`\mathsf{R}_{\iota}`$ and $\pi[\iota]$, those columns, and the words of $\Pi$ other than the slopes. Real traces are functions of this view.

A few challenges would disable a mask. If $y_8=0$, for example, then $g=\psi$, and $\pi$ hides nothing. So an attempt stops, before it sends the words at risk, unless these tests pass.

- **(H1)** Before each $a$: $\varpi\ne 0$. Before committing to $g$: $`y_8\notin\{0,1\}`$.
- **(H2)** Before the $\Xi_c$: the weights $\Omega(\rho,I)$ at the first 256 ring places span $F$ over $`\mathbb{F}_2`$. Before $e_0$: the pairs $`(\Omega(\rho,I),\alpha'(I)\sigma_{\rho})`$ there span $F^2$.
- **(H3)** Before $e_0$: the $`\sigma_{\rho}`$ span $F$ over $B$.
- **(H4)** Before the words of step 0 (with $t=0$), and again before the columns: every $`\zeta_{\iota}^{*}\ne 1`$, and rows $h$ over $B$ on the low places map onto $B^t\times F^{14}$, by their values at the opened points and the $h[\iota]$. Repeated points count once.

The tests read only challenges, since $\Omega=\mu'\Omega_1$ on the ring places.

We will see that only one word of the view, $e_2$, shows whether $W$ is a witness. So a prover with no witness can get by if it knows $y_8$ in advance, and corrects that word. For $`y^{\circ}\notin\{0,1\}`$, the *patched prover* $`\mathsf{P}^{*}(y^{\circ})`$ runs the protocol on any fixed $W$, and adds $(v+e_0+\langle\lambda,\pi\rangle)/(1+y^{\circ})$ to $e_2$.

**Theorem 5 (zero knowledge of the IOP).**

- (a) At challenges that pass the tests, and for every $W$, six parts of the view are jointly uniform: the 29 words $a$; the $\Xi_c$ with $e_0$; the padded words; $g$ at the pad places; the $`\mathsf{R}_{\iota}`$ with the opened symbols of $f$; and $g$ elsewhere.
- (b) The rest of the view is a function of these parts, the challenges and the list. It is the same function for every witness and for $`\mathsf{P}^{*}(y_8)`$.
- (c) Against every strategy, the traces of all witnesses have the same distribution. So do those of $`\mathsf{P}^{*}(y^{\circ})`$, if the strategy always either sets $`y_8\in\{y^{\circ},0,1\}`$ or brings a stop before it.
- (d) That distribution can be sampled from the list, in the order of sending. Draw uniform words up to $y_8$, then $g$ uniform subject to $`g[\iota]=v_{\iota}`$ and $\langle\alpha'',g\rangle=v$, and then uniform opened symbols of $f$, which with $g$ determine those of $\pi$.

*Proof.* (a) The weights depend only on the challenges, the list and earlier words $a$, and $\lambda$ only on the challenges. Folds keep places, so $\Omega$, $\alpha$ and $\alpha'$ vanish at the low and pad places. Hence $e_0$ and the true words of steps 2 to 7, the slopes and $e_2$ aside, depend only on $W$, the idle pads and the ring places. Now sweep the parts in order.

1. Each $a$ contains one mask, its idle pad, with the factor $y(E)\ne 0$.
2. By (H2), bit $c>0$ of the ring places can give $\Xi_c$ any value. Bit 0 can then give $(\Xi_0,e_0)$ any value, since $`\mathsf{e}_0=1`$.
3. Each padded word has its own pad.
4. A shift $\dot{f}$ at the pad places moves $g$ there by $`(1+y_8)\sum\sigma_{\rho}\dot{f}_{\rho}`$, which is onto by (H1) and (H3).
5. By (H4), shifts of $f$ at the low places move the $`\mathsf{R}_{\iota}`$ and the opened symbols freely, row by row.
6. Off the pad places, $\pi$ moves $g$ with the factor $y_8$.

(b) The identity $\pi=(g+(1+y_8)\psi)/y_8$ gives the $\pi[\iota]$ and the opened symbols of $\pi$. By Theorem 4, or by the patch, $(y_8+y_8^2)e_2=\langle\alpha'',g\rangle+e_0+y_8v$.

(c) By the lemma on traces, we need one distribution after each passing prefix. For $`\mathsf{P}^{*}(y^{\circ})`$, apply it with one more test, $y_8=y^{\circ}$, which against the strategies allowed fails only where (H1) does. If the prefix reaches the columns, (a) and (b) give it. If it reaches $e_0$ but not the columns, use them with $t=0$, supplying a passing $y_8$ where there is none yet. For a shorter prefix, sweep the words sent so far, and finish with the $`\mathsf{R}_{\iota}`$ and $\pi[\iota]$, using $f$ and $\pi$ at the low places. Any further stops belong to the strategy.

(d) The forms $h[\iota]$ are independent on the low places, where $\alpha''=0$, and $\alpha''\ne 0$ by (H2). So the $g[\iota]$ and $\langle\alpha'',g\rangle$ are independent, and by (b) the $\pi[\iota]$ and $e_2$ are uniform given all parts but $g$. The value and the first seven slopes are independent forms, as one sees by applying them to 1 and to the bits of $\rho$. Shifting $\pi[\iota]$ by $d$, and each entry of $`\mathsf{R}_{\iota}`$ by $`d\zeta_{\iota}^{*}/(1+\zeta_{\iota}^{*})`$, fixes them and moves the eighth slope by $`d/(1+\zeta_{\iota}^{*})`$. ∎

The real seal also hashes the columns that are never opened, and it adds no secret salt to them. Their digests are safe only if those columns stay hard to guess after everything else has been shown.

**Lemma 4 (unopened columns).** In any attempt against a strategy, including one of $`\mathsf{P}^{*}`$, condition on the challenges and the real messages, and on $g$ once $y_8$ has passed. Then the distribution of the 128 symbols of $f$ in an unopened column $x$ is invariant under a $B$-space of shifts of codimension at most 8. So any $d$ bits of these symbols take a given value with probability at most $2^{256-d}$.

*Proof.* The masks are uniform among those that give these messages at these challenges. Shift $f$ by $\dot{f}$ at the low places. If we condition on $g$, also shift $\pi$ by $(1+y_8)\dot{\psi}/y_8$, which keeps $g$ fixed. Then only values, slopes and columns can move. If no word has been sent, place 0 moves the column freely.

Otherwise (H4) holds for the points opened so far. If the value at $x$ is independent of the maps in (H4), the column is again free. If not, that value equals $`\sum_{\iota}\mathrm{Tr}_{F/B}(c_{\iota}h[\iota])`$ plus a combination of opened values, and by interpolation some $`c_{\iota}`$ is nonzero. Hold the opened symbols and the other samples fixed, and let $`\dot{\mathsf{R}}_{\iota}`$ range over the space $\mathcal{K}\subset F^{128}$ on which the value and the first seven slopes vanish. The updates of step 7 make the fold $\dot{\psi}[\iota]$ a combination of these eight forms. So it is 0, and no message moves. The column moves over $`\mathrm{Tr}(c_{\iota}\mathcal{K})=\mathrm{Tr}(\mathcal{K})`$, whose annihilator $\mathcal{K}^{\bot}\cap B^{128}$ has dimension at most 8. ∎

### The prover's randomness and its stops

For each attempt, the prover takes 56 random bytes $o$ from its system. It hedges them with a long-term secret and a digest of its inputs, and derives the masks by three layers of calls, with the tag written before the semicolon:

```math
\begin{aligned}\mathsf{k}_1&=G(\text{attempt number};\ o\,\Vert\,\text{secret}\,\Vert\,\text{digest of its code}),\\ \mathsf{k}_2&=G(\text{fixed tag};\ \text{56 bytes of }\mathsf{k}_1\,\Vert\,\mathrm{sid}\,\Vert\,\mathrm{dg}),\\ \text{masks}&=G(\text{class, index};\ \mathsf{k}_2\,\Vert\,\mathrm{sid}).\end{aligned}
```

Here $\mathrm{sid}$ is the session id, and $\mathrm{dg}$ hashes all hints and four Out lanes of each Keccak-f call, in all slots. A column of level 0 is hashed in six calls, on *pieces* of 88 bytes. Within an attempt, each tag of $`\mathsf{k}_1`$, $`\mathsf{k}_2`$, a mask or a piece is used on one input. Nonces are the least that pass.

From here on, $G$ is a uniform function, and an inverse call to its cipher counts as reading the same point (Lemma 2 of [the page on short towers](short-proof-tower.md)). There are $m$ attempts, each of fewer than $2^{30.5}$ calls. All parties together make $Q$ quantum queries and $c$ classical calls, and $Q_0$ counts both kinds up to the last attempt. Put

```math
\mathsf{p}=2^{-256},\qquad\mathsf{p}'=2^{-448},\qquad\varepsilon_h=9\sqrt{2mQ_0\mathsf{p}'}+2Q\sqrt{m\mathsf{p}'}+cm\mathsf{p}'.
```

Besides (H1) to (H4), the prover has three more reasons to stop. They depend only on the challenges and on values of $G$ at the transcript.

**Proposition 6 (stops).** With uniform and independent challenges, the draws for a basis among them, in every format, an attempt stops for each reason with probability below the following.

| Reason | Probability |
| --- | --- |
| one of (H1) to (H4) fails | $2^{-87.3}$ |
| a further test on the unopened columns fails (only Lean's `hideK` needs it) | $2^{-62.3}$ |
| a layer finds no basis of $F$ suited to fast arithmetic, in up to nine draws from $G$ | $2^{-67.3}$ |
| grinding reaches its cap, about three times an attempt's mean number of calls | $2^{-32.4}$ ($2^{-67}$ at 1,024 slots) |

The four bounds of a format add up to less than $2^{-32.4}$. The prover gives up after four attempts, which happens with probability below $2^{-129}$. With challenges from a random $G$, and $o$ uniform and fresh, add $\varepsilon_h+1340\sqrt{2mQ_0\mathsf{p}}$ once, for all attempts together.

The proof is in Section S6 of [the supplement](masked-wallet-aggregation-layouts.md), and [a script](../../code/recursion/masked-wallet-aggregation/hiding/stops.py) evaluates it in each format.

### Hiding with the hash

In the hiding game, the adversary submits a list, a salt and two witnesses, and waits while the prover runs on one of them. It may do so repeatedly, and one secret bit picks the witness every time. It sees the real traces of all attempts, even stopped ones, with their nonces and the last digest of every column. Its *advantage* is the difference between its probabilities of output 1 on the two sides. In the game of the prover against a simulator it submits one witness, and in part (c) below it may also submit lists that have none. Only part (d) needs the prover's long-term secret to stay hidden.

To simulate, we need to know $y_8$ in advance, and programming one answer of $G$ arranges that. The *line* of a draw is the answers of its calls over all nonces. In each attempt, the simulator draws an answer $\mathsf{a}$ uniformly among those whose grinding bits are zero, and reads a challenge $y^{\circ}$ from it. It runs $`\mathsf{P}^{*}(y^{\circ})`$, and writes $\mathsf{a}$ at the least passing nonce of the line for $y_8$. All parties then see $G$ with these writes. Section S6 of the supplement says what it does if $y^{\circ}$ is 0 or 1, or if the attempt stops first.

**Theorem 7 (hiding).** Let the prover be honest and free of faults, and let $o$ be uniform and fresh in each attempt.

- (a) The adversary distinguishes the two witnesses with advantage at most $2\varepsilon_h$.
- (b) It distinguishes the prover from the simulator with advantage at most $2\varepsilon_h+4\sqrt{2mQ_0\mathsf{p}}$.
- (c) Beside the simulator, extraction fails for a list never simulated with at most the probability in Theorem 3, where $c$ counts the simulator's calls too, plus that of a collision among the calls of the simulator and the verifier.
- (d) Suppose instead that the adversary chooses $o$, and names one of $u$ uniform 32-byte secrets that are used nowhere else. Call the list, salt and witness the *arguments*, and let the triples (secret, $o$, arguments) repeat in the same pattern on both sides. The simulator is told this pattern. It replays an attempt that repeats a triple and the attempt number, and draws a uniform $o$ of its own for any other. Then the bounds in (a) and (b) grow by $2(\varepsilon_h+2Q\sqrt{u\mathsf{p}}+cu\mathsf{p}+\mathsf{col})$. Here $\mathsf{col}$ bounds, for the honest prover on either witness, the probability that one pair (secret, $o$) meets two different arguments with the same $(\mathrm{sid},\mathrm{dg})$.

*Proof.* A random set of points has *mass* $\mathsf{m}$ if it holds each point with probability at most $\mathsf{m}$. We use two more lemmas of [the page on hiding](../zero-knowledge/masked-proof-hiding.md). By Lemma 12, if two runs differ only in their oracles, on sets of mass $\mathsf{m}$ given all that fixes the first run's state, then probabilities differ by at most $2Q\sqrt{\mathsf{m}}+c\mathsf{m}$. By Lemma 13, which the supplement's Lemma S3 extends to sets, redrawing $G$ on $m$ sets of mass $\mathsf{m}$ moves probabilities by at most $\sqrt{2mQ_0\mathsf{m}}$, if the classical history fixes the distributions of the sets.

(a) We make three hops.

1. Redraw nine sets of calls in turn, counting the earlier draws as part of the sample: $`\mathsf{k}_1`$, $`\mathsf{k}_2`$, the masks, and the first to sixth pieces. Each tag names one call. Its input holds 448 uniform bits for either key, 512 for a mask, and 704 for a piece, since place 0 makes each column uniform. This costs the first term of $\varepsilon_h$.
2. Drop the redrawn answers from the oracle, except those of opened columns, and take this as the first run of Lemma 12. In both runs the prover takes the redrawn answers from a list of its own. In the first, nothing else reads $o$, $`\mathsf{k}_1`$, $`\mathsf{k}_2`$ or the inner digests of unopened columns, so they stay uniform given the oracle and the traces. The input of $`\mathsf{k}_2`$ takes its mass from $`\mathsf{k}_1`$ alone. The masks are read only through the traces and $g$. By Lemma 4, first pieces have mass $2^{256-704}=\mathsf{p}'$. Later ones hold a digest and at least 576 bits of $f$, and have mass $2^{256-576}\mathsf{p}$. So Lemma 12 with $\mathsf{m}=m\mathsf{p}'$ gives the other two terms.
3. The digests are now drawn independently of the masks. Given them and $G$, the challenges, nonces and stops form a strategy. The answers that we kept, and the prover's final check of its own proof, depend only on the trace. So by Theorem 5(c) we may swap the witnesses, and then undo the first two hops.

(b) After the same hops, we make the line of $y_8$ fresh. The last four slopes fill one call, and the draw of $y_8$ absorbs no word. Redraw that call, which has mass $\mathsf{p}^2$ by Theorem 5(d), and then the line, which has mass $\mathsf{p}$. A fresh line stays uniform if its first passing answer is replaced by $\mathsf{a}$. Swap the provers by Theorem 5(c), and undo every hop.

(c) This is Theorem 15 of the page on hiding, since the simulator writes only on draws, which have tags of their own kind and lie on the chain from $\mathrm{sid}$, and each format writes at one step of the transcript. The collision that its proof finds is between two steps of one number, two session ids, two circuit digests or two nodes of a tree. So a class of the layout repeats a digest, which classically has probability at most $`c^2\,2^{-257}`$. With quantum queries it has probability at most $\delta_1^2$, for the distance $\delta_1$ in Lemma 3(a) of [the page on short towers](short-proof-tower.md), since the pinched run there repeats no digest (proof of its Lemma 4(b)).

(d) The simulator's new attempts have a uniform and fresh $o$, as in (b). Let the honest provers read $`\mathsf{k}_1`$, and then $`\mathsf{k}_2`$, from tables of their own. Lemma 12 applies with $\mathsf{m}=u\mathsf{p}$, and then with $m\mathsf{p}'$. Outside the event of $\mathsf{col}$, an attempt that shares its triple and its number with an earlier one repeats that one's trace. Any other gets a fresh $`\mathsf{k}_2`$, unless two secrets or the used bytes of two $`\mathsf{k}_1`$ agree. These events have probability at most $u^2\mathsf{p}$ and $m^2\mathsf{p}'$, which the provers' own calls leave room for in the terms in $c$. ∎

**On true randomness,** take $m=2^{31}$ and $Q=c=2^{128}$. [We compute](../../code/recursion/masked-wallet-aggregation/hiding/bounds.py) that the bound in (a) is below $2^{-78}$, and reaches 1 only at $Q=2^{206}$. The bound in (b) is below $2^{-77}$ if $Q_0=2^{64}$, and below $2^{-45.9}$ if $Q_0=2^{128}$. Part (a) says nothing about a group with only one witness, so such a group relies on (b).

**Beside the simulator,** the bound in (c) [reaches 1](../../code/recursion/masked-wallet-aggregation/hiding/bounds.py) at $2^{127.9}$ classical calls. Its collision term is below $2^{-27}$ at $2^{64}$ queries beside $2^{80}$ calls. With $2^{40}$ lists, the quantum bound still reaches 1 at $2^{64.9}$ queries beside $2^{80}$ calls, but at $2^{50.7}$ beside $2^{100}$.

**On seeded randomness,** which is what a system's generator really provides, we either add twice the advantage against the generator or use (d). Take $u=2^{10}$ secrets, and $2^{64}$ queries and calls in all. If no pair (secret, $o$) repeats, the bound is below $2^{-56.9}$, and reaches 1 at about $2^{121}$.

A cloned prover or a stuck generator does repeat pairs. While its secret stays hidden, it shows only which inputs repeat, but we must pay $\mathsf{col}$, which has two sources. One is a collision of $G$. With the quantum collision bound of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305), the bound with this source alone is below $2^{-54}$, and reaches 1 at $2^{82}$. The other is two Keccak-f calls that share their four Out lanes. The constraints make each call one block of SHAKE128, so here we must also assume that SHAKE128 with 256 bits of output resists collisions. Hashing all lanes into $\mathrm{dg}$ would remove that assumption.

When $o$ repeats, our prover is also open to a differential fault attack, like that of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic signatures. Suppose that a fault makes one of two identical runs take a different passing nonce. The challenges then differ, so the same pads cover different words, and cancel in their sum. Leaks through memory, or through timing other than stops, are also outside the theorem.

The theorem assumes an ideal $G$, and that assumption must still hold against those who read the chain much later. Hiding under an arbitrary hash, as in Theorem 10 of the page on hiding, would take salted columns.

*Another simulator (sketch).* Theorem 2 of [the page on short towers](short-proof-tower.md) programs the opened pieces (its *blocks*) and leaves the challenges alone. It has three conditions. Condition (Z2), that stops are public and messages can be sampled in order, is Theorem 5(d), with the draws of a basis counted as challenges. Condition (Z3), that first pieces have mass $\mathsf{p}$ even in unopened columns, follows from place 0 and Lemma 4. Condition (Z1) asks for one call between a fresh seed and the calls for masks, where we have two, and our calls for $\mathrm{dg}$ hold children. So its proof must redraw one more set and drop the unread calls. If the salt is independent of the prover, the children and the masks, its bound should then stand: below $2^{-46}$ at $2^{64}$ queries, plus the probability of giving up.

## 7. Costs, real hashes, Lean and related work

### Costs

The table sets the seal beside [the graded tower](../short-proofs/graded-tower-seal.md). The seal is both smaller and faster at 16 groups, and the tower at 910 and 4,096. At 64 and 128, the tower is smaller and the seal proves faster, although at 128 it loses that lead once we count the check of the wallet proofs as they arrive.

| Groups | 16 | 64 | 128 | 910 | 4,096 |
| --- | --- | --- | --- | --- | --- |
| Seal, kB | 85 | 103 | 114 | 152 | 171 |
| Graded tower, kB | 95–96 | 95–96 | 95–96 | 101 | 128 |
| Seal, core-seconds | 1.1 | 1.5 | 2.3 | 14 | 57 |
| Graded tower, core-seconds | 2.2 | 2.4 | 2.6 | 6.7 | 24 |

The seal's sizes are [mean lengths](../../code/recursion/masked-wallet-aggregation/sizes.py) over the challenges, and the largest format, for 8,192 groups, takes 188 kB. At 910 groups, the opened columns and their Merkle paths make up three quarters of the bytes. Any change to the list needs a new seal.

The times are medians on one core of a Xeon 8488C, [for the seal](../../code/recursion/masked-wallet-aggregation/prototype/summary.out) and [for the tower](../../code/short-proofs/graded-tower-seal/proofs/costs1.out), and leave out the check of arriving wallet proofs. The seal's include computing the witness, grinding and the prover's check of its own seal. They leave out a first run, which pays for fresh memory and is up to a fifth slower. On eight cores, a seal takes 0.23 s at 16 groups and 2.1 s at 910. The prover needs 0.4 GB of memory at 16 groups, 5 GB at 910 and 35 GB at 8,192. With a table of 7,584 anchors, verifying takes 3.9 to 4.3 ms up to 910 groups and 6.6 ms at 8,192, after loading 49 MB of circuit files in 0.2 s.

The seal's prototype checks arriving wallet proofs one group at a time, at [4.9 to 6.4 core-ms each](../../code/recursion/masked-wallet-aggregation/prototype/admission.out) in single runs on eight cores. That adds 4.5 core-seconds at 910 groups and 20 at 4,096. The tower's prover checks eight groups at a time, which adds 0.7 and 3.0. With the check, the seal still leads at 16 and 64 groups, but at 128 it takes 3.0 core-seconds against the tower's 2.7.

That the prototype runs the protocol written here is tested, and not proved. [A program](../../code/recursion/masked-wallet-aggregation/circuit/section2.py) compares Section 2 with the circuit files. [A second verifier](../../code/recursion/masked-wallet-aggregation/second-verifier/), in Python, follows these two pages and shares no code with the first. In [each of the 19 formats](../../code/recursion/masked-wallet-aggregation/prototype/formats.out), both accept an honest seal and refuse a copy with one bit changed. The first also refuses all of [1,200 seals with a flipped bit](../../code/recursion/masked-wallet-aggregation/prototype/tests.out), and altered lists, witnesses and circuit files. The prover derives its masks and stops as in Section 6, with the search for a basis that Proposition 6 bounds, and runs the verifier on each seal before releasing it. [Small models](../../code/recursion/masked-wallet-aggregation/README.md) exercise the lemmas, and steps 0 to 7.

### Real hashes

Knowledge soundness is proved only with an ideal hash. Passing to real BLAKE2b, and on to a model in which the wallet proofs' hash is ideal, takes the random-oracle heuristic. Section 5 of [the page on short towers](short-proof-tower.md) states it for the tower's circuit files. It can be granted only case by case, so here we assume it anew for ours. It carries over a bound on a public event, such as the creation of value, but supplies no extractor.

This step deserves attention for GKR. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show how to prove false statements in GKR under Fiat–Shamir, for any real hash. Their main attack uses a circuit that computes that hash on uncommitted wires. [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to instances generated by a program. The seal leaves its wires uncommitted too. Theorem 3 excludes the attack only through condition (iii), in the ideal model.

So the heuristic rests on two properties: that the circuits interpret no code supplied by the prover, and that neither they nor the interactive verifier evaluate the proof's own hash on its tagged inputs. By inspection, our fixed programs do not compute BLAKE2b at all, and the interactive verifier only tests equations in $F$, but we have no proof of that, or that the two properties suffice. One level down, the wallet proofs draw their challenges from SHAKE128, while their circuits compute BLAKE3 (Section 6 of [their page](../short-proofs/recursive-inner-proofs.md)).

### Lean

The [Lean development](../../lean/shared/recursive-ledger) has its own verifier, which reads the same bytes. Its theorems hold for any circuit files that pass a mechanical check, `Im.okX`, which is part of the ledger's check `Cfg.relY`. No theorem says that a given file passes. Ours pass in [a compiled run](../../code/recursion/masked-wallet-aggregation/circuit/release.out), so for our files the results below are proved, trusting compiled code. In [a second folder](../../lean/recursion/masked-wallet-aggregation/), the kernel runs the check's form of the parameter test on all 70 levels of a table (`levels_pass`), which [another compiled run](../../lean/recursion/masked-wallet-aggregation/FileChecks.out) matches to our files. A small slot program placed in each of the 19 formats has a full-size interactive form that is sound (`MaskedSeal.sound`) and zero-knowledge in the sense of `hideZ` below (`MaskedSeal.hides`).

*Soundness.* Every round of the whole interactive verifier errs with probability at most $2^{-132}$, with erased columns as in Theorem 2 (`Vs.safeX`, at the margin of 4 bits that the check demands). Let $G$ be a random function, and call a record of calls *bad* if it supports an accepted seal but does not decode to passing children. Then $c$ classical calls leave a bad record with probability at most $`c\,2^{-132}+c^2\,2^{-257}`$ (`FTwoLanes.FinSeal`). After $Q$ quantum queries, with no inverse calls, the bad records of the compressed oracle have weight at most $`4Q^2(2^{-132}+Q\,2^{-255})`$ (`FinQRandom`). The comparison with an ideal functionality in Theorem 3 is argued on paper. The extractors take the path of Theorem 2, but each unique decoding is a choice of the codeword that fits, so they have no running time. The model of the hash layout reads only those fields of a tag that the proof needs.

*Completeness.* The check `okX` does not ensure that honest wallet proofs or seals pass. Lean has part of Theorem 4, for files that pass `Cfg.relY` and two further tests, `Im.plcB` and `Im.form`, [as ours do](../../lean/recursion/masked-wallet-aggregation/FileChecks.out). Wallet proofs whose bytes pass give a witness for their list, if each group's anchor is in the table within its bound, and the bound is below the largest size of a table, $2^{13}$ in our files (`Im.madeL`), and the pads suffice (`Im.guard`). On a witness, in an attempt that does not stop, the claim, the last values and the opened columns of level 0 agree with the row $g$ (`MaskedSeal.complete`). That Lean's verifier accepts whole seals, and agrees with the prototype's, is [tested](../../code/recursion/masked-wallet-aggregation/prototype/formats.out) on two seals in each format.

*Hiding.* `hideZ` proves that the IOP is perfectly zero-knowledge against every strategy, if an attempt that stops shows nothing. The view holds the messages up to the eighth fold, the whole row $g$ and the opened columns of level 0. The simulator works in the order of sending, but differs from that of Theorem 5(d). It runs the prover on any table of bits, and after $y_8$ shifts $\pi$ by a multiple of a solution of 15 public linear equations. The prover's tests there follow from (H1) to (H4). Lean shows that some challenges pass them (`released`), and leaves the probability to Proposition 6.

`hideK` is a classical form of Theorem 7(b), for the simulator of the sketch in Section 6, which programs the opened pieces. The challenges are any function of the statement, the columns' digests and the transcript that does not read the programmed oracle. Each attempt has fresh randomness, so part (d) is not covered. For $m$ attempts of $n'$ calls for keys, masks and pieces, beside $c$ calls of the adversary, the advantage is at most $m(2c+mn')2^{-256}$, for chaining values of 256 bits and pieces that each determine eight symbols of their column, as ours do (`hideK_256`). With $n'\le 2^{31}$, as in all 19 formats (`MaskedSeal.masks`), this is below $2^{-95}$ at $m=2^{31}$ and $c=2^{128}$. The proof uses the further test on unopened columns in place of Lemma 4, and a stopped attempt shows only the digests of its columns.

The rest of Theorems 4 and 5, including the patched prover and stopped traces, is argued on paper. So are Lemmas 3, 4 and S1 to S3, Theorem 2 with its efficient extractor, Proposition 6 and Theorem 7. [The Lean index](../../lean-index.md) says how much of the two quoted coding results is proved.

### Related work

The closest works, both met in Section 1, hide a sumcheck or an inner product. Frigo and shelat track pads linearly, on the pattern of Hyrax, by [Wahby, Tzialla, shelat, Thaler and Walfish](https://eprint.iacr.org/2017/1132), where the prover sends commitments in place of its messages. Baum, Malozemoff, Rosen and Scholl (Figure 4), following [Boneh et al.](https://eprint.iacr.org/2019/188), halve an inner product of hidden values down to one masked factor and one product.

By another route, [Chiesa, Forbes and Spooner](https://eprint.iacr.org/2017/305) give zero-knowledge forms of sumcheck and GKR, and [Xie et al.](https://eprint.iacr.org/2019/317) hide GKR with small masking polynomials in Libra. [Diamond](https://eprint.iacr.org/2025/1015) gives a zero-knowledge form of [Diamond and Posen](https://eprint.iacr.org/2024/504)'s commitment over large binary fields. Masks for hash-based proofs appear in Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), and more recently in the work of [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) and of [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391).

[Wahby et al.](https://eprint.iacr.org/2017/242) tune GKR for many copies of one circuit, and [Canetti et al.](https://eprint.iacr.org/2018/1004) introduce its round-by-round analysis. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) use it to verify hashes, and [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) check uncommitted Keccak rounds by sumcheck. Eq rounds appear in the work of [Gruen](https://eprint.iacr.org/2024/108), and cross rounds in that of [Bootle, Chiesa and Sotiraki](https://eprint.iacr.org/2021/333). [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105) read tables by one-hot vectors, as we read anchors. The commitment packs bits as [Diamond and Posen](https://eprint.iacr.org/2023/1784) do, and its levels resemble WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), as well as Ligerito. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) put many verifiers of hash-based signatures into one STARK.

The techniques of Theorem 7 also have precedents. [Ganesh et al.](https://eprint.iacr.org/2021/511) simulate by programming one challenge, and [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998) study redrawing an oracle under quantum queries. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) show what resetting a prover reveals, and defend against it by deriving the randomness from the statement and witness.
