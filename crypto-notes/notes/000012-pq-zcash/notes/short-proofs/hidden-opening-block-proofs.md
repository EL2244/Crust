# A shorter block proof with hidden openings

In [the flat design](../systems/flat-design.md), which has no recursion, validators derive a *record* for each payment from its bytes on chain. A block proof then shows that every record has a valid wallet proof behind it. [Our block proof R](flat-block-proof.md) takes 108 kB for 910 payments, and 92 kB of that opens a polynomial commitment. The usual remedy is to verify the proof inside a smaller one. But a circuit that computes its own challenge hash [leaves the random-oracle model](../../07-recursion.md), which is what the flat design sets out to avoid.

We hide the openings inside further proofs, without bringing the oracle into any circuit. The resulting protocol, K, is computed to be 36 kB. Theorem K caps the probability that a classical attacker has a block proof accepted although the wallet proofs cannot be extracted from it. It models one hash as a random oracle and assumes that a second is collision resistant for up to approximately $2^{252}$ work. With this, the flat ledger's classical safety theorem stays intact at 120 bits on its parameter set W (defined in Section S13 of [a supplement](../quantum-proofs/quantum-ledger-reductions-set.md)) with ideal oracles. This holds provided that every list of payments a block can contain has parameters as strong as ours, and that the cap on a block's size in bytes admits the longest proof. The parameters that we give cover one type of payment.

Sections 4 and 5 chain such proofs so that a block keeps about 15 kB, and the extraction bound does not change. Both the chain's consensus rule and its privacy are unresolved. The proofs here are all on paper, and programs check the conditions on sizes and layout that the parameters must satisfy. That a payment's constraints express the ledger's tests of its wallet proof exactly is a hypothesis, and an implementation must have exactly the equations that we describe.

## The idea

The prover commits with $h$, a Keccak sponge that circuits may compute. The verifier derives every challenge itself, by applying a random oracle $G'$ to what the prover sends. Once the challenges are known, what remains of verification is a claim with no oracle in it: *there are openings that hash to these digests under $h$ and satisfy these equations*. A second layer proves that claim, and hides its own openings in the same way. Only the last layer sends any. These are [hidden layers](../zero-knowledge/hidden-proof-layers.md), adapted to the flat design.

The claims shrink quickly. Layer 0 checks 910 wallet proofs, in about 2.9 million hash calls. Checking its openings takes about 20,000, those of layer 1 about 1,900, and those of layer 2 under 1,000.

What we lose is the extractor. R's extractor, the *reader*, finds the committed table in the log of the prover's queries to $G'$, and calls to $h$ leave no log. So we force the prover to pass the wallet proofs through $G'$. It encodes them with a Reed–Solomon code, and commits to a short *tag*, a few bytes from $G'$, for each symbol. It then shows a few symbols, at random points, and the verifier computes their tags itself, outside any circuit. Layer 0 checks these against the committed tags. Each symbol is linear in the committed table, so layer 0 also proves that the symbols shown are the true ones. A prover who has not queried a symbol can only guess its tag, so it is unlikely to pass unless the log holds enough true symbols to decode.

The log may also hold a vast number of false symbols. To sort them out, split the data into two polynomials, so that the symbol at a point $y$ is the pair $(P_0(y),P_1(y))$. After the tags are fixed, the verifier draws a polynomial $u$ of low degree, and the prover continues with $P_0+uP_1$, which is about half as long as the data. A reader who knows this shorter polynomial keeps only the logged pairs that combine to its value at $y$. The false pairs were logged before $u$ was drawn, so few survive, and decoding corrects those.

The shorter polynomial is tagged in turn, and so on, until one is short enough for the last layer to hold whole. The reader starts there and works back. This sequence of levels, the *keel*, adapts the hidden layers' matched tags. The reader never rewinds the prover. Only the analysis does, to turn a failure of the reader into an unlucky oracle answer or a collision of $h$.

[We compute](../../code/short-proofs/hidden-opening-block-proofs/shape_bits.py) these sizes, in kB, for wallet proofs on the flat design's parameter set W (Section S13 of [the supplement that defines it](../quantum-proofs/quantum-ledger-reductions-set.md)).

| Part | R, 910 payments | K, 910 payments | R, 75 payments | K, 75 payments |
|-|-|-|-|-|
| Sumchecks on the table | 15.9 | 5.8 | 14.5 | 5.3 |
| Opening of the table | 92.0 | 0.5 | 57.6 | 0.3 |
| Keel | | 7.6 | | 4.6 |
| Layers 1 and 2 | | 0.9 | | 0.9 |
| Last layer | | 21.4 | | 20.9 |
| Total | 107.9 | 36.1 | 72.1 | 32.0 |

The two protocols are given equal *coding time*, 11 s for 910 payments and 3.8 s for 75, in the model of Section 4 of R's page, whose unit costs are assumed. For K this time also covers the keel, the further layers and the extra work of the grids of Section 1. It leaves out the verifier and the sumchecks that both protocols run. With those sumchecks, R's prototype proves in 34 and 6.7 s, and K has no prototype. R is parameterized for a per-round error of $2^{-134}$ and K for $2^{-132}$, and this difference explains 1.4 kB of the gap at 910 payments.

K's size is nearly independent of the load, ranging from 32 to 37 kB across 16 to 1,024 payments, at coding times from 0.8 to 11 s. All these sizes are means for an honest prover. As in R, a prover that chooses late grinding nonces can spend 64 bytes on each round. K has 364 rounds for 910 payments and 350 for 75, so we estimate its longest proofs at 60 and 55 kB.

## 1. Protocol K

Let $F=\mathrm{GF}(2^{128})$, $q=|F|$ and $B=\mathrm{GF}(2^{32})\subset F\subset K=\mathrm{GF}(2^{256})$. As in R, put $s_0=X$, $`s_{b+1}=s_b^2+s_b`$ and $X_I=\prod_b s_b^{I_b}$, where $I_b$ are the bits of $I$. Then $X_I$ has degree $I$, so these polynomials form a basis. Other letters are local to their subsection and to the lemmas about it.

R refines a simpler block proof, which we call S2 after its section in [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md). The table of S2 holds the inputs In of all the Keccak calls that check the wallet proofs, in 64-bit lanes. By Lemma S2.1, a table that meets all constraints gives wallet proofs that pass the ledger's tests, Check and Tie. Steps 1 to 7 reduce the constraints to one linear claim $v$ on the table, and step 8 proves that claim by folding Reed–Solomon codewords. We reuse two parts of its soundness proof. *Steps* follows the *defect* of each claim, the difference between its claimed and true values, and *Log* bounds clashes among the answers of $G'$. A round of *degree* $d$ errs with probability at most $d/q$.

### Layers

Layers $0,\ldots,L$ and the last layer share one transcript under $G'$, compiled as in S2 with R's nonces for *grinding*, a proof of work before each challenge. The specification is hashed in, with all its parameters, layouts, domains and field maps. (A *field map* is a fixed isomorphism between two representations of $F$, which the verifier V applies to claims and weights.) Each challenge follows all the bits sent before it, each try of a nonce counts as a query, and no hash is keyed. No constraint computes $G'$.

The hash $h$ is a sponge with 512 bits of capacity and of output, in the format of Section 4 of [the page on merging proofs](../recursion/merging-cutting-proofs.md). Its permutation $\mathsf{p}$ is that of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)): twelve Keccak rounds $`\mathbf{a}_{i+1}=\chi(\mathsf{L}\mathbf{a}_i)+RC_i`$, with $\mathsf{L}$ linear.

A message is either *clear* or *long*, and a long message is sent as its 64-byte digest under $h$. Below the last layer, Merkle trees are binary, use $h$, and stop at a list of subroots. That list, the *cap*, is a long message or part of one. A *cell* is a long message or a leaf under a cap, and an opening of a cell is *valid* if it hashes to the digest sent. All lengths are fixed, so two valid openings with different values at one cell give a collision of $h$.

Let $V_d$ be the verifier of layer $d$. Its *body* is the set of openings that it reads. Its *record* is everything else that it reads, which V computes from the transcript: the type of the proof, digests, clear messages and challenges. The record of layer 0 also holds the tags that V computes, and the payments' records with the data that they name. Layer $d+1$, or the last layer if $d=L$, proves that some valid body passes $V_d$ on this record.

Paths share no nodes and a repeated point is opened twice, so a body has a fixed list of hash calls. Inside it, an element of $F$ is written as eight 16-bit symbols on the basis $\beta$ of the merging page, an element of $K$ as two elements of $F$, and an element of the field $K'$ below on a fixed basis over $\mathrm{GF}(2^{16})$.

### Layer 0

Layer 0 is S2 with three features of R. The table $\varphi$ consists of 128-bit words. Step 7 is R's *switch* from a claim on bits to a claim on words. Each inner-product argument, or *closing*, ends in a *tail* that sends a few values $\alpha_i$ and draws $\gamma_i$. The switch and the tails are clear.

Step 8 is that of Section S16 in [the supplement on set W](../quantum-proofs/quantum-ledger-reductions-set.md), with $F'=K$, no value round, and case (u) of Lemma S16.1. So its challenges lie in $K$, and a level of dimension $k$ and length $\ell$ is tested within the unique-decoding radius, for agreement on $A$ columns with $2A\ge\ell+k$. This takes hundreds of columns, but none is sent. The rows of a level are indexed by the low bits of a word's index, and there are $\rho$ folds in all. Columns are leaves, and the last polynomial $g$ is a long message.

The table starts with the *image*, the words $\varphi_J$ with $`J<K_1`$, where $2^{\rho}$ divides $K_1$. These are the words that the reader must find. They hold the lanes of In in which a bit of a wallet proof may first appear, except that a Merkle node with children $J_0,J_1$ contributes only $J_0+J_1$. That suffices, because one child is the output of an earlier call. In is a lane-wise affine function of the table. The first of our four hypotheses says that the image is enough.

**(G)** From records that V accepts and the image of any table that meets all constraints, a fixed program Reb rebuilds the wallet proofs by repeating their hash calls.

A long message costs 64 bytes whatever its length, so we also trade rounds for length. A *grid* replaces $j$ consecutive quadratic sumcheck rounds by one long message, after which all $j$ challenges are drawn. It gives each round's two coefficients as polynomials of degree 2 in each earlier challenge of the grid. Two rounds take $2+6$ elements, and $j$ rounds take $3^j-1$. Likewise a closing of $v=\langle\mathsf{a},\mathsf{b}\rangle+\Lambda$ may cut its vectors into $b$ parts at once. Then $v$ is the middle coefficient of $`\langle\sum_uZ^u\mathsf{a}_u,\sum_uZ^{b-1-u}\mathsf{b}_u\rangle+Z^{b-1}\Lambda`$, and a long message holds the other coefficients.

### The keel

Start with $`f_1=\sum_{J<K_1}\varphi_JX_J`$. Each level $i=1,\ldots,l$ has its own parameters: an arity $A=2^c\le 8$, numbers $k,N,e$ and $j\le e+1$, and a tag length $\tau$ that is a multiple of 16 and divides 1,024. The values of $c$ sum to at most $\rho$.

1. The prover splits $`f_i=\sum_{a<A}X_a\cdot P_a(s_c)`$, with $`\deg P_a<k`$. The *symbol* at $y$ is $`(P_a(y))_a`$. The domain is the first $N$ points of $B$ in the order of a Cantor basis, in which $s_1$ maps points $2n$ and $2n+1$ to point $n$.
2. The tag of a symbol is $\tau$ bits of $G'(\mathrm{sid},i,y,\text{symbol})$, where sid is the transcript's state after the payments' records. The prover commits to all $N$ tags in a tree, 128 bytes to a leaf. It sends the cap no earlier than its commitment to $\varphi$.
3. The challenge is $`u_1,\ldots,u_{A-1}`$, uniform in $`F[X]_{<j}`$, and $`f_{i+1}=P_0+\sum u_aP_a`$.

A challenge of the keel may share a round with one of steps 1 to 6, and their errors then add. If that round has a long message, the level's cap joins it under one digest, and so costs no bytes. Our sizes assume that every level shares the round of a grid in this way.

The final polynomial $`f=f_{l+1}`$, of $K_e$ terms, is a long message that the last layer opens. After $f$ come the points to be checked.

A level is *fresh* or *linked*. A fresh level gets $t$ points, drawn as in S2 as 64-bit numbers modulo $N$. A linked level takes the domain and points of the level before, mapped by its own $s_c$. This saves bytes: if level $i+1$ is linked, its symbol at $s_c(y)$ determines $`f_{i+1}(y)`$, so V can compute level $i$'s $P_0(y)$ instead of receiving it. The arities of the levels linked in a row to a fresh one must have a product that divides its $N$ and is at most $2^{16}$.

The prover sends the remaining elements $z_m$ of the checked symbols in the clear. V computes the symbols' tags and adds them to the transcript, and $V_0$ checks them against the trees. It remains to tie the symbols to the table. After step 7, a *merge round* draws $\nu$, $\xi$ and one $\zeta_m$ for each element. The prover sends $f(\xi)$, which the last layer tests, and V adds $\sum\zeta_mz_m+\nu f(\xi)$ to the claim. The true value of this sum is linear in $\varphi$, so step 8 proves it with the rest.

### Layers 1 to L

Each of these layers is the *node* $\mathsf{N}$, the six-round protocol of Section 4 of [the merging page](../recursion/merging-cutting-proofs.md), with the gates $S$ of Part 1 of [its instance](../recursion/merging-cutting-proofs-instance.md). Here it has one *slot*, so it verifies one proof, and it shares no off-chain values (ports) with the layer above. Its statement, or *content*, is the record of the layer below.

The node proves equations on bit rows of length $k=1{,}621$, each large enough for a Keccak state, and indexed by two axes $\Pi_1\times\Pi_2$. The prover packs the rows into polynomials $f_i$ over $\mathrm{GF}(2^{16})$ and commits to $\ell$ columns of their values. The first challenge gives multipliers $\psi_i$ of degree $\bar{r}$ over a field $K'$. Unless that challenge is bad, an answer $\mathsf{g}=\sum\psi_if_i$ that fits $`n^*=\Theta+1`$ columns singles out one table. Sumcheck messages $(P_1,P')$ and $P_2$ reduce the equations to one folded row $\mathbf{v}$, sent with a polynomial $J$ that accounts for its gates. A last message $\mathsf{g}'$ ties $\mathbf{v}$ to the table, and $t$ columns test $\mathsf{g}$ and $\mathsf{g}'$. All these messages are long.

We keep that page's letters, but its $K$ is our $F$. Our $K'$ is $\mathrm{GF}(2^{64})$ or $\mathrm{GF}(2^{32})$, and the challenge $\theta$ lies outside $\mathrm{GF}(2^{64})$. V computes the scalar $a=\hat{\Gamma}(\xi_4)$ outside the circuit, and puts it in the node's record. The $t$ points come one from each of $t$ disjoint sets, as there, or are independent, with each value of probability at most $1/\ell+\mu_0$ for a fixed $\mu_0\ge 0$.

The first row of each hash call determines its input, and these rows are packed into a matrix $\Omega$. The matrix is a *witness* if it comes from bit rows that meet all equations. The node's second challenge $c_2$ includes uniform vectors $a_1,a_2$, and the prover sends $y=a_1\Omega a_2$ in the clear. (These are $a,a'$ and $\omega$ there.) By rewinding to see many values of $y$, the analysis will recover parts of $\Omega$. It needs two hypotheses for each $d\ge 1$.

**(H)** The transcript before $c_2$ fixes a matrix $`\Omega^*`$, or none. If no challenge is bad and $V_d$ accepts, then $`\Omega^*`$ is a witness and $`y=a_1\Omega^*a_2`$.

**(C)** A witness decodes to a valid body that passes $`V_{d-1}`$, and each opening of that body is decoded from a set of rows of $\Omega$ that the type of the proof fixes.

Two options shorten the body of a large node. The first is a *third axis* $\Pi_3$, over which $P_1,P',P_2$ also sum. One more long message $P_3$, of degree at most $5(|\Pi_3|-1)$, must satisfy $`\sum_{\Pi_3}P_3=P_2(\xi_2)`$. An honest prover sends $(\Phi+\xi_3\Phi')(\xi_1,\xi_2,Z)$. A challenge $\xi'$ follows, the evaluation point becomes $(\xi_1,\xi_2,\xi')$, and $P_3(\xi')$ replaces $P_2(\xi_2)$ in check (3). In layouts, the pair $(\pi_2,\pi_3)$ replaces $\pi_2$.

The second option *packs* $\mu$ times as many rows into each polynomial, which shortens the columns. Fix a monic $`\sigma\in\mathbb{F}_2[X]`$ of degree $\mu$, and read the rows $\phi$ as polynomials in $T=\sigma(X)$. The unpacked node has $\mu=1$ and $\sigma=X$. The $\beta_jX^p$ with $`j<16`$ and $`p<\mu`$ are a basis of $\mathrm{GF}(2^{16})(X)$ over $`\mathbb{F}_2(T)`$. The committed polynomials, and the multipliers in $`\mathsf{g}'=\sum\hat{\psi}_if_i`$, become

```math
f_i=\sum_{j,p}\beta_jX^p\phi_{i,j,p}(T),\qquad\hat{\psi}_i=\sum_{j,p}\beta_j^*\upsilon_p\,\mathrm{bin}(\gamma_{i,j,p})(T),\qquad\text{where}\quad\frac{\sigma(Y)-\sigma(X)}{Y-X}=\sum_p\upsilon_p(X)Y^p.
```

Here $`\gamma_{i,j,p}`$ is the coefficient of $`\phi_{i,j,p}`$ in the folded row, $`\beta^*`$ is the dual basis, and $\mathrm{bin}(\gamma)$ is the binary polynomial of degree below 128 with value $\gamma$ at $\theta$. The degrees of $f_i$, $\mathsf{g}$ and $\mathsf{g}'$ are below $\mu k$, $\mu k+\bar{r}$ and $\mu k+128\mu-1$. Let rd take the coefficient of $X^{\mu-1}$ over $\mathrm{GF}(2^{16})(T)$, and then the trace of each of its coefficients. Check (5) becomes $\mathrm{rd}(\mathsf{g}')(\theta)=\mathbf{v}(\theta)$, evaluated at $T=\theta$.

### The last layer

The last layer's record is that of layer $L$, with $\xi$, $f(\xi)$ and the digest of $f$.

**(EQ)** This record fixes a list of equations on $J\le 2^{\iota}$ hash calls $`(\mathrm{In}_c,\mathrm{Out}_c=\mathsf{p}(\mathrm{In}_c))`$, where 16 divides $J$. Each is $F$-affine in the bits of the calls, except that one also has a term $\langle\alpha,S(\mathbf{v})\rangle$, in which the entries of $\mathbf{v}$ are fixed $F$-linear forms in those bits. From every solution, a fixed program reads a valid body that passes $V_L$ and a valid $f$ with the value $f(\xi)$. Every such pair extends to a solution.

This layer hashes its tree with $G'$ and sends everything in the clear, so its rounds are expensive. For each call it commits only to the state after four rounds. From there, sumchecks run eight rounds forward and four backward, side by side. An inverse round is cubic and takes two quadratic stages, so the whole permutation takes eight stages instead of twelve.

*The table.* Put $`w_c=\chi(\mathsf{L}\mathbf{a}_3)`$ for $`\mathbf{a}_0=\mathrm{In}_c`$ and $`c<J`$. For $`J\le c<2^{\iota}`$, $w_c$ is 0 and is not committed. A 128-bit word holds one byte from each of 16 calls. The words lie injectively among the coefficients of a table $\varphi$ over $F$, whose other coefficients are *spare*. Define

```math
\mathrm{Fw}(x;\varkappa_0,\varkappa_1)=\chi\mathsf{L}(\chi\mathsf{L}(x+\varkappa_0)+\varkappa_1),\qquad\mathrm{Bk}=\mathsf{L}^{-1}\chi^{-1},
```

where $`\chi(y)_i=y_i+(y_{i+1}+1)y_{i+2}`$ and $`\chi^{-1}(y)_i=y_i+(y_{i+1}+1)\chi(y)_{i+2}`$ are polynomials on each five-entry row of the state. The node's gates use the same polynomials, with a third round constant added to Fw. Starting from $\mathsf{fw}^0=\mathsf{bk}^0=w$, and with $`RC_{-1}=0`$, let

```math
\mathsf{fw}^{o+1}=\mathrm{Fw}(\mathsf{fw}^o;RC_{3+2o},RC_{4+2o}),\qquad\mathsf{bk}^{o+1}=\mathrm{Bk}(\mathsf{bk}^o)+RC_{2-o}.
```

On bits, $\mathrm{In}=\mathsf{bk}^4$ and $`\mathrm{Out}=\mathsf{fw}^4+RC_{11}`$. The map $w\mapsto\mathrm{In}$ is a bijection, so every table of bits describes true calls.

*Two stages.* With $`n_i=\chi(y)_i`$ and $s=y_1(y_3+1)$,

```math
\chi^{-1}(y)=\big(n_0+n_2+y_2+y_4s,\ \ y_1+(y_2+1)n_3,\ \ n_2+(y_0+1)s,\ \ y_3+(y_4+1)n_0,\ \ y_4+(y_0+1)n_1\big).
```

So a claim on $\langle U,\mathrm{Fw}(x)\rangle+\langle U',\mathrm{Bk}(y)\rangle$ is quadratic in the wires $\mathsf{L}(\chi\mathsf{L}(x+\varkappa_0)+\varkappa_1)$, $y$, $n$ and $s$. That is stage A. A linear form in those wires is quadratic in $\mathsf{L}(x+\varkappa_0)$, $y$ and $\varkappa_1$, which is stage B.

In each five-entry row, every product has one of three wires as a factor: entries 0, 2 and 4 for a forward $\chi$, and for the inverse $y_0,y_2,y_4$ in stage A and $y_1,y_3,y_4$ in stage B. So a stage is an inner product $\langle\mathsf{a},\mathsf{b}\rangle$ of length $2^{11}$, with entries affine in its wires. It pairs 1,920 such wires with linear forms, and a 1 with the sum of all other terms, the *rest*. Up to 64 further places hold the node's product gates, and the others are zero.

The subprotocol IP reduces this inner product to an affine claim. It runs eleven sumcheck rounds of degree 2, to a point $\varrho'$. The prover sends $\tilde{a}$, the value of $\mathsf{a}$ there, and a challenge $\theta$ follows. The new claim is $v+\theta\tilde{a}=\langle\mathrm{eq}(\varrho',\cdot),\theta\mathsf{a}+\tilde{a}\mathsf{b}\rangle$, where eq is the multilinear equality polynomial.

*The rounds.* Some of the node's gates are multiplied by a *selector*, the entry $\varsigma$ of $\mathbf{v}$.

1. The prover sends its root and a claimed selector $\tilde{\varsigma}\in F$. The challenge is the sample points of R's last level.
2. The prover sends the table's values at the samples. The challenge $\lambda$ gives distinct monomials of degree at most 3: one for each equation of (EQ), with $\tilde{\varsigma}$ in place of $\varsigma$ in those gates, and one for $\tilde{\varsigma}=\varsigma$. The claim is that the weighted sum is 0. This sum consists of an affine form $\mathsf{T}$ in the bits, and of $\langle U,\mathrm{Fw}(\mathbf{v})\rangle+\langle U',\mathrm{Bk}(\mathbf{v})\rangle$ and product gates on the state entries of $\mathbf{v}$, with $\varkappa_0,\varkappa_1$ linear in its round entries.
3. Run IP for stage A, with $\mathsf{T}$ and the products, as one more wire, in the rest. Run IP for stage B, with $\mathsf{T}$ in the rest and the products at their places. The claim is now affine in the bits, and its constants move into $v$.
4. The claim reads $`v=\sum_c\langle Y_c,(\mathrm{In}_c,\mathrm{Out}_c)\rangle`$, where $Y$ is public, and is 0 at calls that no equation reads. Then $\iota$ sumcheck rounds of degree 2 leave a claim on $`\sum_c\mathrm{eq}(\varrho,c)\langle\tilde{Y}(\varrho),(\mathrm{In}_c,\mathrm{Out}_c)\rangle`$, with $\tilde{Y}$ the multilinear extension.
5. For $o=3,\ldots,0$, run stage A and then stage B on $(\mathsf{fw}^o,\mathsf{bk}^o)$. Each takes $\iota$ eq-weighted sumcheck rounds of degree 2, which renew $\varrho$, and IP. This leaves a claim on $\sum_c\mathrm{eq}(\varrho,c)\langle U,w_c\rangle$. Apply the field map and R's step 7 with $E=\mathrm{GF}(2)$, giving bit $z$ of call $c$ the weight $\mathrm{eq}(\varrho,c)U_z$ and spare coefficients the weight 0. Finish with the rest of R's last level, without its step 8c.

### The layout

(G), (H), (C) and (EQ) follow in Section 2 from conditions on the parameters. We begin by setting out where everything goes.

*The table of layer 0.* A *unit* holds $2^{10}$ committed lanes of each of 16 slots, in $2^{13}$ words. The lanes that Lemma (image) names come first among a slot's lanes. The units that hold them, and any region $E_i$ of Section 4, lie below $K_1$. The other units take any free places.

*The grid of a node.* The axis $\Pi_1$ has 64 points. A node with $\mathsf{c}$ calls per row has four cells in each row for each of its calls, and three more values of $\pi_2$ for each vector: two for 128 bit rows, and one for the wide row that they make. Those bit rows have 16 spare entries each, which hold one form on bits. Row $\pi_1$ of $\Omega$ packs the first rows of its $\mathsf{c}$ calls, in 13 elements each. A string of $j$ bytes takes $\lceil(j+8)/136\rceil$ calls. We number the calls round by round, each long message followed by the leaves and paths under it, and put call number $i$ in row $\lfloor i/\mathsf{c}\rfloor$, in the four cells numbered from $4(i\bmod\mathsf{c})$. The first of these is the one that $\Omega$ packs. Every long message, leaf and tree node has a sponge of its own.

**Condition (layout).** A set of parameters is *admissible* if it meets these conditions. V accepts only admissible sets.

- (L1) Each type of payment has constraints as in Lemma S2.1. The image and the table have room for their units, the grids and closings cover the rounds and products of steps 1 to 6, and $2^{\rho}$ divides $K_1$.
- (L2) The levels of step 8 have $2A\ge\ell+k$. The keel meets the rules above on arities, tags and links, each of its levels has $Ak$ at least the number of terms of $f_i$, and $K_e=k+j-1$ at the last. Nodes have $`n^*\ge\mu k+3\bar{r}`$ and $\bar{r}\ge 64\mu$. The last layer has room for its $J$ calls, and meets the inequalities of R's Lemma 3. Every round meets R's rule on nonces.
- (L3) The test of each layer *fits* the node above, in the sense of Section 4 of the merging page: the node has room for its calls, vectors and spare bits.
- (L4) For Sections 4 and 5 only, (L3) also holds for the mixed slots, and all proofs have one shape for layer $L$. The image has room for the regions $E_i$ beside its units, each at a multiple of $2^{13}$. The last level of the keel leaves at most 1,493 terms, and $K_e$ is read as this padded length. The strings of a body that are neither padding nor outputs of earlier calls, each filled up with zeros to whole words, take at most $2^{13}$ words.

Checking these conditions is a finite matter. They concern the parameters and the layout. An implementation must also have exactly the equations described here, which calls for a mechanical check of its circuits. For set W, [one program](../../code/short-proofs/hidden-opening-block-proofs/image.py) loads the constraints for Check and Tie from the output file of [W's prototype](../../code/quantum-proofs/quantum-ledger-reductions-set/). A payment has 3,163 calls and 72,411 committed lanes, and the image needs 45,761 of those lanes. No product in a payment has depth above 3. The program also runs Reb using only the constraints, and on random bodies it recovers In. [A second program](../../code/short-proofs/hidden-opening-block-proofs/layout.py) lays out every call as described above and finds that our parameters meet every clause: 12 sets for protocol K, from 16 to 8,192 slots, and six for the chain. The claim that W's constraints express Check and Tie exactly is tested in that prototype, against a direct implementation, and the ledger's theorems assume it as a hypothesis for any block proof.

### The reader

The reader Rd takes $f$ from the last layer's reader. For $i=l,\ldots,1$ it then recovers $f_i$ from $`f_{i+1}`$. It keeps the well-formed tag queries under $(\mathrm{sid},i)$ that were logged before the first query of the round that draws $u$, and whose symbol folds to $`f_{i+1}(y)`$. It drops any point with two different such symbols, and decodes each $P_a$ from any $k+2e$ of the remaining points, or from all if there are fewer. Finally it runs Reb on $f_1$ and the payments' records. If it has already succeeded on a proof with the same sid, it reuses the wallet proofs that it found.

Rd is deterministic. It runs only on accepted proofs, tests its output by Check and Tie, and stops at its first failure, so it tests each logged tag query at most once. Queries are sorted by $(\mathrm{sid},i,y)$ as they are answered. With $`f_{i+1}(y)`$ and the $u_a(y)$ stored for each point, a test takes $A-1$ products in $F$, which is at most 3 at our parameters. On an honest log, [we estimate](../../code/short-proofs/hidden-opening-block-proofs/reader.py) $2^{36.7}$ products in $B$ for 910 payments and $2^{31.9}$ for 16.

The reader *fails* on an accepted proof if it does not return wallet proofs that pass Check and Tie.

## 2. Lemmas

Most of these lemmas treat the cells as fixed before the challenges that follow them, as in an interactive oracle proof. Some cells may be *erased*, meaning that they have no value. Section 3 shows how to fix them when the prover has sent only digests. A star marks a true value, computed from the fixed table.

### Grids and the keel

**Lemma 1 (grids and closings).** A grid errs with at most the sum of the errors of its rounds, and a closing in $b$ parts with at most $(2b-1)/q$. Honest long messages exist. Apart from the checks of tags, the tests of $V_0$ are $K$-affine equations in the elements of its body.

*Proof.* A grid fixes each round's message as a function of the earlier challenges. Call a tuple of challenges bad if one of them is bad for its prefix. In a closing, the old defect is a coefficient of the difference between the sent and true polynomials. Honest grids exist because the folded tables are multilinear in the earlier challenges and enter a product at most twice. Finally, weights depend only on challenges, records and tails, which are clear, and long messages move $v$ only by sums and fixed multiples. ∎

The merge round puts a weight on every word of the image, and there may be millions. The next lemma lets V fold these weights without listing them.

**Lemma 2 (folded weights).** Each $z_m$, and $f(\xi)$, has the true value $(Mf_1)(y)$ for a point $y$ and a linear map $M$. If $\rho_i$ is the sum of the values of $c$ up to its level, then $`M(s_{\rho}P)=s_{\rho-\rho_i}MP`$ for every polynomial $P$. Let $r_b$ be the challenges of the folds, and $`T=\prod_{b<\rho}(1+r_b+r_bs_b)`$. After all folds, this term gives coefficient $n$ of $g$ the weight $`(MT)(y)\,X_n(s_{\rho-\rho_i}(y))`$ within the image, and 0 past it. Moreover $`MT=\beta\prod_{\rho_i\le b<\rho}(1+r_b+r_bs_{b-\rho_i})`$, where $\deg\beta\le 2j$ for the largest $j$ of any level.

*Proof.* Since $`X_{AI+a}=X_a\cdot X_I(s_c)`$, a split sorts coefficients by the low bits of their index. A factor that is a polynomial in $s_c$ passes through it, with $s_b$ becoming $`s_{b-c}`$, and also passes through the products with the $u_a$. The folded weight is the term's value on $`T\cdot X_n(s_{\rho})`$, which gives the formula. Each level absorbs $c$ factors of $T$ into $\beta$, divides its degree by $A$, and adds less than $j$. ∎

**Lemma 3 (the keel can be read).** Let $\varphi$ and each level's committed tags be fixed before that level's challenge $u$, independently of the answers of $G'$ not yet asked. Choose an integer $x\ge 0$ for each level. Then each level has a bad event at $u$ of probability at most

```math
\mathsf{J}+\Pr[\mathrm{Bin}(N,2^{-\tau})>x],\qquad\mathsf{J}=(Q'/q)^j\,\frac{(e+1-j)!}{(e+1)!},
```

where $Q'$ bounds the queries to $G'$. At the points there is one of probability at most the largest, over the levels, of $((k+e+x-1)(1/N+2^{-48}))^t$. Outside these events, if $f$ and all $z_m$ are true and the checks of tags pass, Rd returns the image.

*Proof.* First we bound the false symbols. Rd uses only queries made before $u$. A symbol that is off by $\delta\ne 0$ folds correctly only if $\delta_0+\sum u_a(y)\delta_a=0$. This has probability at most $1/q$, independently at any $j$ distinct points. So the expected number of sets of $j$ points that all have a false survivor is at most $(Q'/q)^j/j!$. If more than $e$ points have one, there are at least $\binom{e+1}{j}$ such sets, and Markov's inequality gives $\mathsf{J}$.

Next we count the true symbols. The tag of one that has not been queried is fresh, so the binomial term bounds the probability that more than $x$ were guessed. Now fix all answers for tags, and take the first level, if any, that logs fewer than $k+e$ true symbols. Fewer than $k+e+x$ of its points carry the true tag, and we call the checked points bad if all $t$ lie among these. A checked point takes any one value with probability at most $1/N+2^{-48}$, since $s_c$ is $A$-to-1, and links multiply the bias $2^{-64}$ of a fresh point by at most $2^{16}$.

True elements $z_m$ give V the true symbols at the checked points, including each $P_0(y)$ that it computes under a link. Their tags pass, so all $t$ points of each level carry the true tag. Outside the bad events, every level therefore logs at least $k+e$ true symbols.

Suppose that Rd has the true $`f_{i+1}`$. The points that it drops and the false points that it keeps number at most $e$ together. Hence the true points outnumber the false by at least $k$, and unique decoding gives $f_i$. ∎

### Reading a matrix by rewinding

A *fork* is the whole state of a run when a round is first queried and its grinding bits, drawn first, have come out zero. The answers of earlier rounds are drawn whole. A *rerun* continues from a fork with fresh answers of $G'$. The runs that matter are called *live*, a condition that can be tested and that Section 3 specifies. We use Lemma 7 of [the page on hidden layers](../zero-knowledge/hidden-proof-layers.md). Its procedure Get moves $(a_1,a_2)$ along lines, on which the true $y$ is quadratic, and decodes a rectangle of $`\Omega^*`$ from the leading coefficients.

**Lemma 4 (Get).** Fix a fork at $c_2$, a matrix $`\Omega^*`$ over a field of $q$ elements, a rectangle $U$ of $k\le q/2$ entries, and $4\le m\le 64$. Let *junk* be any event that holds whenever $y$ is false. Then Get makes at most $2mk$ reruns in expectation, and

```math
\Pr[\text{live, not junk, }\mathrm{Get}\ne\Omega^*|_U]\le\alpha\Pr[\text{live, junk}]+\zeta^{\circ},\qquad\alpha=\frac{2.75}{m-3},\quad\zeta^{\circ}=\frac{8\binom{m}{3}+12}{q}.
```

### The rounds of each layer

In the next lemma, $\varepsilon_1$, $`\varepsilon_{\gamma}`$, pr, $H$, $F^{\circ}$, the challenges $\zeta,\gamma$ and the polynomial part pp are those of R's last level. A column is *found* if it is in the log of $G'$.

**Lemma T (the last layer).** Assume (EQ) and (L2). Each round of the last layer has a bad set, fixed by its history and the found columns, of at most the following density.

| Round | Density |
|-|-|
| Samples | $\varepsilon_1$ of R's Lemma 3 |
| $\lambda$ | $3/q$ |
| Sumcheck rounds | $2/q$ |
| $\theta$, and rounds of the switch | $1/q$ |
| $\zeta$ | $(H+2)/\vert F^{\circ}\vert$ |
| $\gamma$ | $`\varepsilon_{\gamma}+\mathrm{pr}(0,14)`$ |
| Points | $((A-1)(1/\ell+2^{-64}))^t$ |

If the layer is accepted on found columns with no bad challenge, then R's reader for a last level and the program of (EQ) return a valid body that passes $V_L$, and a valid $f$ with the value $f(\xi)$.

*Proof.* The record is a function of the transcript before the root, so the history fixes the equations and all weights. Outside the samples' bad set, the values sent single out at most one table $`\mathrm{pp}\,\varphi^*`$, before $\lambda$ and whatever the later claim. Each coefficient has 128 bits, so this table gives bits $w_c$ for $`c<J`$. These give true calls for all $2^{\iota}$ values of $c$, and so $\mathbf{v}$, $\mathsf{T}$ and all wires.

Suppose that an equation of round 2 is false on this table, and follow the defect as in *Steps*. At $\lambda$ it is a nonzero polynomial of degree at most 3. The identity behind the stages holds for polynomials (expand $n_2$ in entry 0 and $n_4$ in entry 2), so it holds on $\mathbf{v}$, whose entries need not be bits. In a sumcheck round the old defect is a linear form in the difference between the sent and true quadratics. The end of IP turns a defect $\delta$ into $\delta+(\tilde{a}+\bar{\mathsf{a}})(\bar{\mathsf{b}}+\theta)$, where bars mark the true folded values, and this vanishes identically in $\theta$ only if $\delta=0$. In round 5 the weights $U$ do not depend on $c$, constants have weight $\sum_c\mathrm{eq}(\varrho,c)=1$, and affine maps commute with folds. The field map fixes bits and keeps a defect nonzero, and R's Lemma 1 covers the switch for any public weights.

Call the zeros of all these polynomials bad. Add two roots at each later sumcheck round, the sets of R's Lemma 3, and the tuples of passing columns if fewer than $A$ pass. With no bad challenge, R's final polynomial passes on $A$ found columns. By R's Lemma 3 the tested claim is then true of $`\mathrm{pp}\,\varphi^*`$, and the reader finds this table. So no equation is false, and $\tilde{\varsigma}=\varsigma$ makes them the equations of (EQ). ∎

**Lemma (rounds of layer 0).** Fix the columns, some of them erased, and the long messages, each before the challenge that follows it. In particular $f$ and all $z_m$ precede the merge round, and $K_e$ counts the terms that the test of $f$ weighs. Let $2A\ge\ell+k$ at each level of step 8. There are bad sets of density $d/q$ at a round of degree $d$ in steps 1 to 7, $K_e/q$ at the merge round, $(\ell+2)/|K|$ at a fold, and $((A-1)(1/\ell+2^{-64}))^t+1/|K|$ at points, summed within a grid.

Outside them, suppose that $V_0$ accepts on cells that are not erased, and that the $f(\xi)$ sent is the value of $f$. Then exactly one table $\varphi$ fits $A$ columns of the first tree. It meets all constraints, and $f$ and all $z_m$ are true of it.

In a listing proof (Section 4), let the cells $\mathrm{Body}(B_i)$ be fixed before the merge round, which also draws the $\nu_i\in F$. Then that round errs with at most $\max(K_e,2^{13})/q$, and $`\varphi|_{E_i}`$ also equals the words that the added form reads on $\mathrm{Body}(B_i)$.

*Proof.* Follow the proof of Theorem S16.2 in the supplement on set W, with lists of at most one table and with erased columns as not found. From the folds on, it uses only that the claim is linear in the table, with weights fixed before the folds. The first tree's columns are over $F$ and its points lie in $B$, so $\varphi$ interpolates over $F$ and is a table of bits. The merged claim is true of it.

The defect of that claim is $`\delta+\sum\zeta_m\delta_m+\nu(f+f^*)(\xi)`$, where $\delta$ is the defect after step 7 and $\delta_m$ that of $z_m$. It has degree at most $K_e$ and its coefficients are fixed before the merge round, so they all vanish. A listing adds $\nu_i$ times a polynomial of degree below $2^{13}$ in $\xi$. From $\delta=0$, *Steps* leads back to the constraints, with R's Lemma 1 for the switch and tails and our Lemma 1 for grids and closings. ∎

**Lemma (node).** If $`n^*\ge\mu k+3\bar{r}`$ and $\bar{r}\ge 64\mu$, then (H) holds for $\mathsf{N}$, even with erased cells. The errors are those of Theorem 2 of the merging page at $\bar{c}=1$ and $\bar{d}=4$, with $\mu k$ for $k$ in $\varepsilon_1$ and the divisor $q-2^{64}$ in $\varepsilon_5$. For independent points the last error is $`((n^*-1)(1/\ell+\mu_0))^t`$. A third axis adds a round of error $5(|\Pi_3|-1)/q$.

*Proof.* First let $\mu=1$. That theorem rests on Theorem 1G of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md), with its seeds S3. These allow either $K'$, and $\bar{r}\ge 64$ gives the bound on $\Theta$ that the node asks for. The slot's layout and content are fixed before the first challenge, and V computes the scalar $a$ correctly.

Read erased cells as 0, and let $\mathcal{G}$ be the points that $\mathsf{g}$ fits and that are not erased. Theorem 1G holds on every set of more than $\Theta$ points that $\mathsf{g}$ fits, and describes the committed values there by fractions $`\hat{f}_i/D`$. If $|\mathcal{G}|>\Theta$ and the fractions exist, let $`\Omega^*`$ come from the polynomial parts of their binary components $\tilde{\phi}$. Otherwise there is no $`\Omega^*`$. This is fixed before $c_2$. An accepted run reads no erased cell, so its points lie in the part $\mathcal{G}'$ of $\mathcal{G}$ that $\mathsf{g}'$ also fits. The proof of Theorem 2 now applies, and $|\mathcal{G}'|\le\Theta$ costs the last error. With a third axis, a false $P_2(\xi_2)$ forces $`P_3\ne P_3^*`$, so $P_3(\xi')$ is false outside the added bad set.

With packing, use Theorem 1G at length $\mu k$, take the components $\tilde{\phi}$ in $`\mathbb{F}_2(T)`$, and take polynomial parts in $T$. The proof needs three facts. First, the norm $`\tilde{D}\in\mathbb{F}_2[T]`$ of $D$ has degree $16\deg D$ in $T$, and equals $DD'$ for a polynomial $D'$. So $`D'\hat{f}_i`$ has degree below $\mu(k+16\bar{r})$, and its components $\tilde{D}\tilde{\phi}$ have degree below $k+16\bar{r}$. Second, both sides of $`D\mathsf{g}'=\sum\hat{\psi}_i\hat{f}_i`$ have degree at most $\mu k+\bar{r}+128\mu-2\le\Theta$.

Third, the $\upsilon_p$ are dual to the $X^p$. Modulo $\sigma(Y)-T$ we have $X^{p'}\sum\upsilon_pY^p\equiv Y^{p'}\sum\upsilon_pY^p$, and $\upsilon_p$ is monic of degree $\mu-1-p$. So the coefficient of $X^{\mu-1}$ in $\upsilon_pX^{p'}$ is 1 if $p=p'$ and 0 otherwise. Hence rd, which is linear over $`\mathbb{F}_2[T]`$, does what the trace does in the unpacked proof. ∎

### From the layout to the hypotheses

**Lemma (image).** Let the image hold $J_0+J_1$ for each step of a Merkle path, and every other lane of In in which a bit of a wallet proof is first used under at least one record that V accepts. Then (G) holds.

*Proof.* Take the calls in the order of the proof of Lemma S2.1. A path step has the constraint $\mathrm{Out}=J_0+\beta(J_0+J_1)$, where the bit $\beta$ is public and Out belongs to an earlier call. This gives $J_0$, and then $J_1$. Any other lane is in the image, or format and copy constraints force all its bits from constants, the record and what is already rebuilt. Run $\mathsf{p}$ to get the call's Out. Lemma S2.1 reads the wallet proofs from In. ∎

The merging page calls a test *hash-linear* if it is a list of conditions on strings and their hashes, with coefficients computed from a record. We need three of its four kinds: (a) affine relations among 16-bit symbols, (b) affine relations with weights on single bits, and (c) relations that also apply the gates to a vector.

**Lemma (class).** (i) These tests, each with the validity of its openings, are hash-linear with kinds (a) to (c): $V_0$; $V_d$ for $d\ge 1$; the test of $f$; and, under (L4), the $V_0$ of a proof that lists $m$ others. They use 0, 1, 0 and $m$ vectors respectively, and as many forms on bits. (ii) Under (L3), (C) holds for the layout of Theorem 3(i) of the merging page, and under (L4) it holds for the mixed slots too. An opening is a function of the rows of $\Omega$ that hold the first rows of its calls. Conversely, every valid body that passes extends to a witness. (iii) (EQ) holds, with $\alpha=0$ and $\mathbf{v}=0$ if $L=0$.

*Proof.* (i) A digest is a relation with constants. A path step, the subroot at its end and a tag within a leaf are each picked by weights 0 and 1 from the record. By Lemma 1 the other tests of $V_0$ are $K$-affine, so each is two $F$-affine relations among symbols, and the value of $f$ is one more. All these are of kind (a). For $V_d$ follow the proof of Theorem 3(ii) there, with one sponge for each long message in place of its running sponge. The message $P_3$ adds only kind (a), an element of $K'$ is 2 or 4 symbols, and check (5) with rd is still one form on the bits of $\mathsf{g}'$. A listing proof adds $V_L$ and the test of $f$ for $m$ records. It also adds to $v$ a form in the symbols of their hashed strings, with coefficients from the record.

(ii) This is Theorem 3(i) there, since the gates express $\mathsf{p}$ (Part 2 of its instance). Its equations name cells only through their weights, so its proof allows any assignment of calls to distinct groups of four cells, ours included. The first rows give the inputs of the calls. Each string starts its own sponge, so the inputs of its own calls give it.

(iii) Take the calls of the body and of $f$, padded with calls that no equation reads. A block of a string is In plus the Out before it. Capacities, domain labels, padding and zero fill are equations on bits. We pack them by the basis $\beta$, which is injective on bits, so solutions are runs of $h$. Kinds (a) and (b) are affine in bits, and the node's check (4) gives the term $\langle\alpha,S(\mathbf{v})\rangle$, with $\mathbf{v}$ read from its long message. All steps are equivalences. ∎

## 3. Theorem K

Let $M$ be a classical program that runs the attacker and everyone else. It holds all their randomness, keys and tables, including the ledger's other oracle $G$, so a reduction can rerun it. It makes $Q'$ queries to $G'$, which are logged in order. It runs V at will, and runs the readers once, on a list of proofs that the run fixes. Its time is always at most $T$, which also covers the arithmetic of Get. Let $\kappa$ be the probability that the reader fails on some proof.

Round $j$ has error $\varepsilon_j$, from Section 2, with $`\mathsf{g}_j`$ grinding bits and $l_j$ cells. It has $`\mathsf{n}_j`$ forks in expectation, so $`\sum 2^{\mathsf{g}_j}\mathsf{n}_j\le Q'`$. Let $n_d$ be the sum of Lemma 4's cost $2mk$ over the openings that layer $d$ proves valid, where $k$ counts the entries in the rows that (C) names, and put $w=1+\alpha$. Finally, let $W_h$ be a *work factor* for collisions of $h$: each reduction in the proof finds one with probability at most its expected time divided by $W_h$.

**Theorem K (extraction).** Assume (G), (H), (C), (EQ) and (L2), for constraints as in Lemma S2.1. All of these hold for admissible parameters. Then

```math
\kappa\le 2(Q'+1)^22^{-256}+\sum_j\mathsf{n}_j\Lambda_j+\sum_{d\le L}w^d\,\frac{T}{W_h},
```

where $\Lambda_j=\varepsilon_j$ for a round of the last layer, and for a round of layer $d$

```math
\Lambda_j=w^d\Big(\varepsilon_j+l_j\frac{T}{W_h}\Big)+[j=c_2]\;w^{d-1}\Big(\zeta^{\circ}+2n_d\frac{T}{W_h}\Big).
```

The bracket is 1 at the round that draws $c_2$, and 0 elsewhere. Nested rewinding would multiply the costs $n_d$, which are in the millions. Here they add, and the only factor that compounds with depth is $w$, which is 1.25 at $m=14$.

*Proof.* A digest under $h$ does not fix its contents, but bad challenges are defined only for fixed contents. We let reruns of $M$ choose the contents, and show that a run which departs from this choice gives a collision. The argument follows Theorem 8 of the page on hidden layers.

*The last layer.* Consider the first failure. The first term of the bound pays for the clashes of *Log*, in which digests under $h$ count only as data. With no clash, each round has one history, which fixes the last layer's record. Unless one of that layer's challenges is bad, Lemma T gives a valid body of layer $L$ and a valid $f$, which pass their tests. Call a run *live* through a fork $s$ if the transcript of its first failing proof passes through $s$, nothing clashes, and this body and $f$ pass.

*References.* For an opening $U$ of layer $d$, let $\mathrm{Out}(U)$ be the value from the last layer if $d=L$ or $U$ is $f$, and otherwise the output of Get at layer $d+1$. For each fork $s$ and each cell $x$ of its round, take reruns from $s$, on a random tape of their own, until one is live and has a valid Out at $x$. That value is the *reference* $\mathrm{ref}(s,x)$. If no rerun can supply it, the cell is erased. The references at $s$ and its ancestors, with the clear messages, form a *candidate* transcript. It is independent of the challenge at $s$ and of all unasked answers, so the lemmas of Section 2 apply to it.

We name three events for layer $d$.

- $`\mathrm{Bad}_d`$: a bad event of the layer occurs for the candidate. Its probability is at most $`\sum\varepsilon_j\mathsf{n}_j`$ over the layer's rounds.
- $`\mathrm{Dev}_d`$: the run is live, and some valid Out differs from its reference.
- $`\mathrm{Jk}_d`$, the junk of Lemma 4: the candidate has no $`\Omega^*`$, or $`\Omega^*`$ is not a witness, or $y$ is false. By convention $`\mathrm{Jk}_0`$ always holds.

Put $`P_d=\Pr[\text{live},\mathrm{Jk}_d]`$. We must bound $P_0$.

*One layer.* In a live run outside $`\mathrm{Jk}_{d+1}`$, (C) gives a valid body that passes $V_d$. For $d=L$ the last layer gives it. Suppose that it departs from the references, first at the opening $U$, whose reference is different or erased. For $`d<L`$, the fork at $c_2$ and the tapes fix $U$, so Lemma 4 applies to the rectangle of its rows and all columns. Outside that lemma's event $\mathrm{Out}(U)$ is this valid opening. So a rerun can supply a reference, which is then not erased, and $`\mathrm{Dev}_d`$ holds. If there is no such $U$, then $V_d$ accepts the candidate. For $d\ge 1$, (H) then shows that $`\mathrm{Bad}_d`$ holds or $`\mathrm{Jk}_d`$ does not.

For $d=0$, outside $`\mathrm{Dev}_0`$ the polynomial $f$ also equals its reference. Outside $`\mathrm{Bad}_0`$, Lemma (rounds of layer 0) gives a table $\varphi$, fixed with the first tree, that meets all constraints and makes $f$ and the $z_m$ true. By Lemma 3, (G) and Lemma S2.1 the reader succeeds, which it does not in a live run. So in every case

```math
P_d\le\Pr[\mathrm{Bad}_d]+\Pr[\mathrm{Dev}_d]+wP_{d+1}+\zeta^{\circ}\mathsf{n},
```

where $\mathsf{n}$ is the expected number of forks at $c_2$ of layer $d+1$. For $d=L$ the last two terms are absent.

*Collisions.* The reduction for layer $d$ runs $M$. If the run is live, it computes Out for each opening that $V_d$ reads, and then the references of the cells whose Out is valid. On $`\mathrm{Dev}_d`$ it holds a collision. A rerun for $\mathrm{ref}(s,x)$ computes Out only at $x$. Let $p$ be the probability that a run from $s$ is live with a valid Out at $x$. The main run asks for $\mathrm{ref}(s,x)$ with probability $p$, and the search then takes $1/p$ reruns in expectation, so each pair $(s,x)$ costs one.

Now count the reruns of Get. By Lemma 4, the main run spends at most $`n_{d+1}`$ in expectation for each fork at $c_2$. A rerun from $s$ is distributed as the main run is, so by Wald's identity the search for $\mathrm{ref}(s,x)$ spends on Get, in expectation, what a main run that is live through $s$ spends at $x$. A run is live through one fork of each round, and each of its openings belongs to one cell. So the sum over all pairs $(s,x)$ is at most what the main run spends, and Get costs at most $`2n_{d+1}\mathsf{n}`$ reruns in all. Get reads only the clear value $y$, so nothing nests. The expected time is thus at most $`T(1+\sum l_j\mathsf{n}_j+2n_{d+1}\mathsf{n})`$, summed over the layer's rounds. Divide by $W_h$ to bound $`\Pr[\mathrm{Dev}_d]`$, and unroll the recurrence. ∎

When more than one parameter set is in use, the middle sum is bounded by $Q'$ times the largest $`2^{-\mathsf{g}_j}\Lambda_j`$ taken over every round of every set. With the layout we use, at the sizes in the opening table, no opening of layer 0 falls in more than five of the 64 rows of $\Omega$. Also, $n_1$ is roughly $2^{28}$ and $n_2$ roughly $2^{21}$. For the nine sets that have at most 1,024 slots, a [numerical calculation](../../code/short-proofs/hidden-opening-block-proofs/digits.py) shows the bound climbing to 1/2 at $Q'=T=2^{121.8}$. The calculation uses $m=14$ and $W_h=2^{254.6}$, which is the [generic work factor](../zero-knowledge/hidden-proof-layers.md) for an ideal sponge. The largest term at that point is Lemma 3's $\mathsf{J}$, which a larger $e$ lowers. Without it the bound would reach 1/2 at $2^{122.2}$, where the collision term for Get's reruns takes over.

### Completeness

**Lemma (completeness).** Let the parameters be admissible. Except with probability $Q'e^{-256}$, the honest prover finds an accepted proof whenever $M$ runs it on a list that fits a set of parameters and whose bodies pass Check and Tie. Its queries count in $Q'$.

*Proof.* We show that every test passes at all valid challenges. Then only the nonces can fail, and R's Lemma 1 and the part *Completeness* of Theorem S2.2 give the bound.

*Layer 0.* Lemma S2.1 gives In, and (L1) gives each committed lane a place. Replacing $J_1$ by $J_0+J_1$ changes only the public weights. No round divides by a challenge. For $H=c_0+c_1Z+c_2Z^2$, a sum round has $v=c_1+c_2$, an eq round has $v=c_0+r_b(c_1+c_2)$, and a closing leaves out the coefficient that equals $v$. So the prover sends $c_0,c_2$ or $c_1,c_2$, and V finds the third. Lemma 1 gives the long messages, and R's Lemma 1 covers the switch and the tails.

In the keel, let $f_i$ have at most $Ak$ terms. The split sorts them by the low bits of their index, so $`\deg P_a<k`$, and $`f_{i+1}`$ has at most $k+j-1$ terms. By (L2) this holds at every level, and $f$ has the length $K_e$. Under a link, the symbol $(P'_a)$ of level $i+1$ at $s_c(y)$ gives $`f_{i+1}(y)=\sum X_a(y)P'_a(s_c(y))`$, so V computes the true $P_0(y)$. The point $s_c(y)$ lies in that level's domain, because $s_c$ maps point $n$ to point $\lfloor n/A\rfloor$. Hence V's tags are the committed ones. The merged claim is a sum of true values, with the weights of Lemma 2, and step 8 proves a true linear claim on honest codewords.

*Nodes.* The honest body of layer $d-1$ is valid and passes, so by Lemma (class) it extends to a witness. The six checks of the merging page then hold as identities, for $\theta\notin\mathrm{GF}(2^{64})$. With a third axis, $P_3$ sums to $P_2(\xi_2)$ by definition, and has degree at most $5(|\Pi_3|-1)$. With packing, $\deg f_i\le\mu k-1$ and $`\deg\hat{\psi}_i\le 127\mu+\mu-1`$ give the degree of $\mathsf{g}'$, and the duality in the proof of Lemma (node) gives check (5).

*The last layer.* By (EQ) the body and $f$ extend to a solution, whose calls give the $w_c$. With $\tilde{\varsigma}=\varsigma$ the weighted sum of round 2 is 0. The stages are polynomial identities. At the end of IP, $v=\bar{\mathsf{a}}\bar{\mathsf{b}}$ and $\tilde{a}=\bar{\mathsf{a}}$, so the new claim is true. R's last level divides only by $x+\xi_i$ and $\sigma(x)+\zeta$, which are nonzero because $x\in B$ and $\xi_i,\zeta\in F^{\circ}$. ∎

[A test](../../code/short-proofs/hidden-opening-block-proofs/identities.py) runs the identities of the keel's weights, links, grids and closings over $\mathrm{GF}(2^{16})$.

### In the ledger

**Corollary (the ledger with K).** Let every branch of the flat ledger use protocol K with admissible parameters, such that every list that a block has room for fits one set, and a limit on a block's bytes leaves room for the longest proof that a set allows. Let $W_h$ be a work factor for the reductions of Theorem K on the main line of [the ledger's Theorem C](../systems/flat-ledger-theorems.md). Then Theorems C and A and Restore hold under their other assumptions, with the $\kappa$ of Theorem K at $Q'\le T$, where $T$ includes the reader's work and one run of Get. The same holds on set W.

*Proof.* Theorem C uses the block proof through a deterministic reader and its error $\kappa$ on one program, the main line. That program is classical, has strict time $T$, samples $G$ itself, holds every seed and key of the game, and runs the reader once, on the proofs of the chain that the attacker outputs. So it is an $M$ for Theorem K, once $T$ also covers Get's arithmetic, which is a decoding of length below $2^{16}$ at our parameters. The extractor of Theorem C replays the main line with the reader inside it, and $\kappa$ is paid once, on the first run. The reductions of Theorem K are separate programs, so the two kinds of rewinding do not nest.

Theorem A applies Theorem C once for each of its two bounds, and bounds Short by programs that run the game once, reader included. Its forger does not hold the attacked seed, but it never reruns $M$, since $\kappa$ is paid in the real game. For Frz, the theorem asks that an honest block prover fail only by running out of nonces, which is Lemma (completeness). On set W the classical theorems hold with any such block proof (Section S13 of its supplement). There the history digest zid names no block proof. ∎

The sets we give cover a single payment type, which has two inputs and a wallet proof that covers twenty years of history (256 epochs). Other payment types require separate sets, as is also the case for R. Substituting our $\kappa$, with ideal oracles, $W_h=2^{254.6}$ and every step counted as a query, we find that W's bound on creating value, double spends and altered payments equals 1/2 at $2^{120.2}$ work and $2^{-20}$ at $2^{106.3}$. The corresponding figures for R are $2^{120.2}$ and $2^{106.4}$, all rounded down. For the fullest chain, of $2^{38}$ payments, the reader's work on honest logs is under $2^{70}$ products, within the $2^{73}$ steps that the ledger allows.

Two things are new with K. First, $T$ includes the reader's test of every tag query that the attacker makes. If a test cost a whole hash call, then counted in the attacker's own queries the two figures would be $2^{119.7}$ and $2^{105.4}$. Second, the collision terms grow as $Q'T/W_h$, so they use nearly the full width of $h$. The 120 bits need $W_h\ge 2^{252}$. The designers' Claim 1 for TurboSHAKE gives $W_h=2^{254}$, from collisions on 509 bits, but must then be trusted at that much work. At that value, $2^{120.2}$ and $2^{119.7}$ become $2^{120.1}$ and $2^{119.6}$. A work factor of about $2^{240}$, which is enough for set W with R, would give 114 bits with K.

Theorem B, the ledger's privacy theorem, also relies on a block proof only through its reader and $\kappa$, and we therefore expect it to extend to K, as it does to R.

The analysis rewinds the prover many times, and for that reason it yields no bound against quantum attackers. R has one (part (b) of its Theorem R), so a ledger that takes K in its place gives up set W's quantum safety theorem, Theorem E of its supplement.

These bounds draw the challenges from a random oracle, and K is similar to two protocols for which counterexamples to that heuristic are known. Every layer except the last commits with a hash whose collision resistance is only assumed, as in Kilian's protocol. Under strong assumptions, [Bartusek et al.](https://eprint.iacr.org/2019/997) construct a contrived hash of that kind for which Kilian's protocol is unsound after Fiat–Shamir. Layer 0 and the last layer also leave most wires uncommitted, as does the argument that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack by having a circuit compute the challenge hash. Our circuits are fixed, and the only hash that they compute is Keccak, so $G'$ must be a different one. Whether this suffices is open.

## 4. The chain: construction

The last layer is about 21 kB, more than half of the proof. It exists only to check about a thousand hash calls, and layer 1 of a later proof, which already checks many times as many, could do that instead. So let a proof $B$ have layers $0,\ldots,L$ and no last layer. Its block shows the body in the clear, and validators check it directly. Once a later proof has *listed* $B$, by proving that this body passes, the body can be pruned.

According to [our computation](../../code/short-proofs/hidden-opening-block-proofs/chain_bytes.py), a block of 910 payments then keeps 14.5 kB of proof instead of 36, but relays 141 kB. A block of 75 payments keeps 10.6 kB instead of 32 and relays 137 kB. To within a few bytes, these sizes do not depend on whether the proof lists none, one or two others. Late nonces can raise the bytes kept to 23 and 18 kB. [The trade](#the-trade) is weighed at the end of this section.

The record $\mathrm{rec}(B)$, which V rebuilds, holds the state of the rounds before layer $L$, and that layer's digests, clear values (including $y$), scalar $a$ and nonces. It also holds $\xi$, $f(\xi)$ and the digest of $f$. V derives layer $L$'s challenges from these, and adds them. $\mathrm{Body}(B)$ is what $V_L$ reads, together with $f$. All proofs use one shape for layer $L$, with room for 2,304 calls, and pad $f$ to 1,493 terms. So a body has 126 kB, or 7,907 elements of $F$, and takes 1,076 hash calls. The block header need not hash it. Padding is forced, so the record fixes the body unless $h$ has a collision.

### A listing proof

A proof that lists $m$ earlier proofs $B_i$ changes in three ways.

1. Its sid absorbs $m$ and each $\mathrm{rec}(B_i)$, with that proof's parameter set and consensus branch, and these join the record of layer 0. It also absorbs the last state of $B_i$'s layer $L$, as a digest field in the sense of *Log*, so that all of $B_i$'s challenges precede sid. Where the history digest zid of [its quantum reductions](../quantum-proofs/quantum-ledger-reductions.md) names each block proof's last state, as it does with pins, it names this one.
2. Each $\mathrm{Body}(B_i)$ counts as one cell of the first round, with all its bytes, exact lengths and unshared paths. $V_0$ also runs $V_L$ and the test of $f$ on it, and that test weighs all the padded terms. Layer 1 proves these checks too, in a *mixed slot*. This needs two more types of node, for $m=1$ and $m=2$, with $m$ wide rows.
3. The image gains a region $E_i$ of $2^{13}$ words for $\mathrm{Body}(B_i)$, since the reader will need it to read $B_i$. It lists the strings of (L4), eight 16-bit symbols to a word: the long messages, $f$, the columns, and at each step of a path the half that the record names as the sibling. With the record, these give the body. Steps 1 to 7 give these words the weight 0. The merge round draws $\nu_i$, adds $`\nu_i\sum_JX_J(\xi)\varphi_{E_i,J}`$ to the claimed form, and adds the same form on the body to $v$. Places that the body does not fill read the constant 0. The weights $X_J(\xi)$ are a tensor product, so they are cheap to fold. The round now has degree $2^{13}$, and takes 17 grinding bits.

### The listing rule

A proof is *open* until it is listed or otherwise closed. The chain needs a rule saying when bodies are shown and when they can be dropped. One candidate follows. It has a window $b_1$, a pruning depth $b_2$ and a limit $b_3$ on open proofs.

- A proof names up to two records of earlier proofs on its chain, at 3 bytes each. Each must be open, or have been first listed fewer than $b_1$ blocks ago. Listing has no effect on the ledger.
- A tip is valid exactly when the tests on its on-chain bytes pass, each proof has either a later lister or a shown body that passes, and at most $b_3$ proofs stay open.
- A proof marked *kept* keeps its body on chain and is closed. The miner pays for the weight, and every block reserves room for one body. At a change of consensus branch, all open proofs are kept.
- The direct check of a shown body is $V_L$ and the test of $f$, with the validity of all openings, as in the mixed slot.
- A body is pruned when its first lister on this chain is $b_2$ blocks below the highest tip.
- Miners and relays adopt a tip only if they hold the bodies that are open at any of its last $b_2+1$ heights. Otherwise they set the tip aside, and never ban it. Agreement then needs a common prefix at depth $b_2$.
- A pruning validator (Lemma 1 of [the flat ledger](../systems/flat-ledger-theorems.md)) also keeps the records and their undo data. Headers cover the records, as does the condition (V) for light wallets in Section S9 of its supplement.

Theorem K′ uses only the second item, with the direct check of the fourth. It holds for any shown body that passes, so validators may test whichever body they are shown. Kept proofs let a miner extend a valid chain when it cannot list. Open proofs are kept at a change of consensus branch because the evidence for a pruned proof rests on the circuits of later ones. A reorganization can remove a listing, and someone must then list the proof again. This is why bodies are held for $b_2$ blocks after they are listed. Call a block *final* once it is $b_2$ or more blocks below the highest tip.

**Lemma (availability).** If no reorganization removes a final block, a miner who follows the rule holds the body of every proof that is open at its tip.

*Proof.* Let $B$ be open at the present tip. Take the first chain holding $B$'s block that the miner adopted since it last lacked that block. If $B$ was open at that chain's tip, the miner held the body. Otherwise some block of that chain first closed $B$, by listing it or keeping it. That block has since been removed while $B$'s own block stayed, so it was a later block, and was not final. Then $B$ was open at the block before it, which is at one of that chain's last $b_2+1$ heights, and again the miner held the body. The miner prunes a body only under a final first lister, which stays on its chain for good, and after that $B$ is never open. ∎

[A simulation](../../code/short-proofs/hidden-opening-block-proofs/listing_rule.py) tests the lemma on random histories with at most four proofs open and none kept. Whether the rule keeps honest miners in agreement against a malicious one is open. A rival block can invalidate a proof that is still being prepared, and enough junk might force miners to keep bodies on chain. A pruned proof is justified only by the proofs after it, so while every proof is listed, a validator that joins late has no verdict until it reaches the newest blocks.

### The trade

The table gives bytes per payment on set W, before memos. Each entry is a payment's own 673 bytes plus its share of the block proof, at equal coding time.

| Block proof | Archived, 910 per block | Archived, 75 per block | Relayed, 910 per block | Relayed, 75 per block |
|-|-|-|-|-|
| R | 792 | 1,634 | 792 | 1,634 |
| K | 713 | 1,100 | 713 | 1,100 |
| The chain | 689 | 814 | 828 | 2,500 |

The chain helps archives and validators that join late, and most of all when blocks are small. At 75 payments it halves what R leaves in the archive. In a full block the payments dominate, and the flat design's required memo adds 1,168 bytes to every entry. With memos, the chain saves 13% of the archive against K at 75 payments, and 1.3% at 910. These figures assume that every proof is listed, and the saving against K is gone once 17% of the proofs are kept.

Live validators pay for it. Against K, they download about 4.9 extra bytes for each byte that archives are spared. For reference, a merged Tachyon payment with two inputs and two new notes takes, [on our calculation](../../code/shared/tachyon-sizes/), 775 bytes in blocks of 910 and 992 in blocks of 75, without pruning. The relayed columns are the ones to compare, and there the chain is the larger at both loads.

A simpler route changes nothing that is relayed. An archive that has the wallet proofs can prove them again in larger batches and serve the new proofs to late validators (Section S4 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md)). Batches of 910 under K cost 713 bytes per payment at any load. [Batches of 2,048 to 8,192](../../code/short-proofs/hidden-opening-block-proofs/shape_bits.py), at no more coding time per payment, cost 691 to 678. Nobody can be made to do this work. Listing needs only data that blocks publish, so consensus can require a miner to list or to pay.

Handing an unfinished check to a later prover is the idea of *accumulation*. In the split accumulation of [Bünz et al.](https://eprint.iacr.org/2020/1618), a short part is verified and a long part goes from prover to prover. The record and the body divide a proof in the same way, but a listing proof finishes the check on the body, where an accumulating prover folds it into its own. [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) accumulate with Merkle trees to a bounded depth, a bound that their [Arc](https://eprint.iacr.org/2024/1731) removes for Reed–Solomon codes, and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) reach unbounded depth in linear time. Inside a recursive proof, accumulation leaves nothing on chain per step. We leave each proof's transcript there, so that validators derive its challenges outside any circuit. On who does the work, [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352) (Section 6.2) have each of Mina's block producers supply proofs for earlier blocks, and pay the provers from its fees.

## 5. Theorem K′

Each proof now rests on a later one, which looks like recursion of unbounded depth. But the reader of a listing proof returns the listed bodies without rewinding, and those are all that the next reader needs. So the loss does not grow with the length of the chain.

Let $M$ output a *sequence* of proofs, ordered by height and by index in the block, with some bodies shown. The sequence is *supported* if each proof passes the tests on its kept bytes, and either shows a body that passes or is listed by a later proof of the sequence, under the record that V rebuilt. A valid tip gives a supported sequence. The readers run once, from the last proof to the first. Each takes the body and $f$ as shown if they pass, and otherwise from the region $E_i$ of its first lister among the later proofs. It returns its own regions with the wallet proofs, and a repeated sid reuses both.

**Theorem K′ (the chain).** Let the parameters be admissible, (L4) included. Then the probability that a reader fails on a supported sequence, of any length and whichever bodies are shown, has the bound of Theorem K without the last layer's rounds. Here $T$ covers the readers of the whole sequence, and $l_1$ and $n_1$ count the new cells. Except with probability $Q'e^{-256}$, the honest prover succeeds as in Lemma (completeness), given bodies that pass for the records that it lists.

*Proof.* Say that a proof also fails if some $E_i$ does not give a valid body that passes $V_L$ and the test of $f$ on $\mathrm{rec}(B_i)$. This only enlarges the event. In a run with a failure, let $B$ be the latest proof that fails. Its body and $f$ were shown and passed, or were read from its first lister, which is later and did not fail. In both cases they are valid and pass.

The first term of the bound pays for clashes, as before. A listed state is one more digest field, and a chain of queries absorbs the records with at most three fields each. With no clash, each round has one history. Call a run *live* through a fork $s$ if it is supported, nothing clashes, and the transcript of its latest failing proof passes through $s$. This can be tested in time $T$, since a rerun produces the later proofs and runs their readers again. A live run holds a valid body of layer $L$ and a valid $f$ that pass, which is all that the proof of Theorem K takes from the last layer.

Define Out, references, candidates and the three events as there, with these values as Out for layer $L$ and for $f$. Each $\mathrm{Body}(B_i)$ that $B$ lists is a cell of its first round and an opening of layer 0. The record $\mathrm{rec}(B_i)$ is in sid, so it is fixed at the first fork, with all the digests and points against which this cell is tested. Its strings have fixed lengths and forced padding, so two valid values that differ give a collision of $h$. Lemma (class) gives (C) for the mixed slot, and Lemma (node) gives (H), since the slot's content is fixed before its first challenge. So the steps for $d\ge 1$ and the reductions are unchanged.

For $d=0$, let no opening depart from its reference. Then $V_0$ accepts the candidate, so each reference for $\mathrm{Body}(B_i)$ is valid and passes. Outside $`\mathrm{Bad}_0`$, Lemma (rounds of layer 0) gives the table $\varphi$, and makes $`\varphi|_{E_i}`$ equal to the words of that reference. By Lemma 3 the reader returns the image, and from it the wallet proofs and these bodies. So $B$ does not fail, against liveness. The recurrence of Theorem K follows. It concerns one proof, so the powers $w^d$ stop at $d=L$, and Get still reads only clear values.

For completeness, bodies that pass extend to a witness of the mixed slot, by Lemma (class). By (L4) they fit the regions, and the added terms of the merged claim are true. ∎

The new cells still leave $n_1$ close to $2^{28}$ and Get's decodings below $2^{16}$ in length, and we calculate that the bound hits 1/2 at $2^{121.8}$, as it does for K. The proof of Corollary (the ledger with K) goes through for the chain that the attacker outputs along with the bodies that it shows. The bounds on Sup, Dbl, Dev, Lost and Thf accordingly hold with this $\kappa$, and W is unchanged at 120 bits if $W_h\ge 2^{252}$. This uses the layout, in which each opening lies in a few rows of $\Omega$. If Get had to read the whole matrix, [the chain's need](../../code/short-proofs/hidden-opening-block-proofs/digits.py) would be $2^{254.7}$, just above the ideal sponge's $2^{254.6}$, which would give 119.9 bits. K's need would be $2^{256.7}$.

For Frz, have the honest next block list nothing and be marked kept, and grant its miner the price of each body that it keeps, as Theorem A grants it the proof of work. It does not touch the open proofs or their shown bodies, and the new tip is valid as a result. The room that the rule reserves holds its body, whatever the payments fill. At a change of branch, the rule must also give room to the bodies of the open proofs that it keeps. Restore rests only on Dev and Frz, so it holds too. This is the purpose of *kept* proofs. If listing were mandatory, an implementation fault letting a body pass the direct check while failing the constraints would prevent any further proof. The byte saving is then governed by the price of keeping a body.

An archive may serve replacement proofs to a validator that joins late, as in Section S4 of the flat ledger's supplement. The served proofs come in an order, which takes the place of height and index, and Theorem K′ applies to any sequence that is supported in that order. We may also count a proof as supported if it ends in a last layer that passes. Its reader then starts from that layer, Lemma T supplies the body and $f$, and the bound regains that layer's rounds. A record taken only as data supports nothing. A proof that is another's only lister cannot be skipped. So the numbers of proofs and payment slots served have to be capped, for $T$ to cover their readers.

It is open whether the ledger's privacy theorem, Theorem B, carries over to the chain. One would treat a block as posted, and let the simulator read it, when it first lies under a valid tip. Wallets that are restored or have been away would join as late validators do, and those that stay would fetch the bodies listed above the final height.

The programs are in [this page's code folder](../../code/short-proofs/hidden-opening-block-proofs/).
